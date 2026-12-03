r"""Master standalone verification runner for the Asymptotic Harborth Conjecture
for K_{n,n,n} via m=7 Topological Flag Algebras (Theorem 1.1 of
paper/paper_knnn_flag.tex):

  (a) UNCONDITIONAL (pure topological, no external crossing-number lower bounds):
        liminf cr(K_{n,n,n}) / A(n,n,n) >= 744111616240139909 / 787320000000000000
                                         > 0.9451196670
  (b) WITHOUT ZARANKIEWICZ (modulo Balogh et al., arXiv:2610.25204, 0.96936):
        liminf cr(K_{n,n,n}) / A(n,n,n) >= 93696180448118854943 / 98415000000000000000
                                         > 0.9520518259
  (c) MODULO GLOBAL K_{n,2n} ZARANKIEWICZ (e.g., Schaefer-Stefankovic 2026, Thm 2):
        liminf cr(K_{n,n,n}) / A(n,n,n) >= 756590780652748747 / 787320000000000000
                                         > 0.9609698479

Usage:
    python3 -B -O run_all_knnn_flag.py [--pure-python] [--keep-build] [--build-dir DIR] [--cc gcc]

Steps performed end-to-end from scratch:
  1. Verifies SHA256SUMS across all repository files (if present).
  2. Runs verifiers/enum_m6.py under `python3 -B -O -W error` to exhaustively enumerate all
     683 canonical admissible m=6 flags from first principles across all 7 partitions and
     verify a 100% 1-to-1 match against certificates/atlas6.json.
  3. Runs verifiers/verify_planarizations.py under `python3 -B -O -W error` to certify
     all 41 excluded m=6 classes are spherically unrealizable (plus 2 positive controls).
  4. Exports build/m6_flags.txt directly from certificates/atlas6.json + excluded6.json,
     compiles the four C99 table builders (enum_m7.c, build_m7_tier1.c,
     build_m7_tier2_blocks.c, build_m7_tier3_blocks.c), enumerates all 164,909 m=7 flags,
     and verifies a 100% 1-to-1 match against certificates/atlas7.jsonl.gz.
  5. Builds the exact integer Tier-1, Tier-2, and Tier-3 product tables into build/
     and runs verifiers/verify7.py under `python3 -B -O -W error` on both pure7.json and
     merged7.json (checking exact fractions against certificates/expected.json).
  6. Removes the build directory upon completion unless --keep-build is passed.
"""

import argparse
import gzip
import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(SCRIPT_DIR, "certificates")
VER_DIR = os.path.join(SCRIPT_DIR, "verifiers")


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_sha256sums():
    sums_path = os.path.join(SCRIPT_DIR, "SHA256SUMS")
    if not os.path.exists(sums_path):
        return None
    checked = 0
    with open(sums_path, "r", encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(None, 1)
            require(len(parts) == 2, f"Malformed SHA256SUMS line {lineno}: {line}")
            expected_hex, rel_name = parts[0], parts[1].lstrip("*")
            fpath = os.path.join(SCRIPT_DIR, rel_name)
            require(os.path.exists(fpath), f"Missing file in SHA256SUMS: {rel_name}")
            actual_hex = sha256_file(fpath)
            require(
                actual_hex == expected_hex,
                f"SHA-256 mismatch for {rel_name}: expected {expected_hex}, got {actual_hex}",
            )
            checked += 1
    return checked


def run_cmd(cmd, cwd=SCRIPT_DIR, label="command"):
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if proc.returncode != 0:
        if proc.stdout:
            print(proc.stdout, flush=True)
        if proc.stderr:
            print(proc.stderr, file=sys.stderr, flush=True)
        raise RuntimeError(f"FAILED {label} (exit {proc.returncode}): {' '.join(cmd)}")
    return proc


def export_m6_flags_txt(out_path):
    """Export m6_flags.txt directly from certificates/atlas6.json + excluded6.json."""
    with open(os.path.join(CERT_DIR, "atlas6.json"), "r", encoding="utf-8") as f:
        atlas6 = json.load(f)
    with open(os.path.join(CERT_DIR, "excluded6.json"), "r", encoding="utf-8") as f:
        excl_ids = set(json.load(f)["ids"])
    classes = atlas6["classes"]
    require(len(classes) == 683 and len(excl_ids) == 41, "Unexpected atlas6/excluded6 counts")
    lines = [str(len(classes))]
    for c in classes:
        cid = c["id"]
        bad = 1 if cid in excl_ids else 0
        require(bool(c["excluded_41"]) == bool(bad), f"excluded_41 mismatch on class {cid}")
        toks = [str(cid), str(bad)]
        toks.extend(str(x) for x in c["cols"])
        for rot in c["rots"]:
            toks.append(str(len(rot)))
            toks.extend(str(u) for u in rot)
        chi4 = c["chi4"]
        toks.append(str(len(chi4)))
        for a, b, u, v, val in chi4:
            toks.extend((str(a), str(b), str(u), str(v), str(val)))
        lines.append(" ".join(toks))
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def verify_flags_m7_matches_atlas7(flags_bin_path, atlas7_gz_path):
    """Verify exact 1-to-1 correspondence between enum_m7 output and certificates/atlas7.jsonl.gz."""
    flag_st = struct.Struct("<i7B7B49B5xQ")
    require(flag_st.size == 80, f"Unexpected Flag struct size {flag_st.size}")
    with open(flags_bin_path, "rb") as fb:
        raw = fb.read()
    require(len(raw) % 80 == 0, f"flags_m7.bin size {len(raw)} not divisible by 80")
    n_bin = len(raw) // 80
    require(n_bin == 164909, f"Expected 164,909 flags in flags_m7.bin, got {n_bin}")
    checked = 0
    with gzip.open(atlas7_gz_path, "rt", encoding="utf-8") as fa:
        for idx, line in enumerate(fa):
            rec = json.loads(line)
            u = flag_st.unpack_from(raw, idx * 80)
            v_cnt = u[0]
            cols = list(u[1:8])
            degs = list(u[8:15])
            rots_flat = u[15:64]
            chi4 = u[64]
            rots = [list(rots_flat[v * 7 : v * 7 + degs[v]]) for v in range(7)]
            require(
                v_cnt == 7
                and rec["id"] == idx
                and rec["cols"] == cols
                and rec["rots"] == rots
                and rec["chi4_mask"] == chi4,
                f"Atlas7 mismatch at flag id {idx}",
            )
            checked += 1
    require(checked == 164909, f"Expected 164,909 records in atlas7.jsonl.gz, got {checked}")
    return checked


def detect_compiler(preferred):
    if preferred:
        p = shutil.which(preferred)
        require(p is not None, f"Requested C compiler not found: {preferred}")
        return p
    for cand in ("cc", "gcc", "clang"):
        p = shutil.which(cand)
        if p is not None:
            return p
    raise RuntimeError("No C compiler (cc/gcc/clang) found in PATH.")


def has_numpy():
    try:
        import numpy  # noqa: F401
        return True
    except ImportError:
        return False


def main():
    ap = argparse.ArgumentParser(description="End-to-end verification for Harborth K_{n,n,n} m=7 & m=8 flag algebras.")
    ap.add_argument("--pure-python", action="store_true", help="Force 100% pure-Python int verification in verify7.py")
    ap.add_argument("--with-m8", action="store_true", help="Also run Stage 7: verify all three exact m=8 2-color bipartite certificates")
    ap.add_argument("--m8-tables-dir", default=None, help="Optional directory containing prebuilt m=8 tables (otherwise rebuilt into build/)")
    ap.add_argument("--keep-build", action="store_true", help="Keep generated build/ binaries and tables after passing")
    ap.add_argument("--build-dir", default=None, help="Temporary build directory (default: ./build, or system temp if repo is read-only)")
    ap.add_argument("--cc", default=None, help="C compiler binary (default: auto-detect cc/gcc/clang)")
    args = ap.parse_args()
    n_stages = 7 if args.with_m8 else 6

    t_total = time.time()
    print("=" * 94, flush=True)
    print("MASTER VERIFICATION SUITE: Asymptotic Harborth Conjecture for K_{n,n,n} (m=7 & m=8 Flag Algebras)", flush=True)
    print(f"Python: {sys.version.split()[0]} | Flags: -B -O -W error | Exact integer/rational certification", flush=True)
    print("=" * 94, flush=True)

    sums = verify_sha256sums()
    if sums is not None:
        print(f"[SHA256SUMS] Verified {sums}/{sums} repository file digests OK.\n", flush=True)
    else:
        print("[SHA256SUMS] Not present yet (skipping manifest pre-check).\n", flush=True)

    # Step 1: Exhaustive m=6 enumeration from first principles & 1-to-1 match vs atlas6.json
    print(f"[1/{n_stages}] Exhaustively enumerating all 683 admissible m=6 classes & cross-checking atlas6.json ...", flush=True)
    t0_m6 = time.time()
    p0 = run_cmd(
        [sys.executable, "-B", "-O", "-W", "error", os.path.join(VER_DIR, "enum_m6.py")],
        label="enum_m6.py",
    )
    require(not p0.stderr.strip(), f"Unexpected stderr in enum_m6.py: {p0.stderr}")
    print(f"      -> {p0.stdout.strip()} ({time.time() - t0_m6:.2f}s)", flush=True)

    # Step 2: Exhaustive Heffter-Edmonds exclusion of all 41 m=6 classes
    print(f"[2/{n_stages}] Verifying spherical unrealizability of all 41 excluded m=6 classes ...", flush=True)
    t1 = time.time()
    p1 = run_cmd(
        [sys.executable, "-B", "-O", "-W", "error", os.path.join(VER_DIR, "verify_planarizations.py")],
        label="verify_planarizations.py",
    )
    require(not p1.stderr.strip(), f"Unexpected stderr in verify_planarizations.py: {p1.stderr}")
    print(f"      -> {p1.stdout.strip()} ({time.time() - t1:.2f}s)", flush=True)

    # Step 3: Compile C99 builders into a freshly created unique build directory
    cc = detect_compiler(args.cc)
    if args.build_dir is not None:
        parent_dir = os.path.abspath(args.build_dir)
        os.makedirs(parent_dir, exist_ok=True)
        build_dir = tempfile.mkdtemp(prefix="knnn_flag_run_", dir=parent_dir)
    else:
        try:
            default_parent = os.path.join(SCRIPT_DIR, "build")
            os.makedirs(default_parent, exist_ok=True)
            build_dir = tempfile.mkdtemp(prefix="knnn_flag_run_", dir=default_parent)
            created_default_parent = True
        except OSError:
            build_dir = tempfile.mkdtemp(prefix="knnn_flag_run_")
            created_default_parent = False
    if args.build_dir is not None:
        created_default_parent = False
    try:
        print(f"[3/{n_stages}] Compiling C99 enumerator & table builders with {os.path.basename(cc)} ...", flush=True)
        t2 = time.time()
        bins = {}
        for name in ("enum_m7", "build_m7_tier1", "build_m7_tier2_blocks", "build_m7_tier3_blocks"):
            src = os.path.join(VER_DIR, f"{name}.c")
            out = os.path.join(build_dir, name)
            run_cmd([cc, "-O3", src, "-o", out], label=f"compile {name}.c")
            bins[name] = out
        use_pure = args.pure_python or (not has_numpy())
        if not use_pure:
            so_out = os.path.join(build_dir, "exact_m7_eval.so")
            run_cmd(
                [cc, "-O3", "-shared", "-fPIC", os.path.join(VER_DIR, "exact_m7_eval.c"), "-o", so_out],
                label="compile exact_m7_eval.c",
            )
        print(f"      -> Compiled all C99 sources in {time.time() - t2:.2f}s (verify7 engine: {'pure Python int' if use_pure else 'C __int128 + Python int'})", flush=True)

        # Step 4: Export m6_flags.txt, enumerate all 164,909 m=7 flags, verify 1-to-1 match vs atlas7.jsonl.gz
        print(f"[4/{n_stages}] Enumerating all 164,909 m=7 flags from atlas6.json & cross-checking atlas7.jsonl.gz ...", flush=True)
        t3 = time.time()
        m6_txt = os.path.join(build_dir, "m6_flags.txt")
        flags_bin = os.path.join(build_dir, "flags_m7.bin")
        export_m6_flags_txt(m6_txt)
        run_cmd([bins["enum_m7"], "1", m6_txt, flags_bin], label="enum_m7")
        n_matched = verify_flags_m7_matches_atlas7(flags_bin, os.path.join(CERT_DIR, "atlas7.jsonl.gz"))
        print(f"      -> PASS: {n_matched:,}/164,909 m=7 flags enumerated & matched 1-to-1 with atlas7.jsonl.gz ({time.time() - t3:.2f}s)", flush=True)

        # Step 5: Build exact integer Tier-1, Tier-2, Tier-3 tables
        print(f"[5/{n_stages}] Building exact integer Tier-1, Tier-2, and Tier-3 product tables ...", flush=True)
        t4 = time.time()
        t1_bin = os.path.join(build_dir, "m7_tier1_data.bin")
        t2_bin = os.path.join(build_dir, "m7_tier2_blocks.bin")
        t3_bin = os.path.join(build_dir, "m7_tier3_blocks.bin")
        run_cmd([bins["build_m7_tier1"], m6_txt, flags_bin, t1_bin], label="build_m7_tier1")
        run_cmd([bins["build_m7_tier2_blocks"], flags_bin, t2_bin], label="build_m7_tier2_blocks")
        run_cmd([bins["build_m7_tier3_blocks"], flags_bin, t3_bin], label="build_m7_tier3_blocks")
        print(f"      -> Built Tier-1 ({os.path.getsize(t1_bin)/(1<<20):.1f} MB), Tier-2 ({os.path.getsize(t2_bin)/(1<<20):.1f} MB), Tier-3 ({os.path.getsize(t3_bin)/(1<<20):.1f} MB) in {time.time() - t4:.2f}s", flush=True)

        # Step 6: Exact integer/rational verification of pure7.json and merged7.json
        print(f"[6/{n_stages}] Verifying exact integer certificates pure7.json and merged7.json ...", flush=True)
        t5 = time.time()
        vcmd = [
            sys.executable,
            "-B",
            "-O",
            "-W",
            "error",
            os.path.join(VER_DIR, "verify7.py"),
            "--tables-dir",
            build_dir,
        ]
        if use_pure:
            vcmd.append("--pure-python")
        vcmd.extend(["pure7.json", "merged7.json"])
        p5 = run_cmd(vcmd, label="verify7.py")
        require(not p5.stderr.strip(), f"Unexpected stderr in verify7.py: {p5.stderr}")
        print(p5.stdout.rstrip(), flush=True)
        print(f"      -> Exact m=7 certificate checks passed in {time.time() - t5:.2f}s", flush=True)

        if args.with_m8:
            print(f"[7/{n_stages}] Verifying exact rational m=8 2-color bipartite certificates & pure K_{{n,n,n}} composition ...", flush=True)
            t6 = time.time()
            m8_so = os.path.join(build_dir, "exact_bip_m8_eval.so")
            run_cmd(
                [cc, "-O3", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
                 os.path.join(VER_DIR, "exact_bip_m8_eval.c"), "-o", m8_so],
                label="compile exact_bip_m8_eval.c",
            )
            if args.m8_tables_dir is not None:
                m8_dir = os.path.abspath(args.m8_tables_dir)
            else:
                m8_dir = build_dir
                for name, extra in [("enum_bip_m8", ["-pthread"]), ("build_bip_m8_blocks", []), ("build_bip_m8_s2s4", [])]:
                    run_cmd([cc, "-O3"] + extra + [os.path.join(VER_DIR, f"{name}.c"), "-o", os.path.join(build_dir, name)],
                            label=f"compile {name}.c")
                f8_bin = os.path.join(m8_dir, "flags_bip_m8.bin")
                meta_bin = os.path.join(m8_dir, "m8_bip_meta.bin")
                s6l7_bin = os.path.join(m8_dir, "m8_bip_s6l7.bin")
                s2s4_bin = os.path.join(m8_dir, "m8_bip_s2s4.bin")
                run_cmd([os.path.join(build_dir, "enum_bip_m8"), flags_bin, f8_bin], label="enum_bip_m8")
                run_cmd([os.path.join(build_dir, "build_bip_m8_blocks"), flags_bin, f8_bin, meta_bin, s6l7_bin], label="build_bip_m8_blocks")
                run_cmd([os.path.join(build_dir, "build_bip_m8_s2s4"), f8_bin, s2s4_bin], label="build_bip_m8_s2s4")
            p6 = run_cmd(
                [sys.executable, "-B", "-O", "-W", "error", os.path.join(VER_DIR, "verify_bip_m8.py"),
                 "--m7-tables-dir", build_dir, "--m8-tables-dir", m8_dir, "--lib", m8_so, "--certs-dir", CERT_DIR],
                label="verify_bip_m8.py",
            )
            require(not p6.stderr.strip(), f"Unexpected stderr in verify_bip_m8.py: {p6.stderr}")
            print(p6.stdout.rstrip(), flush=True)
            print(f"      -> Exact m=8 certificate checks passed in {time.time() - t6:.2f}s", flush=True)
    finally:
        if not args.keep_build and os.path.isdir(build_dir):
            shutil.rmtree(build_dir)
        if not args.keep_build and created_default_parent:
            default_parent = os.path.join(SCRIPT_DIR, "build")
            if os.path.isdir(default_parent) and not os.listdir(default_parent):
                os.rmdir(default_parent)

    elapsed = time.time() - t_total
    print("=" * 94, flush=True)
    print(f"ALL {n_stages}/{n_stages} STEPS PASSED in {elapsed:.2f}s! Conclusions (paper/paper_knnn_flag.tex):", flush=True)
    print("  Thm 1.1(a) Pure m=7 (no external cr bounds): liminf cr(K_{n,n,n})/A(n,n,n) >= 744111616240139909/787320000000000000 (> 0.9451196670)", flush=True)
    print("  Thm 1.1(b) Via Balogh et al. (0.96936):      liminf cr(K_{n,n,n})/A(n,n,n) >= 93696180448118854943/98415000000000000000 (> 0.9520518259)", flush=True)
    print("  Thm 1.1(c) Modulo global K_{n,2n} Zar:       liminf cr(K_{n,n,n})/A(n,n,n) >= 756590780652748747/787320000000000000 (> 0.9609698479)", flush=True)
    if args.with_m8:
        print("  Thm 1.3(a) Pure m=8 bipartite cr/Z:          liminf cr(K_{n,n})/Z(n,n)     >= 22980205177390852913/24000000000000000000 (> 0.9575085490)", flush=True)
        print("  Thm 1.3(b) Pure m=7+m=8 K_{n,n,n} record:    liminf cr(K_{n,n,n})/A(n,n,n) >= 233391754239110487807911172051989/246037500000000000000000000000000 (> 0.9486023644)", flush=True)
        print("  Thm 1.4/Cor 1.5 Stability & Zar >= 1/20:     gamma_8(4/5) > 0.9499923041, gamma_8(6/5) > 0.9405543968 => cr/Z > 1.0005543968 at V_avg >= 1/20", flush=True)
    print("=" * 94, flush=True)


if __name__ == "__main__":
    main()

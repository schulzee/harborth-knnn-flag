r"""Master standalone verification runner for the Asymptotic Harborth Conjecture
for K_{n,n,n} via m=7 Tripartite and m=8 Bipartite Topological Flag Algebras
(v3.1.0, paper/paper_knnn_flag.tex):

Consolidated v3.0.0 Exact Rational Lower Bounds (CPython stdlib arbitrary-precision int):
  - Pure Unconditional K_{n,n,n} (zero Zarankiewicz, zero external crossing estimates):
      liminf cr(K_{n,n,n}) / A(n,n,n) >= 3011601056132682941138075004073531 / 3149280000000000000000000000000000
                                       > 0.9562824061
      (via pure_m8_v3_09563.json + pure m=8 bipartite floor gamma_8^v2(0) = 110372242306411920313/115200000000000000000 > 0.958092381132)
  - Via Balogh et al. (arXiv:2610.25204, 96936/100000, zero Zarankiewicz):
      liminf cr(K_{n,n,n}) / A(n,n,n) >= 94369116990137671751 / 98415000000000000000
                                       > 0.9588895695
  - Modulo Global K_{n,2n} Zarankiewicz (+G1, gamma = 1):
      liminf cr(K_{n,n,n}) / A(n,n,n) >= 1521293297646644731 / 1574640000000000000
                                       > 0.9661213341
  - Exact 2-Color Bipartite Stability Barriers & Three-Cut Coherence Refutations:
      (1) Tet(4) + weighted Oct(6) (Theorem 1.6): R = 1, V_X = 0, V_Y = (3/2)pqr, V_avg = (3/4)pqr <= 1/36.
      (2) Two-Sided Bipartite Stability Refutation (Theorem 1.7, K_{24k,24k}): R = 1, V_X -> 1/144, V_Y -> 25/2304.
      (3) Tripartite Three-Cut Coherence Rigidity Refutation (Theorem 1.8, K_{12k,12k,12k}): C_A=C_B=C_C=Z, cr=H, V_avg -> 1/72.

Also preserves 100% of v2.0.0 backward-compatible verification stages (pure7.json, merged7.json,
bip_m8_pure_cert.json.gz, bip_m8_c08_cert.json.gz, bip_m8_c12_cert.json.gz).

Usage:
    # Full from-scratch m=6/m=7 reconstruction + v2 & v3 verification + stability barrier:
    python3 -B -O run_all_knnn_flag.py

    # Also verify m=8 pure-Python v2 cert (and v2.0.0 m=8 certs if numpy is available):
    python3 -B -O run_all_knnn_flag.py --with-m8 [--jobs 2]

    # Fast v3.0.0 pure-Python verification against prebuilt binary tables (zero C compile, zero numpy):
    python3 -B -O run_all_knnn_flag.py --v3-only --tables-dir DIR [--with-m8] [--jobs 2]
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
    ap = argparse.ArgumentParser(
        description="End-to-end verification for Harborth K_{n,n,n} m=7 & m=8 flag algebras (v3.1.0)."
    )
    ap.add_argument("--v3-only", action="store_true", help="Run only the pure-Python v3.1.0 verifiers (requires --tables-dir or prebuilt tables in ..)")
    ap.add_argument("--tables-dir", default=None, help="Directory with prebuilt m=7 (and optionally m=8) binary tables")
    ap.add_argument("--pure-python", action="store_true", help="Force 100% pure-Python int verification in verify7.py")
    ap.add_argument("--with-m8", action="store_true", help="Also verify exact m=8 2-color bipartite certificates (v3 pure-Python + v2 if numpy present)")
    ap.add_argument("--m8-tables-dir", default=None, help="Optional directory containing prebuilt m=8 tables")
    ap.add_argument("--jobs", type=int, default=1, help="Worker processes (1 or 2) for verify_bip_m8_v2_pure_python.py")
    ap.add_argument("--keep-build", action="store_true", help="Keep generated build/ binaries and tables after passing")
    ap.add_argument("--build-dir", default=None, help="Temporary build directory (default: ./build, or system temp if repo is read-only)")
    ap.add_argument("--cc", default=None, help="C compiler binary (default: auto-detect cc/gcc/clang)")
    args = ap.parse_args()
    require(args.jobs in (1, 2), f"--jobs must be 1 or 2, got {args.jobs}")

    t_total = time.time()
    print("=" * 96, flush=True)
    print("MASTER VERIFICATION SUITE (v3.1.0): Asymptotic Harborth Conjecture for K_{n,n,n} (m=7 & m=8)", flush=True)
    print(f"Python: {sys.version.split()[0]} | Flags: -B -O -W error | Exact integer/rational certification", flush=True)
    print("=" * 96, flush=True)

    sums = verify_sha256sums()
    if sums is not None:
        print(f"[SHA256SUMS] Verified {sums}/{sums} repository file digests OK.\n", flush=True)
    else:
        print("[SHA256SUMS] Not present yet (skipping manifest pre-check).\n", flush=True)

    # Fast pure-Python v3.1.0 mode against prebuilt tables
    if args.v3_only:
        tdir = os.path.abspath(args.tables_dir) if args.tables_dir else os.path.dirname(SCRIPT_DIR)
        n_steps = 4 if args.with_m8 else 3

        print(f"[1/{n_steps}] Verifying exact symbolic one-sided stability barrier (Tet(4) + weighted Oct(6), Thm 1.6) ...", flush=True)
        t_sb = time.time()
        p_sb = run_cmd(
            [sys.executable, "-B", "-O", "-W", "error", os.path.join(VER_DIR, "verify_tet4_oct6_exact_stability_barrier.py")],
            label="verify_tet4_oct6_exact_stability_barrier.py",
        )
        require(not p_sb.stderr.strip(), f"Unexpected stderr in stability barrier verifier: {p_sb.stderr}")
        print(p_sb.stdout.rstrip(), flush=True)
        print(f"      -> One-sided stability barrier passed in {time.time() - t_sb:.2f}s", flush=True)

        print(f"[2/{n_steps}] Verifying exact two-sided bipartite & three-cut refutations (Thms 1.7 & 1.8) ...", flush=True)
        t_a2 = time.time()
        p_a2 = run_cmd(
            [sys.executable, "-B", "-O", "-W", "error", os.path.join(VER_DIR, "verify_twosided_and_threecut_refutations.py")],
            label="verify_twosided_and_threecut_refutations.py",
        )
        require(not p_a2.stderr.strip(), f"Unexpected stderr in two-sided/three-cut verifier: {p_a2.stderr}")
        print(p_a2.stdout.rstrip(), flush=True)
        print(f"      -> Two-sided & three-cut refutations passed in {time.time() - t_a2:.2f}s", flush=True)

        print(f"[3/{n_steps}] Verifying consolidated v3.0.0/v3.1.0 m=7/m=8 certificates (100% pure Python stdlib) ...", flush=True)
        t_v3 = time.time()
        p_v3 = run_cmd(
            [
                sys.executable, "-B", "-O", "-W", "error",
                os.path.join(VER_DIR, "verify_m7_m8_v3_consolidated_09562_09588_09661.py"),
                "--tables-dir", tdir, "--certs-dir", CERT_DIR,
            ],
            label="verify_m7_m8_v3_consolidated_09562_09588_09661.py",
        )
        require(not p_v3.stderr.strip(), f"Unexpected stderr in v3 consolidated verifier: {p_v3.stderr}")
        print(p_v3.stdout.rstrip(), flush=True)
        print(f"      -> Consolidated v3.0.0/v3.1.0 checks passed in {time.time() - t_v3:.2f}s", flush=True)

        if args.with_m8:
            print(f"[4/{n_steps}] Verifying bip_m8_pure_v2_cert.json.gz (100% pure Python stdlib, jobs={args.jobs}) ...", flush=True)
            t_m8 = time.time()
            m8_cmd = [
                sys.executable, "-B", "-O", "-W", "error",
                os.path.join(VER_DIR, "verify_bip_m8_v2_pure_python.py"),
                "--tables-dir", tdir, "--jobs", str(args.jobs),
            ]
            if args.m8_tables_dir is not None:
                m8_cmd.extend(["--m8-tables-dir", os.path.abspath(args.m8_tables_dir)])
            p_m8 = run_cmd(m8_cmd, label="verify_bip_m8_v2_pure_python.py")
            require(not p_m8.stderr.strip(), f"Unexpected stderr in verify_bip_m8_v2_pure_python.py: {p_m8.stderr}")
            print(p_m8.stdout.rstrip(), flush=True)
            print(f"      -> Pure-Python m=8 v2 check passed in {time.time() - t_m8:.2f}s", flush=True)

        print(f"\nALL {n_steps}/{n_steps} v3.1.0 PURE-PYTHON STEPS PASSED in {time.time() - t_total:.2f}s!", flush=True)
        return

    # Full end-to-end reconstruction pipeline (preserving 100% of v2.0.0 + adding v3.0.0 stages)
    n_stages = 9 if args.with_m8 else 8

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

    # Step 3: Exact symbolic stability barriers (Thms 1.6, 1.7, and 1.8)
    print(f"[3/{n_stages}] Verifying exact symbolic stability barriers & three-cut refutations (Thms 1.6, 1.7, 1.8) ...", flush=True)
    t_sb = time.time()
    p_sb = run_cmd(
        [sys.executable, "-B", "-O", "-W", "error", os.path.join(VER_DIR, "verify_tet4_oct6_exact_stability_barrier.py")],
        label="verify_tet4_oct6_exact_stability_barrier.py",
    )
    require(not p_sb.stderr.strip(), f"Unexpected stderr in stability barrier verifier: {p_sb.stderr}")
    p_a2 = run_cmd(
        [sys.executable, "-B", "-O", "-W", "error", os.path.join(VER_DIR, "verify_twosided_and_threecut_refutations.py")],
        label="verify_twosided_and_threecut_refutations.py",
    )
    require(not p_a2.stderr.strip(), f"Unexpected stderr in two-sided/three-cut verifier: {p_a2.stderr}")
    print(f"      -> PASS: Thms 1.6, 1.7, and 1.8 exact stability barriers verified ({time.time() - t_sb:.2f}s)", flush=True)

    # Step 4-5: Either use --tables-dir or compile C99 builders & rebuild m=7 tables from scratch
    cc = None
    if args.build_dir is not None:
        parent_dir = os.path.abspath(args.build_dir)
        os.makedirs(parent_dir, exist_ok=True)
        build_dir = tempfile.mkdtemp(prefix="knnn_flag_run_", dir=parent_dir)
        created_default_parent = False
    else:
        try:
            default_parent = os.path.join(SCRIPT_DIR, "build")
            os.makedirs(default_parent, exist_ok=True)
            build_dir = tempfile.mkdtemp(prefix="knnn_flag_run_", dir=default_parent)
            created_default_parent = True
        except OSError:
            build_dir = tempfile.mkdtemp(prefix="knnn_flag_run_")
            created_default_parent = False

    try:
        use_pure = args.pure_python or (not has_numpy())
        if args.tables_dir is not None:
            m7_tables_dir = os.path.abspath(args.tables_dir)
            flags_bin = os.path.join(m7_tables_dir, "flags_m7.bin")
            print(f"[4/{n_stages}] Using prebuilt m=7 tables in {m7_tables_dir} (skipping C99 m=7 compile) ...", flush=True)
            print(f"[5/{n_stages}] Cross-checking flags_m7.bin 1-to-1 against atlas7.jsonl.gz ...", flush=True)
            t3 = time.time()
            n_matched = verify_flags_m7_matches_atlas7(flags_bin, os.path.join(CERT_DIR, "atlas7.jsonl.gz"))
            print(f"      -> PASS: {n_matched:,}/164,909 m=7 flags matched 1-to-1 ({time.time() - t3:.2f}s)", flush=True)
        else:
            cc = detect_compiler(args.cc)
            print(f"[4/{n_stages}] Compiling C99 enumerator & table builders with {os.path.basename(cc)} ...", flush=True)
            t2 = time.time()
            bins = {}
            for name in ("enum_m7", "build_m7_tier1", "build_m7_tier2_blocks", "build_m7_tier3_blocks"):
                src = os.path.join(VER_DIR, f"{name}.c")
                out = os.path.join(build_dir, name)
                run_cmd([cc, "-O3", src, "-o", out], label=f"compile {name}.c")
                bins[name] = out
            if not use_pure:
                so_out = os.path.join(build_dir, "exact_m7_eval.so")
                run_cmd(
                    [cc, "-O3", "-shared", "-fPIC", os.path.join(VER_DIR, "exact_m7_eval.c"), "-o", so_out],
                    label="compile exact_m7_eval.c",
                )
            print(f"      -> Compiled all C99 sources in {time.time() - t2:.2f}s (verify7 engine: {'pure Python int' if use_pure else 'C __int128 + Python int'})", flush=True)

            print(f"[5/{n_stages}] Enumerating 164,909 m=7 flags & building exact integer Tier-1/2/3 tables ...", flush=True)
            t3 = time.time()
            m6_txt = os.path.join(build_dir, "m6_flags.txt")
            flags_bin = os.path.join(build_dir, "flags_m7.bin")
            export_m6_flags_txt(m6_txt)
            run_cmd([bins["enum_m7"], "1", m6_txt, flags_bin], label="enum_m7")
            n_matched = verify_flags_m7_matches_atlas7(flags_bin, os.path.join(CERT_DIR, "atlas7.jsonl.gz"))
            t1_bin = os.path.join(build_dir, "m7_tier1_data.bin")
            t2_bin = os.path.join(build_dir, "m7_tier2_blocks.bin")
            t3_bin = os.path.join(build_dir, "m7_tier3_blocks.bin")
            run_cmd([bins["build_m7_tier1"], m6_txt, flags_bin, t1_bin], label="build_m7_tier1")
            run_cmd([bins["build_m7_tier2_blocks"], flags_bin, t2_bin], label="build_m7_tier2_blocks")
            run_cmd([bins["build_m7_tier3_blocks"], flags_bin, t3_bin], label="build_m7_tier3_blocks")
            m7_tables_dir = build_dir
            print(f"      -> PASS: {n_matched:,}/164,909 flags + Tier-1/2/3 tables built in {time.time() - t3:.2f}s", flush=True)

        # Step 6: Backward-compatible v2.0.0 m=7 certificate verification (pure7.json, merged7.json)
        print(f"[6/{n_stages}] Verifying v2.0.0 exact integer certificates pure7.json and merged7.json ...", flush=True)
        t5 = time.time()
        vcmd = [
            sys.executable, "-B", "-O", "-W", "error",
            os.path.join(VER_DIR, "verify7.py"),
            "--tables-dir", m7_tables_dir,
        ]
        if use_pure or args.tables_dir is not None:
            vcmd.append("--pure-python")
        vcmd.extend(["pure7.json", "merged7.json"])
        p5 = run_cmd(vcmd, label="verify7.py")
        require(not p5.stderr.strip(), f"Unexpected stderr in verify7.py: {p5.stderr}")
        print(p5.stdout.rstrip(), flush=True)
        print(f"      -> v2.0.0 m=7 certificate checks passed in {time.time() - t5:.2f}s", flush=True)

        # Step 7: Consolidated v3.0.0 pure-Python m=7/m=8 certificate verification
        print(f"[7/{n_stages}] Verifying consolidated v3.0.0 certificates (pure_m8_v3, balogh_v3, merged7_v3) ...", flush=True)
        t_v3 = time.time()
        p_v3 = run_cmd(
            [
                sys.executable, "-B", "-O", "-W", "error",
                os.path.join(VER_DIR, "verify_m7_m8_v3_consolidated_09562_09588_09661.py"),
                "--tables-dir", m7_tables_dir, "--certs-dir", CERT_DIR,
            ],
            label="verify_m7_m8_v3_consolidated_09562_09588_09661.py",
        )
        require(not p_v3.stderr.strip(), f"Unexpected stderr in v3 consolidated verifier: {p_v3.stderr}")
        print(p_v3.stdout.rstrip(), flush=True)
        print(f"      -> Consolidated v3.0.0 checks passed in {time.time() - t_v3:.2f}s", flush=True)

        # Step 8 (with --with-m8): Pure-Python m=8 v2 cert (+ v2.0.0 m=8 C/numpy certs if numpy present)
        if args.with_m8:
            print(f"[8/{n_stages}] Verifying exact m=8 2-color bipartite certificates (v3 pure-Python + v2) ...", flush=True)
            t6 = time.time()
            if args.m8_tables_dir is not None:
                m8_dir = os.path.abspath(args.m8_tables_dir)
            elif args.tables_dir is not None and os.path.isfile(os.path.join(m7_tables_dir, "_scratch_m7_bridge", "m8_bip_meta.bin")):
                m8_dir = os.path.join(m7_tables_dir, "_scratch_m7_bridge")
            elif args.tables_dir is not None and os.path.isfile(os.path.join(m7_tables_dir, "m8_bip_meta.bin")):
                m8_dir = m7_tables_dir
            else:
                if cc is None:
                    cc = detect_compiler(args.cc)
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

            # 8a: 100% pure-Python stdlib verification of bip_m8_pure_v2_cert.json.gz
            p_m8v2 = run_cmd(
                [
                    sys.executable, "-B", "-O", "-W", "error",
                    os.path.join(VER_DIR, "verify_bip_m8_v2_pure_python.py"),
                    "--m7-tables-dir", m7_tables_dir, "--m8-tables-dir", m8_dir,
                    "--jobs", str(args.jobs),
                ],
                label="verify_bip_m8_v2_pure_python.py",
            )
            require(not p_m8v2.stderr.strip(), f"Unexpected stderr in verify_bip_m8_v2_pure_python.py: {p_m8v2.stderr}")
            print(p_m8v2.stdout.rstrip(), flush=True)

            # 8b: Backward-compatible v2.0.0 m=8 C/numpy suite (if numpy & C compiler available)
            if has_numpy():
                if cc is None:
                    cc = detect_compiler(args.cc)
                m8_so = os.path.join(build_dir, "exact_bip_m8_eval.so")
                run_cmd(
                    [cc, "-O3", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
                     os.path.join(VER_DIR, "exact_bip_m8_eval.c"), "-o", m8_so],
                    label="compile exact_bip_m8_eval.c",
                )
                p6 = run_cmd(
                    [sys.executable, "-B", "-O", "-W", "error", os.path.join(VER_DIR, "verify_bip_m8.py"),
                     "--m7-tables-dir", m7_tables_dir, "--m8-tables-dir", m8_dir, "--lib", m8_so, "--certs-dir", CERT_DIR],
                    label="verify_bip_m8.py",
                )
                require(not p6.stderr.strip(), f"Unexpected stderr in verify_bip_m8.py: {p6.stderr}")
                print(p6.stdout.rstrip(), flush=True)
            print(f"      -> Exact m=8 certificate checks passed in {time.time() - t6:.2f}s", flush=True)
            print(f"[9/{n_stages}] All v2.0.0 and v3.0.0 stages complete.", flush=True)
        else:
            print(f"[8/{n_stages}] All m=6/m=7 v2.0.0 & v3.0.0 stages complete (pass --with-m8 to verify m=8 tables).", flush=True)
    finally:
        if not args.keep_build and os.path.isdir(build_dir):
            shutil.rmtree(build_dir)
        if not args.keep_build and created_default_parent:
            default_parent = os.path.join(SCRIPT_DIR, "build")
            if os.path.isdir(default_parent) and not os.listdir(default_parent):
                os.rmdir(default_parent)

    elapsed = time.time() - t_total
    print("=" * 96, flush=True)
    print(f"ALL {n_stages}/{n_stages} STEPS PASSED in {elapsed:.2f}s! Headline v3.1.0 bounds (paper/paper_knnn_flag.tex):", flush=True)
    print("  Pure Unconditional K_{n,n,n} (no Zar, no ext.): >= 3011601056132682941138075004073531/3149280000000000000000000000000000 (> 0.9562824061)", flush=True)
    print("  Via Balogh et al. (0.96936, no Zar):            >= 94369116990137671751/98415000000000000000 (> 0.9588895695)", flush=True)
    print("  Modulo Global K_{n,2n} Zar (+G1, gamma = 1):    >= 1521293297646644731/1574640000000000000 (> 0.9661213341)", flush=True)
    if args.with_m8:
        print("  Pure m=8 bipartite floor gamma_8^v2(0):         >= 110372242306411920313/115200000000000000000 (> 0.958092381132)", flush=True)
    print("  Exact Stability Barriers (Thms 1.6--1.8):       One-sided V_avg<=1/36; Two-sided (1/144, 25/2304); Three-cut V_avg=1/72", flush=True)
    print("=" * 96, flush=True)


if __name__ == "__main__":
    main()

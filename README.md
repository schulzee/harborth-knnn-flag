# Asymptotic Lower Bounds for Harborth's Conjecture on $K_{n,n,n}$ ($m = 7$ Topological Flag Algebras)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24775987.svg)](https://doi.org/10.5281/zenodo.24775987)
[![Latest Release](https://img.shields.io/github/v/release/schulzee/harborth-knnn-flag)](https://github.com/schulzee/harborth-knnn-flag/releases/latest)

**Author:** Thomas Schulze  
Self-contained exact-integer verification bundle and standalone LaTeX preprint ([`paper/paper_knnn_flag.pdf`](paper/paper_knnn_flag.pdf) / [`paper/paper_knnn_flag.tex`](paper/paper_knnn_flag.tex)) for **Theorems 1.1 and 1.2**:

> **Theorem 1.1 ($m = 7$ Topological Flag-Algebra Lower Bounds for $K_{n,n,n}$).**
>
> **(a) Unconditional Pure Topological Bound (No External Crossing-Number Lower Bounds):**
>
> ```math
> \liminf_{n \to \infty} \frac{\mathrm{cr}(K_{n,n,n})}{A(n,n,n)} \ge \frac{744{,}111{,}616{,}240{,}139{,}909}{787{,}320{,}000{,}000{,}000{,}000} > 0.9451196670.
> ```
>
> **(b) Without Zarankiewicz (via Balogh, Layman, Lidický, Pfender, Salazar, Spiro, and Volec 2026, `arXiv:2610.25204`, `0.96936`):**
>
> ```math
> \liminf_{n \to \infty} \frac{\mathrm{cr}(K_{n,n,n})}{A(n,n,n)} \ge \frac{93{,}696{,}180{,}448{,}118{,}854{,}943}{98{,}415{,}000{,}000{,}000{,}000{,}000} > 0.9520518259.
> ```
>
> **(c) Modulo Global $K_{n,2n}$ Zarankiewicz (e.g., Schaefer–Štefankovič 2026, `arXiv:2611.21516`, Theorem 2):**
>
> ```math
> \liminf_{n \to \infty} \frac{\mathrm{cr}(K_{n,n,n})}{A(n,n,n)} \ge \frac{756{,}590{,}780{,}652{,}748{,}747}{787{,}320{,}000{,}000{,}000{,}000} > 0.9609698479 \quad (3.903\%\text{ gap to Harborth}).
> ```

> **Theorem 1.2 (Two-Sided Cylindrical Bipartite $(\alpha, s)$ Obstruction).**
> An explicit sequence of two-sided cylindrical good drawings of $K_{n,n}$ achieves $(s_A, s_B, s, \alpha) \to (3/4, 1/2, 5/8, 1/3)$, refuting $\alpha(K_{n,n}) \ge s - 1/4$ asymptotically and capping any scalar reduction combining a limiting bipartite bound $\alpha \ge f(s)$ with $\beta_0 \ge \frac{1}{2}(1-s) - o(1)$ at $17/18 \approx 0.9444 < 1$.

---

## Reproducing the Entire Proof in One Command

Requirements: **Python 3.10+** and a **C99 compiler** (`cc`/`gcc`/`clang`) to rebuild the temporary $m = 7$ product tables locally (~1.5 GB temporary disk inside `build/`, automatically cleaned on exit; pass `--build-dir DIR` to place build files elsewhere). Zero SAT solvers, zero external binary downloads, zero `assert` statements; pass `--pure-python` for $100\%$ pure-Python arbitrary-precision `int` evaluation in `verify7.py` (zero `numpy` required).

```bash
python3 -B -O run_all_knnn_flag.py
```

---

## Repository Structure

```text
harborth-knnn-flag/
├── paper/           # Standalone LaTeX manuscript (paper_knnn_flag.tex) and compiled PDF (paper_knnn_flag.pdf)
├── verifiers/       # Pure-Python m=6 enumerator + C99 m=7 builders + exact Python integer verifiers
├── certificates/    # Pickle-free JSON/JSONL atlases (683 m=6, 164,909 m=7) & exact integer certs (3.7 MB total)
├── run_all_knnn_flag.py  # Master runner: checks SHA256SUMS, certifies m=6 & m=7 from scratch, checks all bounds
├── SHA256SUMS       # Complete SHA-256 integrity manifest for all 20 repository files
└── README.md
```

---

## Verification Pipeline Map

| Step | Result in `paper/paper_knnn_flag.tex` | Verifier / Builder | Certificate / Atlas |
|---:|---|---|---|
| 1 | Prop. 2.1 (Complete $m = 6$ enumeration from scratch, $N_6 = 683$) | [`enum_m6.py`](verifiers/enum_m6.py) | [`atlas6.json`](certificates/atlas6.json) |
| 2 | Prop. 2.1 (41 excluded $m = 6$ classes unrealizable on $S^2$) | [`verify_planarizations.py`](verifiers/verify_planarizations.py) | [`atlas6.json`](certificates/atlas6.json), [`excluded6.json`](certificates/excluded6.json) |
| 3 | Prop. 2.2 (Complete $m = 7$ relaxation, $N_7 = 164{,}909$) | [`enum_m7.c`](verifiers/enum_m7.c) | [`atlas7.jsonl.gz`](certificates/atlas7.jsonl.gz) |
| 4 | Sec. 3.1 (Exact integer flag-product tables, denom. $60{,}480$) | [`products6.py`](verifiers/products6.py), [`build_m7_tier1.c`](verifiers/build_m7_tier1.c), [`build_m7_tier2_blocks.c`](verifiers/build_m7_tier2_blocks.c), [`build_m7_tier3_blocks.c`](verifiers/build_m7_tier3_blocks.c) | *(rebuilt from scratch into `build/`)* |
| 5 | Theorem 1.1(a) (Pure topological $> 0.9451196670$) | [`verify7.py`](verifiers/verify7.py), [`exact_m7_eval.c`](verifiers/exact_m7_eval.c) | [`pure7.json`](certificates/pure7.json), [`expected.json`](certificates/expected.json) |
| 6 | Theorem 1.1(b)--(c) (`> 0.9520518259` Balogh et al. / `> 0.9609698479` +Zar) | [`verify7.py`](verifiers/verify7.py), [`exact_m7_eval.c`](verifiers/exact_m7_eval.c) | [`merged7.json`](certificates/merged7.json), [`expected.json`](certificates/expected.json) |

---

## AI-Assisted Research & Refereeing Disclosure

The $m = 7$ cutting-plane SDP optimization, exact integer certificate extraction, cylindrical obstruction analysis, verification software, and manuscript were developed with substantial assistance from automated AI mathematical reasoning systems. Every computational step is self-contained and directly auditable by running `python3 -O run_all_knnn_flag.py`. **Neither the manuscript nor the verification bundle has yet been refereed by a human mathematician.** Independent human inspection of both the paper and the verification suite is strongly encouraged.

# Asymptotic Lower Bounds for Harborth's Conjecture on $K_{n,n,n}$ ($m = 7$ Tripartite & $m = 8$ Bipartite Flag Algebras)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24775987.svg)](https://doi.org/10.5281/zenodo.24775987)
[![Latest Release](https://img.shields.io/github/v/release/schulzee/harborth-knnn-flag)](https://github.com/schulzee/harborth-knnn-flag/releases/latest)

**Author:** Thomas Schulze  
Self-contained exact-integer verification bundle and standalone LaTeX preprint ([`paper/paper_knnn_flag.pdf`](paper/paper_knnn_flag.pdf) / [`paper/paper_knnn_flag.tex`](paper/paper_knnn_flag.tex)) for **Theorems 1.1--1.4 and Corollary 1.5**:

> **Theorem 1.1 ($m = 7$ Topological Flag-Algebra Lower Bounds for $K_{n,n,n}$).**
> - **(a) Pure $m = 7$ Topological Bound (No External Crossing-Number Estimates):** $\liminf_{n \to \infty} \mathrm{cr}(K_{n,n,n})/A(n,n,n) \ge \frac{744{,}111{,}616{,}240{,}139{,}909}{787{,}320{,}000{,}000{,}000{,}000} > \mathbf{0.9451196670}$.
> - **(b) Without Zarankiewicz (via Balogh et al. 2026, `arXiv:2610.25204`, `0.96936`):** $\liminf_{n \to \infty} \mathrm{cr}(K_{n,n,n})/A(n,n,n) \ge \frac{93{,}696{,}180{,}448{,}118{,}854{,}943}{98{,}415{,}000{,}000{,}000{,}000{,}000} > \mathbf{0.9520518259}$.
> - **(c) Modulo Global $K_{n,2n}$ Zarankiewicz (e.g., Schaefer--Štefankovič 2026, `arXiv:2611.21516`, Thm. 2):** $\liminf_{n \to \infty} \mathrm{cr}(K_{n,n,n})/A(n,n,n) \ge \frac{756{,}590{,}780{,}652{,}748{,}747}{787{,}320{,}000{,}000{,}000{,}000} > \mathbf{0.9609698479}$ ($3.903\%$ gap to Harborth).

> **Theorem 1.3 (NEW in `v2.0.0` — Order-$8$ Bipartite Bound & Improved Pure $K_{n,n,n}$ Lower Bound, Zero External Crossing-Number Estimates).**
> - **(a) Pure $m = 8$ 2-Color Bipartite Bound:** $\liminf_{n \to \infty} \mathrm{cr}(K_{n,n})/Z(n,n) \ge \gamma_8(0) := \frac{22{,}980{,}205{,}177{,}390{,}852{,}913}{24{,}000{,}000{,}000{,}000{,}000{,}000} > \mathbf{0.9575085490}$.
> - **(b) Improved Pure $K_{n,n,n}$ Bound (Composed with `merged7.json` via Merged-Side $K_{n,2n}$ Sampling):**
>   ```math
>   \liminf_{n \to \infty} \frac{\mathrm{cr}(K_{n,n,n})}{A(n,n,n)} \ge \frac{233{,}391{,}754{,}239{,}110{,}487{,}807{,}911{,}172{,}051{,}989}{246{,}037{,}500{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000} > 0.9486023644
>   ```
>   (`+0.0034826974` over Theorem 1.1(a), using zero external crossing-number estimates).

> **Theorem 1.4 & Corollary 1.5 (NEW in `v2.0.0` — Quantitative $m = 8$ Bipartite Stability & Crossing Lower Bound Above $5\%$ Coherence).**
> For every good drawing $D$ of $K_{m,N}$ with $m, N \ge k \ge 8$ and $c \in \{4/5, 6/5\}$, $\mathrm{cr}(D)/Z(m,N) - c\,V_{\mathrm{avg}}(D) \ge \gamma_8(c) - (C+12)/k$, with $\gamma_8(4/5) = \frac{24{,}319{,}802{,}986{,}596{,}587{,}733}{25{,}600{,}000{,}000{,}000{,}000{,}000} > \mathbf{0.9499923041}$ and $\gamma_8(6/5) = \frac{60{,}195{,}481{,}398{,}608{,}268{,}263}{64{,}000{,}000{,}000{,}000{,}000{,}000} > \mathbf{0.9405543968}$. Consequently, every sequence of good drawings $D_{m,N}$ of $K_{m,N}$ ($\min(m,N)\to\infty$) with $\liminf V_{\mathrm{avg}}(D_{m,N}) \ge v_* \approx 0.0495380026 < 1/20$ satisfies $\liminf \mathrm{cr}(D_{m,N})/Z(m,N) \ge 1$ (in particular, $\liminf V_{\mathrm{avg}}(D_{m,N}) \ge 1/20$ forces $\liminf \mathrm{cr}(D_{m,N})/Z(m,N) > \mathbf{1.0005543968}$, using zero external crossing-number estimates).

> **Theorem 1.2 (Two-Sided Cylindrical Bipartite $(\alpha, s)$ Obstruction).**
> An explicit sequence of two-sided cylindrical good drawings of $K_{n,n}$ achieves $(s_A, s_B, s, \alpha) \to (3/4, 1/2, 5/8, 1/3)$, refuting $\alpha(K_{n,n}) \ge s - 1/4$ asymptotically and capping any scalar reduction combining $\alpha \ge f(s)$ with $\beta_0 \ge \frac{1}{2}(1-s) - o(1)$ at $17/18 \approx 0.9444 < 1$.

---

## Reproducing the Entire Proof in One Command

Requirements: **Python 3.10+** and a **GCC/Clang-compatible C99 environment** (with POSIX `pthread`, `__int128`, `__builtin_{mul,add}_overflow`, and little-endian native struct layouts; plus `numpy` for `--with-m8`). Zero SAT solvers, zero external binary downloads, zero `assert` statements. `SHA256SUMS` covers all 29 release files (every file except `SHA256SUMS` itself).

```bash
# Stages 1--6: Full m=6 & m=7 reconstruction + exact verification (~1.5 GB temp disk)
python3 -B -O run_all_knnn_flag.py

# Stages 1--7: Also rebuild & verify all three exact m=8 bipartite certificates (~11 GB temp disk, requires numpy)
python3 -B -O run_all_knnn_flag.py --with-m8
```

*(Pass `--pure-python` for 100% pure-Python `int` evaluation in `verify7.py`, `--m8-tables-dir DIR` to reuse prebuilt $m=8$ tables, or `--build-dir DIR` to place build files elsewhere.)*

---

## Verification Pipeline Map

| Step | Result in `paper/paper_knnn_flag.tex` | Verifier / Builder | Certificate / Atlas |
|---:|---|---|---|
| 1 | Prop. 2.1 (Complete $m = 6$ enumeration, $N_6 = 683$) | [`enum_m6.py`](verifiers/enum_m6.py) | [`atlas6.json`](certificates/atlas6.json) |
| 2 | Prop. 2.1 (41 excluded $m = 6$ classes unrealizable on $S^2$) | [`verify_planarizations.py`](verifiers/verify_planarizations.py) | [`atlas6.json`](certificates/atlas6.json), [`excluded6.json`](certificates/excluded6.json) |
| 3 | Prop. 2.2 (Complete $m = 7$ relaxation, $N_7 = 164{,}909$) | [`enum_m7.c`](verifiers/enum_m7.c) | [`atlas7.jsonl.gz`](certificates/atlas7.jsonl.gz) |
| 4 | Sec. 3.1 (Exact $m = 7$ integer flag-product tables, denom. $60{,}480$) | [`products6.py`](verifiers/products6.py), [`build_m7_tier1.c`](verifiers/build_m7_tier1.c), [`build_m7_tier2_blocks.c`](verifiers/build_m7_tier2_blocks.c), [`build_m7_tier3_blocks.c`](verifiers/build_m7_tier3_blocks.c) | *(rebuilt into `build/`)* |
| 5--6 | Theorem 1.1(a)--(c) (`> 0.9451196670` pure, `> 0.9520518259` Balogh, `> 0.9609698479` +Zar) | [`verify7.py`](verifiers/verify7.py), [`exact_m7_eval.c`](verifiers/exact_m7_eval.c) | [`pure7.json`](certificates/pure7.json), [`merged7.json`](certificates/merged7.json), [`expected.json`](certificates/expected.json) |
| 7 | Theorems 1.3--1.4 & Cor. 1.5 (`> 0.9575085490` pure $K_{n,n}$, `> 0.9486023644` pure $K_{n,n,n}$, stability `c = 4/5, 6/5`, $\liminf \mathrm{cr}(D_{m,N})/Z > 1.0005543968$ when $\liminf V_{\mathrm{avg}} \ge 1/20$) | [`enum_bip_m8.c`](verifiers/enum_bip_m8.c), [`build_bip_m8_blocks.c`](verifiers/build_bip_m8_blocks.c), [`build_bip_m8_s2s4.c`](verifiers/build_bip_m8_s2s4.c), [`exact_bip_m8_eval.c`](verifiers/exact_bip_m8_eval.c), [`verify_bip_m8.py`](verifiers/verify_bip_m8.py) | [`bip_m8_pure_cert.json.gz`](certificates/bip_m8_pure_cert.json.gz), [`bip_m8_c08_cert.json.gz`](certificates/bip_m8_c08_cert.json.gz), [`bip_m8_c12_cert.json.gz`](certificates/bip_m8_c12_cert.json.gz), [`expected.json`](certificates/expected.json) |

---

## AI-Assisted Research & Refereeing Disclosure

The $m = 7$ and $m = 8$ cutting-plane SDP optimizations, exact integer certificate extractions, cylindrical obstruction analysis, verification software, and manuscript were developed with substantial assistance from automated AI mathematical reasoning systems. Every computational step is self-contained and directly auditable via `run_all_knnn_flag.py`. **Neither the manuscript nor the verification bundle has yet been refereed by a human mathematician.** Independent human inspection of both the paper and the verification suite is strongly encouraged.

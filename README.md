# Asymptotic Lower Bounds and Stability Barriers for Harborth's Conjecture on $K_{n,n,n}$ ($m = 7$ Tripartite & $m = 8$ Bipartite Flag Algebras)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24775987.svg)](https://doi.org/10.5281/zenodo.24775987)
[![Latest Release](https://img.shields.io/github/v/release/schulzee/harborth-knnn-flag)](https://github.com/schulzee/harborth-knnn-flag/releases/latest)

**Author:** Thomas Schulze  
Self-contained exact-integer verification bundle (`v3.1.0`) and standalone LaTeX preprint ([`paper/paper_knnn_flag.pdf`](paper/paper_knnn_flag.pdf) / [`paper/paper_knnn_flag.tex`](paper/paper_knnn_flag.tex)) for **Theorems 1.1--1.8 and Corollary 1.5**.

All bounds below concern the **general topological** crossing number $\mathrm{cr}(K_{n,n,n})$ (classical baseline $2/3 \approx 0.6667$ by Gethner et al., 2017; $56/81 \approx 0.6914$ via Ouyang, 2025), which is strictly distinct from the **rectilinear (straight-line)** crossing number $\overline{\mathrm{cr}}(K_{n,n,n}) \ge \mathrm{cr}(K_{n,n,n})$ ($> 0.973$ in Gethner et al., 2017). Harborth's conjecture for general $l \ge 3$ remains open.

> **Theorem 1.1 (NEW in `v3.0.0` — Consolidated $m = 7 / m = 8$ Topological Flag-Algebra Lower Bounds for $K_{n,n,n}$).**
> Verified end-to-end in **100% CPython standard-library arbitrary-precision integer arithmetic** (zero floating-point operations, zero NumPy, zero custom C evaluators):
> - **(a) Pure Unconditional Topological Bound (Zero Zarankiewicz, Zero External Crossing-Number Estimates):**
>   ```math
>   \liminf_{n \to \infty} \frac{\mathrm{cr}(K_{n,n,n})}{A(n,n,n)} \ge \frac{3{,}011{,}601{,}056{,}132{,}682{,}941{,}138{,}075{,}004{,}073{,}531}{3{,}149{,}280{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000} > 0.9562824061
>   ```
>   (`+0.0076800417` over `v2.0.0`'s $0.9486023644$; composing [`pure_m8_v3_09563.json`](certificates/pure_m8_v3_09563.json) with $\gamma_8^{\mathrm{v2}}(0)$ from Theorem 1.3(a)).
> - **(b) Without Zarankiewicz (via Balogh et al., 2026, `arXiv:2610.25204`, `96936/100000`):**
>   ```math
>   \liminf_{n \to \infty} \frac{\mathrm{cr}(K_{n,n,n})}{A(n,n,n)} \ge \frac{94{,}369{,}116{,}990{,}137{,}671{,}751}{98{,}415{,}000{,}000{,}000{,}000{,}000} > 0.9588895695
>   ```
>   (`+0.0068377436` over `v2.0.0`'s $0.9520518259$; [`balogh_v3_09589.json`](certificates/balogh_v3_09589.json)).
> - **(c) Conditional on Global $K_{n,2n}$ Zarankiewicz (`+G1`, $\gamma = 1$, e.g., Schaefer--Štefankovič, 2026, `arXiv:2611.21516`, Thm. 2):**
>   ```math
>   \liminf_{n \to \infty} \frac{\mathrm{cr}(K_{n,n,n})}{A(n,n,n)} \ge \frac{1{,}521{,}293{,}297{,}646{,}644{,}731}{1{,}574{,}640{,}000{,}000{,}000{,}000} > 0.9661213341
>   ```
>   (`+0.0051514862` over `v2.0.0`'s $0.9609698479$, reducing the remaining asymptotic gap to Harborth's conjecture to $3.388\%$; [`merged7_v3_09661.json`](certificates/merged7_v3_09661.json)).

> **Theorem 1.3 (UPDATED in `v3.0.0` — Converged Pure Order-$8$ Bipartite Floor & Pure $K_{n,n,n}$ Composition, Zero External Crossing-Number Estimates).**
> - **(a) Converged Pure $m = 8$ 2-Color Bipartite Bound ([`bip_m8_pure_v2_cert.json.gz`](certificates/bip_m8_pure_v2_cert.json.gz)):**
>   ```math
>   \liminf_{n \to \infty} \frac{\mathrm{cr}(K_{n,n})}{Z(n,n)} \ge \gamma_8^{\mathrm{v2}}(0) := \frac{110{,}372{,}242{,}306{,}411{,}920{,}313}{115{,}200{,}000{,}000{,}000{,}000{,}000} > 0.958092381132
>   ```
>   (`+0.0005838321` over `v2.0.0`'s $\gamma_8(0) > 0.9575085490$), verified across all $357{,}491$ order-$8$ flags and $888$ order-$7$ bipartite flags in **100% CPython standard-library arbitrary-precision integer arithmetic** ([`verify_bip_m8_v2_pure_python.py`](verifiers/verify_bip_m8_v2_pure_python.py), zero NumPy, zero custom C evaluator).
> - **(b) Pure $K_{n,n,n}$ Composition:** Composing Part (a) with [`pure_m8_v3_09563.json`](certificates/pure_m8_v3_09563.json) via merged-side $K_{n,2n}$ sampling yields Theorem 1.1(a) ($> 0.9562824061$).

> **Theorem 1.6 (from `v3.0.0` — Exact One-Sided Bipartite Stability Barrier: $\mathrm{Tet}(4) + \text{weighted }\mathrm{Oct}(6)$).**
> An explicit continuous family of spherical geodesic good drawings $D(t; a, b, c)$ of $K_{4t, 2M}$ ($M = a + b + c$) attains the Zarankiewicz bound $\mathrm{cr}(D(t; a, b, c)) = Z(4t, 2M) = 2t(2t-1)M(M-1)$ identically for all positive integers $(t; a, b, c)$, with limiting densities $(R, V_X, V_Y, V_{\mathrm{avg}}) = (1, 0, \frac{3}{2}pqr, \frac{3}{4}pqr)$ over $(p, q, r) \in \Delta_2$ ($V_{\mathrm{avg}} \in [0, 1/36]$). This refutes every linear bipartite stability inequality $R(K_{n,n}) \ge 1 + c_{\mathrm{bip}} V_{\mathrm{avg}}$ ($c_{\mathrm{bip}} > 0$) and dominates the $K_{n,2n}$ marginal coherence ($V_{\mathrm{avg}} \approx 0.017042$) of our $m = 7$ $+G_1$ primal optimum at $R = 1$. Certified symbolically and on $6$ finite 3D spherical blowups up to $K_{12,12}$ in [`verify_tet4_oct6_exact_stability_barrier.py`](verifiers/verify_tet4_oct6_exact_stability_barrier.py) ($< 1\text{ s}$).

> **Theorems 1.7 & 1.8 (NEW in `v3.1.0` — Exact Refutations of Two-Sided Bipartite Stability & Tripartite Three-Cut Coherence Rigidity).**
> Certified in **100% CPython standard-library arbitrary-precision integer & rational arithmetic** (`AST: floats=0, /=0, assert=0`, `72` `require` calls, `32,400/32,400` + `34,416/34,416` Case-1 2-clone checks, `0` triple crossings) via [`verify_twosided_and_threecut_refutations.py`](verifiers/verify_twosided_and_threecut_refutations.py):
> - **Theorem 1.7 (Two-Sided Bipartite Stability Refutation):** Explicit spherical geodesic good drawings $D_k^{\mathrm{bip}}$ of $K_{24k, 24k}$ ($k \ge 1$, from $T_1 \cup O_2$ vs. $O_1 \cup T_2$) satisfy $\mathrm{cr}(D_k^{\mathrm{bip}}) \equiv Z(24k, 24k)$ ($R \equiv 1$ identically) with **both sides simultaneously coherent**: $\lim V_X = \frac{1}{144} > 0$ (sharp $V_X > 0$ for $k \ge 6$) and $\lim V_Y = \frac{25}{2304} > 0$ (sharp $V_Y > 0$ for $k \ge 4$). This refutes every exact inequality $R \ge 1 + f(V_X, V_Y)$ with $f > 0$ on $(0, 1]^2$, and every asymptotic inequality $R \ge 1 + f(V_X, V_Y) - o(1)$ where $f$ is lower semicontinuous at $L = (\frac{1}{144}, \frac{25}{2304})$ with $f(L) > 0$ (including $c\min(V_X, V_Y)$ and $c\,V_X V_Y$).
> - **Theorem 1.8 (Tripartite Three-Cut Coherence Rigidity Refutation):** Explicit spherical geodesic good drawings $D_k^{\mathrm{tri}}$ of $K_{12k, 12k, 12k}$ ($k \ge 1$, from $\mathrm{Tet}(4)$, $\mathrm{Oct}_1(6)$, and rotated $\mathrm{Oct}_2(6)$) satisfy $C_A \equiv C_B \equiv C_C \equiv Z(12k, 24k)$ ($R_A \equiv R_B \equiv R_C \equiv 1$), $X_{AB} \equiv X_{AC} \equiv X_{BC} \equiv Z(12k, 12k)$, and $\mathrm{cr}(D_k^{\mathrm{tri}}) \equiv H(12k, 12k, 12k)$ identically, while all three $K_{n,2n}$ cuts simultaneously achieve strictly positive limiting average coherence ($\frac{1}{36}, \frac{1}{144}, \frac{1}{144}$; three-cut average $\lim V_{\mathrm{avg}} = \frac{1}{72} > 0$). This refutes $R_A, R_B, R_C \to 1 \Rightarrow V_{\mathrm{avg}} \to 0$ and establishes asymptotic non-uniqueness (in rotation-system density) among drawings attaining Harborth's bound $H(n,n,n)$.

> **Theorem 1.4 & Corollary 1.5 (Preserved from `v2.0.0` — Quantitative $m = 8$ Bipartite Stability & Crossing Lower Bound Above $5\%$ Coherence).**
> For every good drawing $D$ of $K_{m,N}$ with $m, N \ge k \ge 8$ and $c \in \{4/5, 6/5\}$, $\mathrm{cr}(D)/Z(m,N) - c\,V_{\mathrm{avg}}(D) \ge \gamma_8(c) - (C+12)/k$, with $\gamma_8(4/5) = \frac{24{,}319{,}802{,}986{,}596{,}587{,}733}{25{,}600{,}000{,}000{,}000{,}000{,}000} > \mathbf{0.9499923041}$ and $\gamma_8(6/5) = \frac{60{,}195{,}481{,}398{,}608{,}268{,}263}{64{,}000{,}000{,}000{,}000{,}000{,}000} > \mathbf{0.9405543968}$. Consequently, every sequence of good drawings $D_{m,N}$ of $K_{m,N}$ ($\min(m,N)\to\infty$) with $\liminf V_{\mathrm{avg}}(D_{m,N}) \ge v_* \approx 0.0495380026 < 1/20$ satisfies $\liminf \mathrm{cr}(D_{m,N})/Z(m,N) \ge 1$ (and $> \mathbf{1.0005543968}$ when $\liminf V_{\mathrm{avg}} \ge 1/20$, using zero external crossing-number estimates).

> **Theorem 1.2 (Preserved from `v2.0.0` — Two-Sided Cylindrical Bipartite $(\alpha, s)$ Obstruction).**
> An explicit sequence of two-sided cylindrical good drawings of $K_{n,n}$ achieves $(s_A, s_B, s, \alpha) \to (3/4, 1/2, 5/8, 1/3)$, refuting $\alpha(K_{n,n}) \ge s - 1/4$ asymptotically and capping any scalar reduction combining $\alpha \ge f(s)$ with $\beta_0 \ge \frac{1}{2}(1-s) - o(1)$ at $17/18 \approx 0.9444 < 1$.

---

## Reproducing the Entire Proof in One Command

Requirements: **Python 3.10+** (all four `v3.1.0` verifiers use **100% CPython standard library only**: zero NumPy, zero custom C evaluators, zero floating-point operations, zero floating-point division (`/`) operators, zero `assert` statements) plus a **GCC/Clang-compatible C99 environment** (POSIX `pthread`, `__int128`, `__builtin_{mul,add}_overflow`, little-endian native struct layouts) to rebuild binary tables from scratch (and `numpy` only for the legacy `v2.0.0` `verify_bip_m8.py` stability verifier). Zero SAT solvers, zero external binary downloads. `SHA256SUMS` covers all **37** release files (every file except `SHA256SUMS` itself).

```bash
# Stages 1--7: Full m=6 & m=7 reconstruction from scratch + v2 & v3 m=7 verification + exact stability barrier (~1.5 GB temp disk)
python3 -B -O run_all_knnn_flag.py

# Stages 1--9: Also rebuild (or reuse) m=8 tables + verify v3 pure-Python m=8 floor AND v2 m=8 stability certificates (~11 GB temp disk)
python3 -B -O run_all_knnn_flag.py --with-m8

# Fast v3.1.0 pure-Python verification of all 4 verifiers against prebuilt m=7 and m=8 binary tables (zero C compilation, zero NumPy)
python3 -B -O run_all_knnn_flag.py --v3-only --tables-dir /path/to/tables --with-m8 --jobs 2
```

*(Pass `--tables-dir DIR` to reuse prebuilt $m=7$ and $m=8$ tables, `--m8-tables-dir DIR` for $m=8$ tables only, `--jobs 2` for parallel block evaluation in `verify_bip_m8_v2_pure_python.py`, `--pure-python` for pure-Python `verify7.py`, or `--build-dir DIR` to place build files elsewhere.)*

---

## Verification Pipeline Map

| Step | Result in `paper/paper_knnn_flag.tex` | Verifier / Builder | Certificate / Atlas |
|---:|---|---|---|
| 1 | Prop. 2.1 (Complete $m = 6$ enumeration, $N_6 = 683$) | [`enum_m6.py`](verifiers/enum_m6.py) | [`atlas6.json`](certificates/atlas6.json) |
| 2 | Prop. 2.1 (41 excluded $m = 6$ classes unrealizable on $S^2$) | [`verify_planarizations.py`](verifiers/verify_planarizations.py) | [`atlas6.json`](certificates/atlas6.json), [`excluded6.json`](certificates/excluded6.json) |
| 3 | Prop. 2.2 (Complete $m = 7$ relaxation, $N_7 = 164{,}909$) | [`enum_m7.c`](verifiers/enum_m7.c) | [`atlas7.jsonl.gz`](certificates/atlas7.jsonl.gz) |
| 4 | Sec. 3.1 (Exact $m = 7$ integer flag-product tables, denom. $60{,}480$) | [`products6.py`](verifiers/products6.py), [`build_m7_tier1.c`](verifiers/build_m7_tier1.c), [`build_m7_tier2_blocks.c`](verifiers/build_m7_tier2_blocks.c), [`build_m7_tier3_blocks.c`](verifiers/build_m7_tier3_blocks.c) | *(rebuilt into `build/`)* |
| 5 | **Theorem 1.6 (`v3.0.0`)** Exact $\mathrm{Tet}(4) + \text{weighted }\mathrm{Oct}(6)$ one-sided stability barrier (`cr == Z` identically, $V_{\mathrm{avg}} = \frac{3}{4}pqr \le \frac{1}{36}$) | [`verify_tet4_oct6_exact_stability_barrier.py`](verifiers/verify_tet4_oct6_exact_stability_barrier.py) | *(self-contained exact symbolic + 3D geodesic)* |
| 6 | **Theorems 1.7 & 1.8 (`v3.1.0`)** Exact two-sided bipartite stability ($V_X \to \frac{1}{144}, V_Y \to \frac{25}{2304}$) & three-cut coherence rigidity ($V_{\mathrm{avg}} \to \frac{1}{72}$) refutations | [`verify_twosided_and_threecut_refutations.py`](verifiers/verify_twosided_and_threecut_refutations.py) | *(self-contained exact $\mathbb{Z}[k]$ + 3D geodesic)* |
| 7 | **Theorem 1.1(a)--(c) (`v3.0.0`)** Consolidated pure-Python $m = 7$ bounds (`> 0.9562824061` Pure, `> 0.9588895695` Balogh, `> 0.9661213341` $+G_1$ Zar) | [`verify_m7_m8_v3_consolidated_09562_09588_09661.py`](verifiers/verify_m7_m8_v3_consolidated_09562_09588_09661.py) | [`pure_m8_v3_09563.json`](certificates/pure_m8_v3_09563.json), [`balogh_v3_09589.json`](certificates/balogh_v3_09589.json), [`merged7_v3_09661.json`](certificates/merged7_v3_09661.json), [`expected.json`](certificates/expected.json) |
| 8 | **Theorem 1.3(a) (`v3.0.0`)** Converged pure-Python $m = 8$ bipartite floor ($\gamma_8^{\mathrm{v2}}(0) > 0.958092381132$) | [`enum_bip_m8.c`](verifiers/enum_bip_m8.c), [`build_bip_m8_blocks.c`](verifiers/build_bip_m8_blocks.c), [`build_bip_m8_s2s4.c`](verifiers/build_bip_m8_s2s4.c), [`verify_bip_m8_v2_pure_python.py`](verifiers/verify_bip_m8_v2_pure_python.py) | [`bip_m8_pure_v2_cert.json.gz`](certificates/bip_m8_pure_v2_cert.json.gz), [`expected.json`](certificates/expected.json) |
| 9 | Legacy `v2.0.0` $m = 7$ bounds (`> 0.9451196670`, `> 0.9520518259`, `> 0.9609698479`) | [`verify7.py`](verifiers/verify7.py), [`exact_m7_eval.c`](verifiers/exact_m7_eval.c) | [`pure7.json`](certificates/pure7.json), [`merged7.json`](certificates/merged7.json), [`expected.json`](certificates/expected.json) |
| 10 | Theorems 1.4 & Cor. 1.5 (`v2.0.0` $m = 8$ stability `c = 4/5, 6/5`, $> 1.0005543968$ at $V_{\mathrm{avg}} \ge 1/20$, plus legacy $\gamma_8(0) > 0.9575085490$) | [`exact_bip_m8_eval.c`](verifiers/exact_bip_m8_eval.c), [`verify_bip_m8.py`](verifiers/verify_bip_m8.py) | [`bip_m8_pure_cert.json.gz`](certificates/bip_m8_pure_cert.json.gz), [`bip_m8_c08_cert.json.gz`](certificates/bip_m8_c08_cert.json.gz), [`bip_m8_c12_cert.json.gz`](certificates/bip_m8_c12_cert.json.gz), [`expected.json`](certificates/expected.json) |

---

## AI-Assisted Research & Refereeing Disclosure

The $m = 7$ and $m = 8$ cutting-plane SDP optimizations, exact integer certificate extractions, cylindrical and $\mathrm{Tet}(4) + \text{weighted }\mathrm{Oct}(6)$ obstruction analyses, verification software, and manuscript were developed with substantial assistance from automated AI mathematical reasoning systems (and audited by independent AI referee models). Every computational step is self-contained and directly auditable via `run_all_knnn_flag.py`. **Neither the manuscript nor the verification bundle has yet been refereed by a human mathematician.** Independent human inspection of both the paper and the verification suite is strongly encouraged.

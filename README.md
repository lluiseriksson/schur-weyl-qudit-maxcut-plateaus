# Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Licenses:** Manuscript `CC-BY-4.0`; Lean 4 formalization and Python verification suite `MIT`.

## Main Results

We establish the exact representation-theoretic structure of $\mathrm{SU}(d)$ Swap Quantum Max-Cut ($d$-QMC) on an arbitrary positively weighted graph $G = (V, E, w)$ on $n$ vertices, $\mathrm{QMC}_d(G) := \lambda_{\max}\bigl(\sum_{\{u,v\}\in E} w_{uv}(I - \mathrm{SWAP}_{uv})/2\bigr)$ on $(\mathbb{C}^d)^{\otimes n}$:

1. **Aldous Conjugation Duality & Resolution of $(n-1)$-QMC (Theorem 2.1):** Conjugating Young diagrams ($\lambda \leftrightarrow \lambda'$) proves $\mathrm{QMC}_d(G) = W(G) - \min_{\mu_1 \le d}\lambda_{\min}(\rho_\mu(H_{\mathrm{swap}}(G)))$. Caputo–Liggett–Richthammer's proof of Aldous's spectral gap conjecture yields the exact universal law $\mathrm{QMC}_{n-1}(G) = W(G) - \frac{1}{2}\lambda_2(L(G))$ for every weighted graph $G$ — resolving the $(n-1)$-QMC problem left open as "currently beyond reach" in Klep–Štrekelj–Volčič (*Quantum* **10**, 2203, 2026). The hook irrep $(d, 1^{n-d})$ yields the universal free-fermion lower bound $\mathrm{QMC}_d(G) \ge \mathrm{FF}_d(G) := W(G) - \frac{1}{2}\sum_{j=2}^{n-d+1}\lambda_j(L(G))$ (exact on stars $K_{1,a}$ for all $d$, strictly beaten at $d \le n-2$ on cycles, paths, cliques, and complete bipartite graphs).
2. **Complete Graphs & Tight-Frame Entanglement Excess (Theorem 3.1):** Pairing the balanced-rectangle Schur–Weyl optimum on $K_n$ with truncated $d \times n$ DFT harmonic tight frames saturating Welch's bound proves $\mathrm{PROD}_d(K_n) = \frac{n^2}{4}(1 - 1/d)$ for every $n \ge d$, yielding exact entanglement excess $\frac{n(d-1)}{4}$ and ratio $1 + d/n$ whenever $d \mid n$.
3. **Exact All-$(a,b)$ Qutrit Complete-Bipartite Law & Collapse Dichotomy (Theorem 4.1):** For all $a \ge b \ge 1$, $\mathrm{QMC}_3(K_{a,b}) = \frac{ab + \min(a, 2b)}{2}$, proved analytically via greedy convexity from Weyl's inequality $\lambda_3 \le \min(\mu_2+\nu_2, \mu_3+\nu_1)$ and star subadditivity (formally verified for all $a \ge b \ge 1$ in standalone Lean 4). Consequently, $\mathrm{QMC}_3(K_{a,b}) = \mathrm{QMC}_2(K_{a,b}) \iff a = b$.
4. **Divisor-Rectangle Plateaus & Infinite Odd-$a$ Persistence at $d=5$ (Theorem 5.1):** Vertical row-stacking on $r$-partite graphs $K_{a_1,\dots,a_r}$ obeys the exact column-inner-product gain $\sum_{s<t}\sum_j (\mu^{(s)})'_j(\mu^{(t)})'_j$. Exact Littlewood–Richardson exhaustion certifies zero-gain plateaus at every $d = 2k \to 2k+1$ ($k \mid a$, $a \le 6$) on $K_{a,a}$ and $d = r \to r+1$ on $K_{2,2,2}, K_{3,3,3}, K_{2,2,2,2}$. For all $m \ge 2t \ge 2$ ($a = 2m+t$), horizontal merging $\mu=\nu=(m,m,t) \to \lambda=(m^4,2t)$ achieves exact gain $2a + t(2-t)$ with $c^\lambda_{\mu,\nu} \ge 1$ via an explicit Yamanouchi skew tableau: fixing $t = 1$ proves Klep–Štrekelj–Volčič's $K_{5,5}, d=5$ anomaly (*Quantum* 2026, Rem. 7.9) persists for **every odd $a \ge 5$** ($\mathrm{QMC}_5(K_{a,a}) \ge (a+1)^2/2 > (a^2+2a)/2$), whereas $t=2$ ties and $t \ge 3$ strictly loses.
5. **Galois-Conjugate Spectral Shifts & Sparse Shifted Plateaus (Theorem 6.1):** Exact zero-float Young seminormal representations over $\mathbb{Q}$ certify exact integer jumps $\mathrm{QMC}_3 - \mathrm{QMC}_2 \in \{1,2\}$ on $C_5, C_6, S_{3,3}, K_3 \square K_2$, the cubic root $\rho_*$ of $2x^3-19x^2+56x-50$ for $\mathrm{QMC}_4(S_{3,3})$, and an exact shifted plateau $\mathrm{QMC}_4(C_6) = \mathrm{QMC}_3(C_6) = \frac{7+\sqrt{13}}{2}$.

## Verification

### Layer 1: Standalone Lean 4.36.0 (Zero Mathlib, Zero `sorry`, `-DwarningAsError=true`)
```bash
lean -DwarningAsError=true -o lean/SchurWeylQmc.olean lean/SchurWeylQmc.lean
LEAN_PATH=lean lean -DwarningAsError=true lean/AuditAxioms.lean
```
Audits **22 theorems** (21 universal infinite-family proofs, including the complete all-$(a,b)$ qutrit upper bound `qmc3_complete_bipartite_upper_bound_all_ab` and the two-parameter $d=5$ horizontal-merging law `d5_horizontal_merge_general` / `d5_tail_dichotomy`) using core Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

### Layer 2: AST-Audited Zero-Float Python / SymPy Suite
```bash
pytest -v
python scripts/verify_schur_weyl_qmc.py
```
Runs 6/6 tests with an AST zero-float self-audit (`ZERO_FLOAT_AST_CLEAN`), exact rational Young seminormal matrices for $S_4, S_5, S_6$, and exact Littlewood–Richardson skew-tableau exhaustion.

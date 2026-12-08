# Tuza's Conjecture for $K_4$-Free Graphs with $\mathrm{mad}(G) < 67/7$ via Matching-Subtracted Star Reducibility

Companion formalization, verification certificates, and manuscript for:

> **Lluís Eriksson**, *Tuza's Conjecture for $K_4$-Free Graphs with Maximum Average Degree Below $67/7$ via Matching-Subtracted Star Reducibility* (December 2026).

## Main Results
1. **Matching-Subtracted Star Reducibility & Strict Hall Expansion (`Basic.lean`, `StarExpansionCap.lean`):** Every link $H_v = G[N(v)]$ in an edge-minimal counterexample satisfies $|N_{H_v}(I)| > |I|$ for every nonempty independent set $I$.
2. **Minimum Degree $\delta \ge 9$, $8$-Degeneracy, and Treewidth $\le 8$ (`LinkCertsD7.lean`, `LinkCertsD8a/b.lean`):** Every triangle-free link on $d \le 8$ vertices with $\delta \ge 1$ is star-reducible (also proved completely computer-free in Section 3 of `paper/paper.pdf`).
3. **Exact Classification at $d = 9$ and Sharpness (`verify_zero_float.py` C05–C06, `LinkCertsD9*.lean`):** Out of all $170$ non-isomorphic triangle-free strict-Hall links on $9$ vertices, $166$ are star-reducible and **exactly four** survive: $\mathcal{B}_9 = \{B_9, B_9 - e, B_9 - 2K_2, B_9 - P_3\}$ where $B_9 = C_5[1,2,2,2,2]$. At $d=10$, the Petersen graph is also non-star-reducible.
4. **Two-Vertex $9$-$9$ Reducibility & Isolation of $V_9$ (`tuza_k4free_witnesses.json`, C07):** Across all $132$ automorphism orbits ($4{,}106$ labeled configurations) of adjacent $9$-$9$ pairs from $\mathcal{B}_9$, $131$ orbits ($4{,}090$ labeled configurations) admit a rim-covered two-vertex reduction; the unique survivor $B_9 \bowtie B_9$ glues two copies of $B_9$ along their unique singleton parts via a twisted bijection, forcing $\Delta(G[V_9]) \le 1$.
5. **Star-Expansion Neighbor Cap & Discharging to $67/7$ (`StarExpansionCap.lean`, C08):** Every vertex $u$ of degree $d \ge 10$ satisfies $|N(u)\cap V_9| \le \lfloor 3(d-1)/4 \rfloor$, and discharging with $\theta = 1/14$ yields $\tau(G) \le 2\nu(G)$ for every $K_4$-free graph with $\mathrm{mad}(G) < 67/7 \approx 9.5714$.

## Reproduction
- **Lean 4.36.0 (Init-only, `-DwarningAsError=true`, 0 `sorry`, 0 `native_decide`):**
  ```bash
  cd lean && lake build && lake env lean TuzaK4Free/AuditAxioms.lean
  ```
- **Independent AST-audited zero-float Python verifier (pure stdlib, certificates `C01`–`C09`):**
  ```bash
  python3 verify_zero_float.py verification tuza_k4free_witnesses.json
  ```
- **Adversarial test suite (`37/37` passing):**
  ```bash
  pytest -v test_tuza_k4free.py
  ```

# A seventy-three hundredths domination bound for Cartesian products of graphs

[![Lean 4 + nanoda_bin](https://img.shields.io/badge/Lean%204.35.0-4%2F4%20Kernels%20%2B%20nanoda__bin-brightgreen)](lean/audit_reports/nanoda_report.txt)

**Peiwei Wu** ([0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)) and **Qian Peng** ([0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485))

Qian Peng is the corresponding author ([qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)).

**Preprint 3.2.0** · 2026-12-16 · [Version DOI (`10.5281/zenodo.25285945`)](https://doi.org/10.5281/zenodo.25285945) · [Concept DOI (`10.5281/zenodo.25072915`)](https://doi.org/10.5281/zenodo.25072915)

## Theorem 1.1

Let $\gamma(G)$ denote the domination number of a graph $G$. For all finite nonempty simple undirected graphs $G$ and $H$,

$$
\gamma(G \square H) > \frac{73}{100}\,\gamma(G)\gamma(H).
$$

Equivalently,

$$
\gamma(G \square H) \ge \left\lfloor\frac{73\,\gamma(G)\gamma(H)}{100}\right\rfloor+1.
$$

The bound applies to disconnected graphs and graphs with isolated vertices. If either factor is empty, the product domination number and the unrounded right-hand side are both zero. Vizing's conjecture asks for the lower bound $\gamma(G)\gamma(H)$.

## Proof

1. **Two covering costs.** For a target $U$ in a factor $F$, let $\gamma_F(U)$ be the least number of centers anywhere in $F$ covering $U$. Maximize $3\gamma_F(U)-|U|$ over targets, first on its own and then after subtracting a weight on the entire closed neighborhood $N_F[U]$. Dividing these maxima by $\gamma(F)$ gives the two costs $D_F$ and $J_F$, respectively.
2. **Absence and cancellation.** When a part of the rows misses a column, every column in its closed neighborhood is absent from that part's projection. Counting these absences and replacing several covering centers at once gives an upper bound on a row score. Using common weight caps in both orders of the factors lets the two score comparisons cancel the weighted terms, even when their totals differ.
3. **Matching and sampling.** Remove triples covered by one center. The Tutte–Berge formula then reduces the covering cost to contributions from components with disjoint neighborhoods. Sampling isolated vertices and edge endpoints within each component, then adjoining unreached rows, gives the lower bound on the same score.
4. **Exact certificate.** A subdivision into 983 boxes covers all possible pairs $(D_G/2,D_H/2)$ with $D_G\ge D_H$. One box uses an elementary bound, 196 use one direction and 786 use both. The 1,768 directional checks cover 42,528 polygons, with 173,648 vertex occurrences and one additional edge midpoint. Exact quadratic inequalities on edges, interpolation across vertical slices and monotonicity on the unbounded tails extend the calculation to every admissible load.

Sections 2–8 prove the theorem. Section 9 shows that this sufficient local test cannot certify a coefficient in $[11/15,3/4]$. The certificate and obstruction do not determine the optimal coefficient of this sufficient test. The obstruction gives no counterexample to a stronger graph bound. Section 10 contains separate structural diagnostics and finite consistency checks.

## Repository contents

| File | Contents |
| --- | --- |
| [vizing_domination_above_seven_tenths.pdf](vizing_domination_above_seven_tenths.pdf) | Compiled preprint |
| [vizing_domination_above_seven_tenths.tex](vizing_domination_above_seven_tenths.tex) | Complete LaTeX manuscript |
| [verify_vizing_73_100.py](verify_vizing_73_100.py) | Standalone exact-rational verifier with the embedded certificate, graph checks and negative controls |
| [lean/](lean/) | End-to-end Lean 4 formalization (`Vizing73`, 53 files, 12,766 lines) and quadruple-kernel audit reports (`leanchecker`, `leanchecker-paranoid`, `nanoda_bin`) |
| [verification.txt](verification.txt) | Archived verifier output |
| [CITATION.cff](CITATION.cff) | Citation metadata |
| [.zenodo.json](.zenodo.json) | Zenodo metadata |
| [LICENSE](LICENSE) | License terms for the manuscript and software |
| [README.md](README.md) | Theorem, proof outline and reproduction instructions |

## Reproducing the calculation

Run each command from the repository root with Python 3.9 or later. The verifier uses only `json`, `hashlib`, `itertools.combinations` and `fractions.Fraction` from the standard library. It uses integers and exact rationals throughout, with no floating-point arithmetic, external data files, external solvers or `assert` statements.

```sh
PYTHONHASHSEED=0 python3 -W error -I -B verify_vizing_73_100.py
PYTHONHASHSEED=0 python3 -O -W error -I -B verify_vizing_73_100.py
PYTHONHASHSEED=0 python3 -OO -W error -I -B verify_vizing_73_100.py
PYTHONHASHSEED=42 python3 -W error -s -B verify_vizing_73_100.py
```

Each command exits with status zero and writes the same 511-byte JSON line containing `"status":"PASS"`. The first three runs use isolated mode (`-I`), which ignores `PYTHONHASHSEED`. The fourth uses `-s` and honors seed 42. The checks remain active under `-O` and `-OO`.

| SHA-256 input | Digest |
| --- | --- |
| `verify_vizing_73_100.py` | `1c1c5ee0720c0e7544c9a58cd1f96ee7fceaa6371cbedfe4c79aa08c5ef91bf7` |
| ASCII `CERTIFICATE` without a terminal newline | `c3687dda43fb80eea90a76eb0aa8ca5b4fc467f248cd31a29a91e4762f87abed` |
| Standard output of each run, including the final newline | `b67739b3d6e9bb901df9032a32bbf8781c8353695f9efc40c675a464f6c43e6d` |
| 64 ordered negative-control name and message pairs | `9809e87ef9bd3612782da2551ee06ac0348479bff6ddc46b554c4d90b667aa37` |

The finite certificate is part of the proof. The manuscript establishes the graph reductions and explains why the rational checks cover the full continuous domain. For each of the two outside profiles, the verifier checks the positive slacks in the separate bounds and the violation of the joint bound. It also checks numerical constants in the obstruction, 632 minimum placements on 66 small factor pairs and seven additional specified dominating placements. The seven additional placements carry no minimality claim. These diagnostics and the 64 negative controls are independent of the universal implication.

## Lean 4 formalization

The directory [`lean/`](lean/) contains the complete Lean 4 (`v4.35.0` + `Mathlib`) formalization `Vizing73` (53 files, 12,766 lines, 46 audited targets including `Vizing73.vizing_domination_above_73_100`, `Vizing73.vizing_domination_floor_succ`, five native Mathlib `rfl` specification gates, and `Vizing73.Audit.verified_bundle`), with zero `sorry`, zero custom axioms, zero `native_decide`, and zero compiler warnings (standard axioms `propext`, `Classical.choice`, `Quot.sound` only). The full export (22,125 declarations; raw NDJSON SHA-256 `a519c64739fc579599b4f27e9a5866f54dfeeb7a94e3ddec4a3e0a08fea0a490`) passed `lake --wfail build Vizing73`, `leanchecker --from-export`, `leanchecker-paranoid --from-export`, and the independent Rust kernel `nanoda_bin` with zero errors. The compressed export archive `vizing73_export.ndjson.gz` is attached to the GitHub `v3.2.0` release.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## License

The manuscript and its LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification software and embedded certificate are covered by the [MIT License](LICENSE).

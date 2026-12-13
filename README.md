# A five-sevenths domination bound for Cartesian products of graphs

**Peiwei Wu** ([0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)) and **Qian Peng** ([0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485))

Qian Peng is the corresponding author ([qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)).

**Preprint 2.0.0** · 2026-12-13 · [Version DOI (`10.5281/zenodo.25139427`)](https://doi.org/10.5281/zenodo.25139427) · [Concept DOI (`10.5281/zenodo.25072915`)](https://doi.org/10.5281/zenodo.25072915)

## Theorem 1.1

Let $\gamma(G)$ denote the domination number of a graph $G$. For every pair of finite nonempty simple undirected graphs $G,H$ we prove

$$
\gamma(G \square H) > \frac{5}{7}\,\gamma(G)\gamma(H).
$$

Equivalently, the integer lower bound is

$$
\gamma(G \square H) \ge \left\lfloor\frac{5\,\gamma(G)\gamma(H)}{7}\right\rfloor+1.
$$

The bound requires no connectivity, degree, packing or fractional domination hypothesis. If either factor is empty, the product domination number and the unrounded right-hand side are both zero. The theorem gives a partial bound toward the coefficient one in Vizing's conjecture.

## Proof

1. Seven disjoint copies of one factor, followed by enlargement of the dominating set, reduce a putative counterexample to density exactly $5/7$.
2. A partition identity counts the cost of overlapping closed neighborhoods for any chosen set of columns. Rows forced to dominate an entire block give a uniform charge, with separate estimates for initial and excess incidences.
3. Removing triples that share a dominator leaves a set meeting each closed neighborhood at most twice. Correlated sampling at $\theta=1/2$ and $41/70$ bounds the charge per vertex. The Tutte–Berge formula converts the remaining cover problem into a count of odd components, with separate bounds for orders one and three.
4. Both projections use the same $3\times3$ array of point counts. Each rectangle of packing ratios gives affine inequalities that any corresponding set of 40 graph coordinates must satisfy. An exact rational Farkas certificate covers the square with 382 leaves. Elementary bounds exclude 67 leaves, and 7,711 positive integer multipliers certify all 315 remaining leaves.

Sections 2–10 give the proof, including the ordered inequalities and the arithmetic replay. Section 11 describes the limits of simpler projection counts and the separate graph tests.

## Repository contents

| File | Contents |
| --- | --- |
| [vizing_domination_above_seven_tenths.pdf](vizing_domination_above_seven_tenths.pdf) | Compiled preprint |
| [vizing_domination_above_seven_tenths.tex](vizing_domination_above_seven_tenths.tex) | LaTeX source |
| [verify_vizing_5_7.py](verify_vizing_5_7.py) | Standalone verifier with the complete integer certificate and graph tests |
| [verification.txt](verification.txt) | Archived verification output |
| [CITATION.cff](CITATION.cff) | Citation metadata and preferred preprint citation |
| [.zenodo.json](.zenodo.json) | Zenodo metadata |
| [LICENSE](LICENSE) | License terms for the manuscript and software |
| [README.md](README.md) | Theorem, proof outline and reproduction instructions |

## Reproducing the calculation

Run these commands from the repository root with Python 3. The verifier imports only the standard-library modules `fractions` and `itertools`. It uses exact integers and rational numbers, with no external data files, solver, floating-point arithmetic or `assert` statements.

```sh
PYTHONHASHSEED=0 python3 -W error -I -B verify_vizing_5_7.py
PYTHONHASHSEED=0 python3 -W error -I -B -O verify_vizing_5_7.py
PYTHONHASHSEED=0 python3 -W error -I -B -OO verify_vizing_5_7.py
PYTHONHASHSEED=42 python3 -W error -I -B verify_vizing_5_7.py
```

Each command should print `PASS` and exit with status zero. Isolated mode (`-I`) ignores `PYTHONHASHSEED`, so the first and last commands run with the same isolation settings.

The verifier checks the dyadic cover and the positive lower bound of each retained weighted sum. The least margin occurs at path `0000110000100011` and satisfies $\lfloor 10^6\,\mathrm{margin}\rfloor=145{,}707$. The accompanying negative controls, graph searches and row evaluations are diagnostics. The reduction from arbitrary graph products to the inequalities is proved in the manuscript.

SHA-256 of `verify_vizing_5_7.py`

```text
30c0e5705f1d975fc08fb90a75f0c723edf1c64440d2f03a46d35bea4b041db1
```

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.

## License

The manuscript and its LaTeX source are licensed under CC BY 4.0. The verification software and the embedded certificate are covered by the MIT License.

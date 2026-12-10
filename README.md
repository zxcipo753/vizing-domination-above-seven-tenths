# A domination bound above 7/10 for Cartesian products of graphs

**Authors:** Peiwei Wu (ORCID: `0009-0008-3096-1669`) and Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`, ORCID: `0009-0009-2486-2485`)

**Preprint (Zenodo):** [10.5281/zenodo.25073823](https://doi.org/10.5281/zenodo.25073823) (concept DOI: [10.5281/zenodo.25072915](https://doi.org/10.5281/zenodo.25072915))

## Main results

For all finite nonempty simple graphs $G$ and $H$, letting $\gamma(G)$ denote the domination number and $\rho(G)$ the $2$-packing number:

1. **Universal bound strictly above $7/10$ (Theorem 1.1):**
   $$\gamma(G \square H) > \frac{1401}{2000}\,\gamma(G)\gamma(H) = 0.7005\,\gamma(G)\gamma(H) > \frac{7}{10}\,\gamma(G)\gamma(H).$$
2. **Solver-free elementary companion bounds (Theorem 1.2):**
   $$\gamma(G \square H) \ge \frac{2}{3}\,\gamma(G)\gamma(H) + \frac{29}{200}\,\rho(G)\rho(H), \qquad \gamma(G \square H) > \frac{137}{200}\,\gamma(G)\gamma(H).$$

The proof avoids histogram binning and multi-layer decompositions altogether, combining:
- a negatively correlated $\theta$-random subset lemma on $2$-limited sets ($\theta = 1/2$ and $\theta = 7/12$),
- two-sided center-cross surplus and $2 \times 2$ triple-deletion caps on maximum packing blocks,
- a clean-row excess split with a $\Delta$-free row-weight bound,
- leftover–leftover covering inequalities on $W_G \times W_H$, and
- an exact rational McCormick envelope relaxation closed by a $97$-leaf ($45{,}496$-byte) exact rational binary-tree Farkas certificate (`cert_vizing_1401_2000.json`), together with a $46$-leaf ($20{,}431$-byte) benchmark certificate directly at $7/10$ (`cert_vizing_7_10.json`).

## Repository contents

- `vizing_domination_above_seven_tenths.pdf` — compiled preprint (21 pages).
- `vizing_domination_above_seven_tenths.tex` — LaTeX source (builds cleanly with `tectonic`).
- `verify_vizing_1401_2000.py` — standalone, zero-dependency Python standard-library verifier (`fractions.Fraction` only; zero floating-point arithmetic, zero LP solvers, zero `assert` statements).
- `cert_vizing_1401_2000.json` — $97$-leaf exact rational binary-tree Farkas certificate for $d = 1401/2000$ ($45{,}496$ bytes).
- `cert_vizing_7_10.json` — $46$-leaf exact rational binary-tree Farkas certificate for $d = 7/10$ ($20{,}431$ bytes).
- `generate_cert_vizing.py` — optional generator script reproducing both JSON certificates (requires NumPy/SciPy HiGHS only at generation time; not needed for verification).
- `verification.txt` — captured output of `verify_vizing_1401_2000.py`.

## Reproducing the verification

Using only the Python 3 standard library (no third-party packages required):

```bash
python3 -W error -I -B verify_vizing_1401_2000.py
python3 -W error -O verify_vizing_1401_2000.py
```

Both invocations produce byte-identical output and exit with code `0`, independently replaying:
- all exact rational preliminaries, box-versus-point row-identity parity, and Theorem 1.2 bounds (`29/200` and `137/200`),
- exact binary-tree structural induction and `Fraction` Farkas verification for every leaf of `cert_vizing_1401_2000.json` and `cert_vizing_7_10.json`,
- adversarial finite-graph checks across 631 Cartesian product instances (57,144 exact constraint checks, 1,262 exact $2$-limited checks, 60/60 variables exercised strictly positive, including the tight $C_4 \square C_4$ witness $D = \{(0,0),(0,2),(2,1),(2,3)\}$, zero violations), and
- an AST audit confirming zero `assert` statements across both Python scripts.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, posed the problem, directed the proof strategy, and take responsibility for the content of the paper. AI assistants (Codex and Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.

## License

- Manuscript (`vizing_domination_above_seven_tenths.tex`, `vizing_domination_above_seven_tenths.pdf`): CC BY 4.0.
- Verification software and certificates: MIT License.

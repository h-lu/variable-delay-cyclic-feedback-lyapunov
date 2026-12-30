# Discrete Lyapunov functionals for cyclic feedback with several variable delays

**Haibo Lu · Shanghai Institute of Technology**

[Read the preprint (74 pages)](Delay.pdf) · [LaTeX source](paper/main.tex) · [Reproduction instructions](checks/README.md) · [License](LICENSE.md)

[Zenodo (DOI 10.5281/zenodo.25779453)](https://doi.org/10.5281/zenodo.25779453) · [Hexagon preprint](https://hexagonmath.org/2612.12054v1)

## Problem and results

For delayed cyclic feedback systems, a discrete Lyapunov functional counts sign changes in cyclic histories and constrains long-run dynamics. The paper addresses the extension proposed by Balázs and Garab to networks with several variable delays and instantaneous reverse links, building on the discrete Lyapunov theory of Mallet-Paret and Sell.

- The paper constructs linear counterexamples with one instantaneous reverse link, for either feedback sign and prescribed continuous strictly increasing delayed times with bounded, uniformly positive lags. These obstruct the requested strict decrease property.
- It proves recovery of a common functional for nonnegative reverse gains dominated by sufficiently small memory-interval integral envelopes, under the uniform coefficient, delayed-time and circuit-delay hypotheses in the manuscript.
- Under additional two-solution comparison bounds it obtains a Poincaré–Bendixson alternative for bounded autonomous trajectories.

The results concern the precise functionals and hypotheses in the paper, not a complete classification for arbitrary couplings. The proof treats obstructions and recovery separately; the supplied interval arithmetic and exact finite calculations support explicit examples. The paper is a research preprint, not external journal peer review or Lean certification.

## Reproduction

```sh
sha256sum -c SHA256SUMS
(cd paper && sh build-paper.sh)
cmp paper/build/main.pdf Delay.pdf
python3 -m pip install -r requirements.txt
(cd checks && python3 -B run_checks.py)
```

The article and checks are self-contained. See the scientific checks guide for the distinction between candidate generation and interval verification.

# Discrete Lyapunov functionals for cyclic feedback with several variable delays

[![Lean official mechanical verification](https://github.com/h-lu/variable-delay-cyclic-feedback-lyapunov/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/variable-delay-cyclic-feedback-lyapunov/actions/runs/52862024675)

**Formalization scope:** Theorems A–E: 5/5 exact reviewed targets passed official verification. [official run](https://github.com/h-lu/variable-delay-cyclic-feedback-lyapunov/actions/runs/52862024675).

**Haibo Lu · Shanghai Institute of Technology**



[Read the preprint (74 pages)](Delay.pdf) · [LaTeX source](paper/main.tex) · [Reproduction instructions](checks/README.md) · [License](PAPER-LICENSE.md)

[Zenodo (DOI 10.5281/zenodo.25779453)](https://doi.org/10.5281/zenodo.25779453) · [Hexagon preprint](https://hexagonmath.org/2612.12054v1)

## Problem and results

For delayed cyclic feedback systems, a discrete Lyapunov functional counts sign changes in cyclic histories and constrains long-run dynamics. The paper addresses the extension proposed by Balázs and Garab to networks with several variable delays and instantaneous reverse links, building on the discrete Lyapunov theory of Mallet-Paret and Sell.

- The paper constructs linear counterexamples with one instantaneous reverse link, for either feedback sign and prescribed continuous strictly increasing delayed times with bounded, uniformly positive lags. These obstruct the requested strict decrease property.
- It proves recovery of a common functional for nonnegative reverse gains dominated by sufficiently small memory-interval integral envelopes, under the uniform coefficient, delayed-time and circuit-delay hypotheses in the manuscript.
- Under additional two-solution comparison bounds it obtains a Poincaré–Bendixson alternative for bounded autonomous trajectories.

The results concern the precise functionals and hypotheses in the paper, not a complete classification for arbitrary couplings. The proof treats obstructions and recovery separately; the supplied interval arithmetic and exact finite calculations support explicit examples. The paper is a research preprint. Official mechanical verification is tracked separately.

## Five principal theorems

**A (graph condition).** For prescribed clocks and reverse-link set $J$, the universal monotonicity and strict-drop assertion holds under $d_j\equiv0$ for all $j\in J$ when $m\ge3$ or feedback sign $\delta=-1$. For the positive two-component case it instead requires $d_1d_2\equiv0$ if $1\in J$. Necessity holds for zero-or-uniformly-positive prescribed delays or recurrent delay vectors; failure yields bounded entire counterexamples.

**B (common functional).** At fixed admissible coefficient bounds, uniform clock hypotheses and sufficiently small $\nu$, the relevant envelope conditions are

$$
\sup_t\int_{\eta_j(t)}^t C_j(s)\,ds\le\nu,\qquad
\sup_t\int_{t-r}^t E(s)\,ds\le\nu.
$$

One common homogeneous closed-sublevel index works for all admissible perturbations of those fixed data, has bounded finite values, is finite along the specified entire solutions, controls forward norm loss and gives uniform separation at finite nonzero plateaux for both actual and nominal observations.

**C (rank and exponential separation).** Under the rank choices in the paper, invariant splittings $X=\mathcal E_p(s)\oplus\mathcal F_p(s)$ have $\dim\mathcal E_p(s)=k_p$, uniformly bounded projections and exponential separation. The nested blocks $\mathcal B_p=\mathcal E_p\cap\mathcal F_{p-2}$ have dimension $k_p-k_{p-2}\le2$, constant index and the separation property.

**D (individual periodic equation).** For the real spans $D_j(s)$ of ordinary or generalized multiplier eigenvectors of one modulus at least one, the exact periodic spectral test is

$$
D_j(s)\cap\ker\pi_i^\eta(s)=\{0\}.
$$

Ordinary eigenspaces characterize index existence; generalized spaces characterize the stronger plateau property and robustness to small perturbations.

**E (sharp mean threshold).** For constant delays, let $D_0=\sum_j d_j>0$. The criterion for the uniform small-reverse-coupling guarantee of all spectral gaps and the finite-on-all-histories index is

$$
\frac{d_j}{D_0}\in[0,1/m]\cup S_{m,\delta}\quad(j\in J).
$$

The exceptional set is $\{1\}$ for $m=2$ or $(m,\delta)=(3,-1)$, is $\{1/2\}$ for $(4,-1)$, and empty otherwise. Failure yields a sequence with reverse gains tending to zero and both conclusions failing. The argument combines sign-change counts with a compact-power spectral splitting and a characteristic-root obstruction.

## Lean formalization

All five frozen theorem types matched exactly. 332 modules compiled, 87 positive controls passed, 87 mutations rejected, and 27 evidence files reproduced locally. The subsequent official protected verification accepted all five exact theorem targets. All target proofs use only the three standard axioms. See [formalization guide](formalization/README.md), [complete target configuration](formalization/comparator.json), [official CI](https://github.com/h-lu/variable-delay-cyclic-feedback-lyapunov/actions/workflows/lean.yml) and [licence scope](LICENSE-SCOPE.md). The official mechanical pass is not Palomar registry registration.

## Reproduction

```sh
sha256sum -c SHA256SUMS
(cd paper && sh build-paper.sh)
cmp paper/build/main.pdf Delay.pdf
python3 -m pip install -r requirements.txt
(cd checks && python3 -B run_checks.py)
```

The article and checks are self-contained. See the scientific checks guide for the distinction between candidate generation and interval verification.

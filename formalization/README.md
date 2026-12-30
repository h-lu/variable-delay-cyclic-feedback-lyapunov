# Principal theorem formalization

Paper: [Discrete Lyapunov functionals for cyclic feedback with several variable delays](../Delay.pdf), Haibo Lu, Shanghai Institute of Technology. Frozen [commit](https://github.com/h-lu/variable-delay-cyclic-feedback-lyapunov/tree/5f468b499051610e23cf1fc9b404867d8183c9c1) and [DOI](https://doi.org/10.5281/zenodo.25779453).

All five frozen theorem types matched exactly. 332 modules compiled, 87 positive controls passed, 87 mutations rejected, and 27 evidence files reproduced locally. Extra independent kernel replay and protected Comparator have not yet run. All target proofs use only propext, Classical.choice and Quot.sound.

| Paper result | Declaration | Proof module |
| --- | --- | --- |
| Theorem A, p. 2 | `CyclicDelay.graph` | [Delay.Graph](Delay/Graph.lean) |
| Theorem B, p. 3 | `CyclicDelay.robust` | [Delay.Robust](Delay/Robust.lean) |
| Theorem C, pp. 37–38 | `CyclicDelay.splitting` | [Delay.Splitting](Delay/Splitting.lean) |
| Theorem D, p. 41 | `CyclicDelay.individual` | [Delay.Individual](Delay/Individual.lean) |
| Theorem E, p. 64 | `CyclicDelay.mean` | [Delay.Mean](Delay/Mean.lean) |

[Challenge](Challenge.lean) preserves the exact frozen statements, with intentional proof placeholders separate from the proof-side [Solution](Solution.lean). Original Lean sources are byte-identical to the declared local proofs. The complete target set is in [comparator.json](comparator.json), and the grouped official checks are under comparators/. The [pinned workflow](../.github/workflows/lean.yml) requests full mechanical verification, not registry submission. No local caches or private history are distributed.

## Reproduction

In this directory with Lean 4.36.0 and pinned dependencies:

```sh
sha256sum -c SOURCES.sha256
lake exe cache get
lake build Challenge Solution
```

The Challenge intentionally has theorem placeholders. They are not part of the Solution or its proof dependencies. The official CI tracks independent verification. This is not a passing official result before it occurs.

## Attribution

Original Lean source is Apache-2.0; the original paper retains CC BY 4.0. Lean and Mathlib are pinned upstream packages. Tau Ceti commit [aa3cfad1274c06cff25f2b58848498b3c3f68d0f](https://github.com/TauCetiProject/TauCeti/tree/aa3cfad1274c06cff25f2b58848498b3c3f68d0f) retains its original licence and authorship. See [scope](../LICENSE-SCOPE.md).

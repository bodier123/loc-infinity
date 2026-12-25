# Bell locality at many copies

Can an entangled state stay Bell local under every tensor power? This project tests the dimension-eight Werner state $W=(23I-3F)/1448$, where $F$ swaps the two laboratories. Its swap expectation $-1/181$ proves [entanglement](Merge/State.lean). A Bell strategy must account for every outcome. Each lab can measure all its copies jointly, with finitely many settings and answers.

## Results in this branch

**Bell locality through 1,024 copies.** The [Haar proof](paper/haar.tex) constructs a local hidden state model for arbitrary finite joint POVMs on both sides. Its single-site comparison uses a [replayable integer certificate](checks/haar/verify.py). The analysis is a paper proof. Both meshes give $0.41452 < e_{1024} < 0.41453$, below the required $1/2$. Any Bell violation on identical copies of this state requires at least 1,025 copies.

**Failure of the proposed all-power strategy.** The original finite phase prior already violates the full pooled inequality at 76 copies. For that very measurement a different, positive probability row reproduces the desired behavior at every length. A pooled failure and an actual Bell violation are distinct events.

See the [review guide](REVIEW.md) for the proof dependencies, checks, and remaining questions.

### Lean results for the finite prior

| Statement | Verified range | Lean proof |
| --- | --- | --- |
| Full Bell locality for arbitrary joint POVMs | $1\le n\le15$ | [through_fifteen](Goal.lean) |
| Full pooled inequality | $1\le n\le15$ | [row_fifteen](Merge/RowCharges.lean), [pooled_through_fifteen](Goal.lean) |
| Pairwise sufficient condition | $1\le n\le14$ | [safe_fourteen](Merge/JointCharges.lean), [pooled_through_fourteen](Goal.lean) |
| One pair in the three-outcome test has negative mean | Exactly $n\ge27$ | [probe_iff](Merge/PairBarrier.lean) |
| Every convex third score gives the midpoint mean | All positive lengths | [mean_convex](Merge/ThirdScores.lean) |
| Only the midpoint is nonnegative on every seed at every length | Both endpoints fail pointwise at each length | [uniform_iff](Merge/ThirdInterval.lean) |
| The full sum for the word-pair measurement is negative | Exactly $n\ge76$ | [full_iff](Merge/FullPool.lean), [pooled_failure](Goal.lean) |
| A positive row for that same measurement matches all linear scores | Every length | [below_ceiling and separation](Merge/WheelRow.lean) |

The first failure of the repository's pooled inequality lies between **16 and 76**, inclusive. The upper endpoint is the exact crossing of one strategy. The all-power Bell question is still open. The Haar proof uses a different prior and leaves the lower bound on pooled failure for the finite prior unchanged.

[Goal.lean](Goal.lean) records the implications. The antecedent of the historical theorem `via_pooling` is false. The theorem `from_sixteen_iff` isolates the remaining Bell question for this proof.

## Notes and checks

* [The finite proof](paper/main.tex) includes the measurement, phase calculation, sharp third-score interval and positive replacement.
* [Pooling with correlated hidden states](paper/correlated.tex) proves a general obstruction for arbitrary finite-dimensional entangled states, even with a different distribution at each length.
* [Product measurements](paper/pooling.tex) gives an independent construction using an eight-outcome one-site basis and the exact exponential rate for a fixed repeated measurement with finite support.

The last two notes contain mathematical proofs. The Lean audit covers the results in the table. Exact Python checks use rational arithmetic for the two counterexamples.

```sh
lake exe cache get
make check
make full
# To run only the Haar certificate, including the second mesh
python3 -B checks/haar/verify.py
python3 -B checks/haar/verify.py --audit
make paper
```

Requires Lean 4.20.0 as pinned by the project, Make and Python 3.10+. See [working on a proof](CONTRIBUTING.md) for optional dependencies.

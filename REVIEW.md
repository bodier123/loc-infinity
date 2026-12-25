# Checkpoint for independent review

Base revision [a8e863e](https://github.com/bodier123/loc-infinity/commit/a8e863e9651e3a4d0b1f39a62526702e6a4583b1). The open target is `localPowers candidate`. No new axiom or unproved premise is used to discharge that target.

## The game and the change in strategy

A referee chooses one setting per laboratory. Each laboratory sees its whole setting and returns one outcome without communication. A deterministic player can pick a different outcome for each setting. Shared randomness convexifies these tables. The opponent chooses a linear payoff, and the optimal local score is the maximum over deterministic tables. Matching every payoff is equivalent to membership in the local polytope.

A stronger strategy fixes Bob's response to the Born rule on a shared hidden density matrix. Alice then needs a distribution for each entire POVM. The signed formula gets the joint moments right. It need not itself be a distribution. The pooled test bounds its payoff by summing pairwise score differences. This extra inequality can fail even when Alice still has a valid distribution.

The distinction matters at **76**. The full sum in the original phase model is strictly negative for an explicit POVM and score list. A positive response for the same POVM works simultaneously for every legal score, at every length. The independent Haar argument also covers *every* POVM through **1,024**. The all-power problem and the exact first pooled failure remain open.

## Suggested order for review

1. **Check the obstruction first.** [WordMeasure](Merge/WordMeasure.lean) pairs every word with its bit-flipped mate, taking twelve phases. [WordPhases](Merge/WordPhases.lean) and [FullPool](Merge/FullPool.lean) compute the entire sum, including cross terms. The crossing at 76 is exact for this family. [Damped](Merge/Damped.lean) preserves the required moments while making the relevant two-coordinate compressions positive. [WheelRow](Merge/WheelRow.lean) proves the separation. The original conditional theorem `via_pooling` is retained. [Goal](Goal.lean) disproves its premise.
2. **Check the finite lower bound.** [JointCharges](Merge/JointCharges.lean) charges both changes at a site together. [TwelvePool](Merge/TwelvePool.lean) interleaves two equally distributed hexagons using a quarter turn. [TwelveForms](Merge/TwelveForms.lean) checks the quadratic forms behind the constant 23. The count gives $322N_-\le23nP$, sufficient through 14. At 15, [RowWave](Merge/RowWave.lean) uses the normalization of the whole POVM to show that a signed correction is nonnegative across every cut. [RowCharges](Merge/RowCharges.lean) uses this on equal masks and half charges on unequal masks. This answers the earlier six-copy test and bounds the first pooled failure to 16–76 inclusive. The proof includes the simpler 11-copy intermediate estimate.
3. **Distinguish two third-score questions.** In the fixed probe, [ThirdScores](Merge/ThirdScores.lean) proves all constant convex combinations give the same mean. [ThirdInterval](Merge/ThirdInterval.lean) gives the exact interval for nonnegativity on each seed. Only the midpoint works on every seed uniformly in length.
4. **Review the Haar proof separately.** [The note](paper/haar.tex) gives a self-contained argument using the perpendicular comparison from the earlier repair calculation. Sections 1–2 reduce full joint measurements to a single-site inequality. Sections 3–11 derive moment and negative-tail bounds. Sections 12–14 reduce a spectral optimization to triangle integrals. Sections 15–19 derive the branch tests, their finite verification, and the resulting positive row. The numerical conclusion depends on those analytic reductions. Replaying both partitions tests the finite bounds, and uses the same formulas in both runs. This part is outside the Lean kernel.
5. **Evaluate the general limitations.** [The product note](paper/pooling.tex) verifies an alternative one-site construction at 28,000 and gives a variational exponential rate for a repeated POVM with finite support. [The correlated note](paper/correlated.tex) proves a general obstruction to pooling for entangled states, including changing correlated representations. These two notes are mathematical proofs. In particular, the correlated result concerns a signed *linear* representation of all Alice measurements. Bell strategies may depend on the whole local setting.

## Reproduce

Use Lean 4.20.0 and the pinned mathlib revision. The two counterexample checks and both Haar runs require only Python 3.10+ with assertions enabled.

```sh
lake exe cache get
make check
python3 -B checks/haar/verify.py
python3 -B checks/haar/verify.py --audit
make full
make paper
```

* `make check` audits Lean declarations and references in [the formal proof guide](paper/main.tex), pins the new theorem types in [Audit.lean](Audit.lean) and runs quick arithmetic tests, including [the phase sum](scripts/check_wheel.py) and [one-site enumeration](scripts/check_pooling.py).
* The two Haar runs must end with length 1,024 and $0.41452 < e_{1024} < 0.41453$. Review the interval directions and the analytic estimates together. In particular the same multiplier must apply to every frozen slice of each stage. The integer calculations are in [verify](checks/haar/verify.py), [bounds](checks/haar/bounds.py), [scalar](checks/haar/scalar.py), [triangle](checks/haar/triangle.py) and [moments](checks/haar/moments.py).
* `make full` includes the checks above, the original controls and interval calculations. The original controls also require NumPy and SciPy. `make paper` builds all four notes with pdfLaTeX or Tectonic.

## What would change the conclusion

A smaller full pooled counterexample would tighten 16–76. Extending the finite Bell result requires a further positive response or another locality argument. Refuting all-power locality for this state requires a Bell witness at a greater length. A failed sufficient inequality on a signed representation alone cannot supply that witness.

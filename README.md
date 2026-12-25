# Can an entangled state stay Bell local forever?

This is a Lean 4 attempt to disprove $\mathrm{Loc}_\infty = \mathrm{Sep}$. One example would do it.

We're testing the eight-dimensional Werner state $W = (23I - 3F)/1448$, where $F$ swaps the two systems. Lean proves that $W$ is [entangled](Merge/State.lean) and [Bell local through five copies](Merge/Lending.lean), even when each lab measures all its copies together.

**The first gap in Lean is six copies.** At 27 copies, [one pair of outcomes has a negative contribution](Merge/PairBarrier.lean). For that same test, [the third outcome covers the loss](Merge/ThirdOutcome.lean) at every copy count. Does the sum stay nonnegative for arbitrary measurements and scores?

[Goal.lean](Goal.lean) states the inequality and proves what would follow. [The notes](paper/main.tex) give the argument.

```sh
lake exe cache get
make check
```

Requires [elan](https://lean-lang.org/install/), Make and Python 3.10+. [Working on a proof](CONTRIBUTING.md)

# Can an entangled state stay Bell local forever?

[Goal.lean](Goal.lean) studies the eight-dimensional Werner state
$W=(23I-3F)/1448$, where $F$ swaps the two systems. It is
[entangled](Merge/State.lean) and **Bell local through 29 copies**.
Each laboratory may perform any joint POVM on its copies. The question
of locality at **every** tensor power remains open.

The proposed sufficient condition `Pooled` fails. The
[binary counterexample](Merge/Angular.lean) sums **all** ordered
outcome pairs under the original finite law. It also works with
[a binary measurement on Bob's side](Merge/Angular/Physical.lean).
[An explicit positive response](Merge/Angular/Positive.lean)
reproduces the same Alice measurement against every Bob test.

| Statement | Proven range | Where to look |
| --- | --- | --- |
| Original prior, `PairSafe n` | True through 14, false from 27 | [Twelve phases](Merge/JointFlip.lean), [two-word probe](Merge/PairBarrier.lean) |
| Original prior, `Pooled n` | True through 14, false from 4,911,135 | [Bounds and permanence](Goal.lean), [seven signed weights](Merge/Angular/Bins.lean) |
| State, `AllMeasurementsLocal n` | True through 29 | [Independent representation](Merge/Sphere.lean), [padding](Merge/Padding.lean) |

The bounds leave the first failure of each signed criterion undetermined.
The proof for 29 uses a different hidden distribution. It establishes
locality even at 27–29, where the old pair test fails. A Bell violation
would need a separate witness.

Read [the audit](AUDIT.md) for the connection to `sparse/ANGULAR.md`,
the hypotheses behind 231 and 725, and reproducible checks.
The [mathematical note](paper/main.tex) explains both constructions.

```sh
lake exe cache get
make check
```

Requires [elan](https://lean-lang.org/install/), Make and Python 3.10+.
The mathlib cache is optional. [Working on a proof](CONTRIBUTING.md)

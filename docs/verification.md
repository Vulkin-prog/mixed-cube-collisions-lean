# Checking the proofs

Use Lean 4.37.1 with the committed [manifest](../lake-manifest.json). From the repository root run

```sh
lake exe cache get
bash scripts/check.sh
```

The cache command fetches Mathlib objects. The proof library and its dependencies can take considerable time and disk space to build. The scripts use Bash, Python 3.9 or later and the Lean toolchain. The check has four parts.

1. [Source checks](../scripts/check_surface.py) compare the 36 theorem headers in order. The statement file imports only Mathlib modules. The solution and its 1,003 local library modules are disjoint from that file. The statement file has 36 deliberate proof holes, exactly one per target. None occur in the solution or proof library. [Independent finite examples](../scripts/check_examples.py) test the label counts, unit lifts, real endpoints, gcd classes, induced characters of conductor 3, variable product intervals and divisor shifts.
2. [The main audit](../scripts/Audit.lean) asks Lean for the axioms of each theorem. [A second audit](../scripts/Intermediate.lean) does the same for 68 library declarations, including the 18 preliminary checks from the article.
3. [Constants.lean](../scripts/Constants.lean) reads the statement objects independently and compares them with the environment of the solution. It checks the elaborated types and universe parameters, and the supporting definitions, inductive declarations, constructors and recursors. Only the target proofs may differ. The public and full comparisons each check 671 constants, including the 36 statements.
4. [DependencyAudit.lean](../scripts/DependencyAudit.lean) traverses the actual declaration dependencies from those 36 proved theorems. It checks the axioms, rejects unsafe declarations and prints the dependency counts and the targets using selected intermediate results. On systems with a low limit on memory mappings, [the driver](../scripts/inspect_objects.py) uses a temporary search path with links to the same Mathlib object files for inspection.

The inspection reaches **254,647 declarations in 7,222 modules**, including 1,001 modules under `MixedCube`. It finds only `propext`, `Classical.choice` and `Quot.sound`. For comparison, the import graph of the solution has 14,532 modules including the solution file. Importing a theorem does not show that a particular conclusion uses it.

## Which results use Dirichlet nonvanishing?

[TrSignal](../MixedCube/TrSignal.lean) applies [the character estimate in Windows](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean/blob/4efb3b705af54850a096b06076dcd656c5898155/Windows/SharpBridge.lean). That estimate uses the small-conductor theorem in PrimeVariance with [the proof of nonvanishing to the right of one half](https://github.com/Vulkin-prog/prime-variance-lean/blob/ee507c1dca1c2d8ad825ade691d9069d1abea1ce/AffineGRH/New/Reduction/OneSidedBound.lean). There is no nonvanishing premise in the final statements. The additional theorem `New.zeros_on_line` is checked separately. It does not occur in the transitive dependencies of the 36 targets.

Exactly five targets reach `New.grh` in this solution. All five are in the namespace `CollisionRecord.Distribution`.

| Target | Conclusion |
|---|---|
| `theorem_1_3` | Both logarithmic estimates for intervals |
| `primes_power` | A power saving in the normalized estimates |
| `signed_power` | A maximal prefix estimate for a growing signed numerator |
| `fixed_prime` | The fixed-numerator estimate of the abstract |
| `almost_all` | Primes in all allowed classes and all long intervals outside one exceptional set |

The other 31 targets include the full divisor estimate, the estimates for general products with and without the conductor cutoff, and the upper bound on the contribution of higher prime powers. In the version without the cutoff, the Siegel–Walfisz condition on one factor is an explicit hypothesis.

## How the proofs fit together

The central estimates use shared finite inequalities before specialization to the asymptotic statements. In particular, Theorem 6.1 and Proposition 6.2 are each checked separately. Their common determinant estimate is used in the prime and divisor proofs. Those proofs apply the uniform rectangular estimate from §14 with parameters chosen for the whole argument. The statement of Proposition 14.1 uses real side lengths and follows from this same uniform estimate. The alternative logarithmic parametrization `Collisions.Progressions.proposition_14_1` is checked separately.

The dependency audit also distinguishes the 18 initial checks of the paper. Four occur in the proofs of the comparison targets, namely `Collisions.packet_bound`, `Collisions.parseval`, `Collisions.two_axes` and `Collisions.eight`. The remaining fourteen are independently checked in the second audit.

## Kernel comparison

The [configuration](../comparator.json) describes the single comparison. A separate replay, independent of the source and object checks above, can be requested with

```sh
lake comparator --json
```

This step needs a supported sandbox and enough resources for the transitive proof export. The uncompressed solution export on Lean 4.37.1 is about 5.2 GB. All proof obligations are on the solution side. The statement side specifies what to compare. For a human review of the mathematical reading, use the [statement table](statements.md) and [proof changes](changes.md).

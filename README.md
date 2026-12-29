# Equal frequencies in a mixed cube and primes in arithmetic progressions

Lean 4.37.1 formalization of [Brice Pouly’s paper, v1](https://doi.org/10.5281/zenodo.25714375) · [Hexagon](https://hexagonmath.org/2612.10261v1) · [Source archive](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/e9598d3fb625b39c2ea6d4024258ad59bbf65a82/publications/sources/collisions-sources.zip)

**All 21 numbered results have Lean proofs.** The [proof map](docs/proof-map.md) links each result to its declaration. The [change log](docs/changes.md) records proof changes, quantitative bounds and limitations. The repository also contains the 18 preliminary checks accompanying the paper.

[Theorem 1.3](MixedCube/TrPrimes.lean) gives the two interval estimates for ψ and π. Its power-saving version uses the external proof of nonvanishing via Windows and PrimeVariance. [Corollary 1.4](MixedCube/TrDivisors.lean) includes the sum over all gcds and classes, with the interval supremum taken separately for each.

Run from the root with elan installed.

```sh
lake exe cache get
lake build
```

The version of Mathlib is v4.37.1. [The manifest](lake-manifest.json) pins the full dependency graph. This includes the [Complements library](https://github.com/Vulkin-prog/kloosterman-complements-lean/tree/0d63503ee187c4c8755a78a681eec8907645113d) for the recurrence estimates and its dependencies, including the divisor estimates from [Prime Variance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce). Imports are selected module by module.

Brice Pouly · [ORCID 0009-0008-8491-2467](https://orcid.org/0009-0008-8491-2467) · Maintainer. Substantial assistance from OpenAI Codex (GPT-6). New Lean code is licensed under Apache-2.0. The checks adapted from the article retain CC BY 4.0. See [NOTICE](NOTICE).

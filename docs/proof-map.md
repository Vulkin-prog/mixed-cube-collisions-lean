# Proof map

Numbers refer to [version 1](https://doi.org/10.5281/zenodo.25714375). All 21 numbered results have checked proofs. The library uses the namespace `Collisions`.

| Result | Target | Status |
| --- | --- | --- |
| 1.1 | Distinct vertices with equal labels on the right | [Checked](../MixedCube/GridLabels.lean) · `Labels.theorem_1_1` |
| 1.2 | Covering both label sets by short arcs outside an exceptional edge set | [Checked](../MixedCube/Covers.lean) · `Labels.corollary_1_2` |
| 1.3 | Maximal interval estimates for ψ and π, η < 1/19200 | [Checked](../MixedCube/TrPrimes.lean) · `Transfer.theorem_1_3` |
| 1.4 | Divisor functions, sum over divisors and admissible residues | [Checked](../MixedCube/TrDivisors.lean) · `Transfer.corollary_1_4` |
| 2.1 | A reduced approximation to the quadratic coefficient | [Checked](../MixedCube/QuadraticReturn.lean) · `Recurrence.lemma_2_1` |
| 2.2 | Quadratic fibres, an arc and a prescribed value | [Checked](../MixedCube/FibreConclusion.lean) · `Fibre.lemma_2_2` |
| 2.3 | Opening edges and rational approximations | [Checked](../MixedCube/OpeningConclusion.lean) · `Graph.lemma_2_3` |
| 3.1 | Two estimates for the second moment of paths | [Checked](../MixedCube/PairConclusion.lean) · `Pairs.lemma_3_1` |
| 4.1 | Two-sided bound in the U³ norm for both models | [Checked](../MixedCube/ModelLower.lean) · `ModelBound.theorem_4_1` |
| 4.2 | Mixed cube | [Checked](../MixedCube/MixedEstimate.lean) · `Cube.proposition_4_2` |
| 5.1 | Character mass, fourth norm and low frequency integrals | [Checked](../MixedCube/MomentEstimates.lean) · `Mass.lemma_5_1` |
| 5.2 | Additive Fourier and U² errors | [Checked](../MixedCube/AdditiveEstimate.lean) · `Arc.lemma_5_2` |
| 5.3 | Low model, two U³ errors and Fourier mass | [Checked](../MixedCube/ShortBounds.lean) · `Mass.lemma_5_3` |
| 6.1 | Trilinear estimate for a list of representatives | [Checked](../MixedCube/CentralConclusion.lean) · `Projection.theorem_6_1` |
| 6.2 | Bilinear estimate with U³ hypothesis | [Checked](../MixedCube/RawEstimate.lean) · `Bilinear.proposition_6_2` |
| 7.1 | Two congruences on a modular hyperbola | [Checked](../MixedCube/TranslatedHyperbola.lean) · `Bezout.lemma_7_1` |
| 7.2 | Count of admissible parameters | [Checked](../MixedCube/SecondCount.lean) · `Second.lemma_7_2` |
| 8.1 | Multiplicities for two fixed row directions | [Checked](../MixedCube/FixedRows.lean) · `Column.lemma_8_1` |
| 9.1 | Sum of active densities | [Checked](../MixedCube/JointDensity.lean) · `Column.lemma_9_1` |
| 10.1 | Nonzero modes on primitive lattice points | [Checked](../MixedCube/PrimitiveMode.lean) · `Axes.lemma_10_1` |
| 14.1 | Rectangular products and removal of small conductors | [Checked](../MixedCube/TupleTheorem.lean) · `Lengths.natural_lengths` and [exponent form](../MixedCube/RectangleTheorem.lean) · `Progressions.proposition_14_1`, `Progressions.rectangular_uniform` |

Section 11 supplies the two-axis bound in 10.1. The zero mode in Section 12 and the assembly in Section 13 are used in the proof of Proposition 6.2.

## Starting material

[Seed](../MixedCube/Seed.lean) contains the 18 lemmas and theorems from the accompanying Lean file. These include the general finite Fourier inequality and its prime field specialization, the square of a two-edge transform, coordinate identities, exponent arithmetic and parameter choices. These checks are counted separately from the 21 numbered results.

## Quadratic fibres

* [SquareStep](../MixedCube/SquareStep.lean) gives the prime exponents of the modulus in the paper and its universal divisibility property.
* [RootClasses](../MixedCube/RootClasses.lean) counts classes for an arbitrary finite set of integers in a single fibre.
* [QuadraticFibres](../MixedCube/QuadraticFibres.lean) handles unwrapped representatives of a circular arc. [DivisorLoss](../MixedCube/DivisorLoss.lean) supplies the simultaneous subpower bound needed for the conclusion.

## Quadratic recurrence

[LinearTest](../MixedCube/LinearTest.lean) uses the single-level argument of [Complements](https://github.com/Vulkin-prog/kloosterman-complements-lean/blob/0d63503ee187c4c8755a78a681eec8907645113d/KloostermanComplements/LinearReturn.lean). [DifferenceMass](../MixedCube/DifferenceMass.lean) double counts the nonzero differences. [ShortMultiples](../MixedCube/ShortMultiples.lean) converts them to at least $M/T$ distinct hits for a linear phase. The finite theorem is `Recurrence.Test.reduced`. In `Recurrence.lemma_2_1`, η specifies the two input power savings, while ε is any positive output exponent. The convention $M\le X$ holds throughout the paper.

## Opening edges

[RightDensity](../MixedCube/RightDensity.lean) controls every real length at once. [Consecutive](../MixedCube/Consecutive.lean) and [FarNeighbours](../MixedCube/FarNeighbours.lean) supply the third neighbour for a positive proportion of the edges. [OpeningDensity](../MixedCube/OpeningDensity.lean) retains at least $M^2/(2R)$ edges when $R=1/\rho$ and $T$ satisfies [the scale inequalities](../MixedCube/GraphScale.lean). The finite graph may lie in two copies of $[-4M,4M]$.

[RealLift](../MixedCube/RealLift.lean) and [AffineError](../MixedCube/AffineError.lean) select a single affine correction on a triple. [InterceptBound](../MixedCube/InterceptBound.lean) proves the bound for the constant term from two estimates on the oscillation of the quadratic remainder. [CommonLine](../MixedCube/CommonLine.lean) makes the reduced approximation independent of the chosen third neighbour. In [Bundle](../MixedCube/Bundle.lean), [CommonTick](../MixedCube/CommonTick.lean) and [RowSpread](../MixedCube/RowSpread.lean), one row corresponds to one opening pair. Its labels lie close to fractions on the grid with denominator $tQ\le T^6 R^5$.

[NearbyRows](../MixedCube/NearbyRows.lean) selects an integer distance using a continuous window. [ShiftComparison](../MixedCube/ShiftComparison.lean) compares two points and [ShiftBound](../MixedCube/ShiftBound.lean) absorbs the part depending on the displacement. [CommonDen](../MixedCube/CommonDen.lean) controls the common value when $M\le R^9$. [OpeningStatement](../MixedCube/OpeningStatement.lean) exposes the finite conclusion, including the strengthened shift estimates used in Section 3.

## Two-edge counts

* [PositiveBand](../MixedCube/PositiveBand.lean) and [BandSpectrum](../MixedCube/BandSpectrum.lean) give the lower bound on every required arc and the cosine expansion. [PairModes](../MixedCube/PairModes.lean) factors the complete transform.
* [UnitBound](../MixedCube/UnitBound.lean) specializes the formalized general Kloosterman estimate `Conjectures.SieveParity.KloostermanGeneralWeilBound` from the pinned dependency. [CostBounds](../MixedCube/CostBounds.lean) proves both estimates for the extended sum.

* [SmoothCount](../MixedCube/SmoothCount.lean) and [ReducedProduct](../MixedCube/ReducedProduct.lean) split the denominator. [PairClasses](../MixedCube/PairClasses.lean) recovers the centre modulo the residual denominator. [PairShift](../MixedCube/PairShift.lean) and [PairRootCount](../MixedCube/PairRootCount.lean) give the translate and the original square-root bound, including the case of modulus one.

* [AngleRanges](../MixedCube/AngleRanges.lean) and [AngleCount](../MixedCube/AngleCount.lean) control the span of a fibre and the number of fractions. [GroupExtension](../MixedCube/GroupExtension.lean) injects each group into the positive sum. [PairMoment](../MixedCube/PairMoment.lean) gives an explicit $T^{13}$ loss for each fixed product fraction. [PairConclusion](../MixedCube/PairConclusion.lean) normalizes both inequalities with any prescribed loss $X^\delta$.

## Equal labels

[DiscardBound](../MixedCube/DiscardBound.lean) bounds the sum of reciprocal denominators. [SingleProduct](../MixedCube/SingleProduct.lean) keeps at least $M^2/(4R)$ edges. [GridLabels](../MixedCube/GridLabels.lean) gives a finite lower bound of $M^2/(T^{14}R^2)$ for the ordered pairs of distinct right vertices.

[Covers](../MixedCube/Covers.lean) gives the published statement and its strengthened form `Labels.covers`. The bound on exceptional edges is explicit.

## Mixed cube

The conventions for `ft`, `convolution`, `insertAt` and `gowersNorm` are those of the pinned Complements and Sampling libraries. [Interchange](../MixedCube/Interchange.lean) proves the exact second-difference identity. [FourthBudget](../MixedCube/FourthBudget.lean) imposes a fourth-moment condition. [Survivors](../MixedCube/Survivors.lean) bounds the size of every atom of the chosen frequency.

[GraphCharge](../MixedCube/GraphCharge.lean) charges edges to collisions in each graph. [MeetingCost](../MixedCube/MeetingCost.lean) controls their multiplicities. [FiniteCube](../MixedCube/FiniteCube.lean) gives the finite bound with the explicit powers $T^{2052}Y^{16}\le M$, $T^{4116}Y^{80}\le MN$ and $T^{17}Y^{10}\|F\|_{U^2}^4\le1$. The density parameter in the graph argument is $1/(TY^4)$.

## Periodic part of the tail estimate

[ZeroFibres](../MixedCube/ZeroFibres.lean) and [DoubleAnnihilator](../MixedCube/DoubleAnnihilator.lean) control a single fibre and its second moment. [OrientSquare](../MixedCube/OrientSquare.lean) chooses the sign of a step. [RegularFibres](../MixedCube/RegularFibres.lean) uses the Fourier energy of the resulting quadratic test. [CharacterCube](../MixedCube/CharacterCube.lean) proves `Local.primitive_eighth` for all conductors.

[VariableModel](../MixedCube/VariableModel.lean) defines the auxiliary model with $T_k=100B/k$ and identifies the original model when the lengths are constant. [VariableTransform](../MixedCube/VariableTransform.lean) calculates the circle transform. [AuxiliaryFourier](../MixedCube/AuxiliaryFourier.lean) gives an explicit bound with no logarithmic loss.

[RemoteEnergy](../MixedCube/RemoteEnergy.lean) handles the distant terms in the second counting norm. [NearEnergy](../MixedCube/NearEnergy.lean) uses Parseval on product prefixes. [UniformInputs](../MixedCube/UniformInputs.lean) defines the smooth windows and the ranges, including the specialization `aux_range` to the paper's cutoff. [AdditiveEstimate](../MixedCube/AdditiveEstimate.lean) proves both estimates independently of Lemma 5.1.

[Profiles](../MixedCube/Profiles.lean) defines the band using the inverse of the inducing character, so that the character acting on the integer variable is the label. [BandWeight](../MixedCube/BandWeight.lean) identifies the original Fourier coefficient, and [BandMass](../MixedCube/BandMass.lean) proves both conductor bounds for every admissible scale with explicit constants.

[BandExpression](../MixedCube/BandExpression.lean) derives (5.1) from the Ramanujan model, for any Mellin length depending on the exact denominator. [ShortModel](../MixedCube/ShortModel.lean) defines the short model without a free outer cutoff. The two tails are integrals on the corresponding set differences, including when a boundary carries equality.

[LayerFaces](../MixedCube/LayerFaces.lean) and [LayerOrders](../MixedCube/LayerOrders.lean) give the incidence requirements for the complete means. [LayerSum](../MixedCube/LayerSum.lean) proves the resulting sum inequality, with an independent error term. It applies to arbitrary integral Hölder exponents and twice as many positions.

[SmoothPowers](../MixedCube/SmoothPowers.lean) and [SmoothControls](../MixedCube/SmoothControls.lean) supply arbitrary-order bounds on cyclic samples. [SystemMargin](../MixedCube/SystemMargin.lean) proves a finite separation inequality. Its two geometric hypotheses are verified for the diagonal in [Configurations](../MixedCube/Configurations.lean) and the cube in [CornerBridge](../MixedCube/CornerBridge.lean).

[SeparatedFourth](../MixedCube/SeparatedFourth.lean) and [SeparatedCube](../MixedCube/SeparatedCube.lean) give the two finite summation theorems for arbitrary mixtures of admissible samples. [OrientedForm](../MixedCube/OrientedForm.lean) passes from individual samples to the full average by testing one position at a time.

[ProgressionExpansion](../MixedCube/ProgressionExpansion.lean) gives the arithmetic weights in the original model exactly. [RowFourth](../MixedCube/RowFourth.lean) proves the masked fourth moment with its density factor and [AuxiliaryFourth](../MixedCube/AuxiliaryFourth.lean) handles the sum by weighted convexity. The three conclusions of Lemma 5.1 are collected in `Mass.Assertions`.

[SubgroupMoment](../MixedCube/SubgroupMoment.lean) gives the exact density factor for every order of a Gowers moment. [ProfileCube](../MixedCube/ProfileCube.lean) uses it at the primitive conductor, and [TailMember](../MixedCube/TailMember.lean) combines the height and conductor factors in the discarded region.

[LevelFourth](../MixedCube/LevelFourth.lean) pays the fourth root of the quotient in the mass of each slice and sums the fourth powers over exact levels. [TwoTails](../MixedCube/TwoTails.lean) gives the finite bounds separately for each smooth model minus the short one.

[ShiftedCost](../MixedCube/ShiftedCost.lean) uses discrete differentiation after modulation, [LowAtom](../MixedCube/LowAtom.lean) sums the exact periodic coefficients, and [ShortCost](../MixedCube/ShortCost.lean) integrates and sums the resulting square-root bound. [ShortBounds](../MixedCube/ShortBounds.lean) states all three inequalities together.

[ModelUpper](../MixedCube/ModelUpper.lean) proves both upper bounds with a single threshold for all allowed cutoffs and all pairs of coefficients. [ModelMargin](../MixedCube/ModelMargin.lean) takes the inner exponent strictly below the endpoint and absorbs the difference into the allowed loss.

[ModelLower](../MixedCube/ModelLower.lean) uses one and the same choice of both coefficient sequences for the two lower bounds. The existential statement supplies a common witness and the universal statement applies to every admissible pair. [PeriodDetection](../MixedCube/PeriodDetection.lean) proves the inverse inequality for every bounded periodic test.

[ProgressionCompletion](../MixedCube/ProgressionCompletion.lean) lifts the two translated progressions and uses [the translated rectangle bound](../MixedCube/ShiftedBox.lean#L41). Inclusion and exclusion reduce it to four instances of [the anchored count from Residues](https://github.com/Vulkin-prog/two-prime-residues-lean/blob/d10c6c135cae8eb9598592ce1e4bd730a51b7ca0/PrimeResidues/RealCompletion.lean#L54). [TranslatedHyperbola](../MixedCube/TranslatedHyperbola.lean) supplies both the uniform form and the parameters used in the paper.

[RecoveryData](../MixedCube/RecoveryData.lean) records a superset of the admissible patterns using only the tests needed to recover them. [FixedRows](../MixedCube/FixedRows.lean) counts every finite family in that superset for arbitrary prescribed nonzero direction vectors. Application to the second square will also require checking those tests on its summation range.

## Simultaneous congruences in the first column

[ChargeAt](../MixedCube/ChargeAt.lean) prices the line of offsets and both free translations. [AtPoint](../MixedCube/AtPoint.lean) proves both the unrestricted count per nonzero minor and the sharper count at a fixed visible point. [HighBox](../MixedCube/HighBox.lean) and [HighLifts](../MixedCube/HighLifts.lean) supply representatives simultaneously for all periods. [JointCount](../MixedCube/JointCount.lean) gives the finite density estimate, and [JointDensity](../MixedCube/JointDensity.lean) gives its asymptotic form.

The premise `Retained` is one-sided. Every retained class, on every lift, has to meet the visibility condition and the four divisibility tests used in the proof. A pair may impose more restrictions. The hypotheses on the periods and row sizes are explicit. Matching the tests to the columns in the amplified sum belongs to the proof of 6.2.

## Counting the second square

[SecondTerms](../MixedCube/SecondTerms.lean) specifies a superset of the possible tuples in the second square after the two exclusions. [MixedModuli](../MixedCube/MixedModuli.lean) and [WindowCount](../MixedCube/WindowCount.lean) count the two Bézout coordinates with complementary residue restrictions. [LastDivisor](../MixedCube/LastDivisor.lean) recovers the common factor at the end. [MinorCount](../MixedCube/MinorCount.lean) prices a nonzero minor and its offset line. [OuterCodes](../MixedCube/OuterCodes.lean) proves the explicit bound before asymptotic normalization. Injecting the summands of the second square into these tuples is part of 6.2.

## Two remaining functions

[PartialRectangle](../MixedCube/PartialRectangle.lean) leaves a chosen number of variables unexpanded. [ReciprocalLevel](../MixedCube/ReciprocalLevel.lean) gives a fibre bound at every level. [EchoCost](../MixedCube/EchoCost.lean) applies the two-variable Fourier inequality of the seed and [SixSlides](../MixedCube/SixSlides.lean) averages the exceptional shifts. [OrderedAverage](../MixedCube/OrderedAverage.lean) proves the resulting $24P^{-1/128}$ bound for the complete translated pair with the modulus of its periodic coefficient retained.

## Primitive mode

[ExactDrift](../MixedCube/ExactDrift.lean) keeps the real displacement in the index-$P$ basis from *Complements*. [PairTransfer](../MixedCube/PairTransfer.lean) freezes it in a complete translation average. [MassCauchy](../MixedCube/MassCauchy.lean) and [BandPeriodic](../MixedCube/BandPeriodic.lean) give linear dependence on the mass. [PrimeSlices](../MixedCube/PrimeSlices.lean) retains this mass even on exceptional lines. [ModeChange](../MixedCube/ModeChange.lean) and [ModeBill](../MixedCube/ModeBill.lean) verify the exponents.

In [PrimitiveMode](../MixedCube/PrimitiveMode.lean) the function $\Psi$ is already evaluated on the integral inputs, including the scale change. The inner radius is $T$ and the containing square has radius $R$. Divide by any fixed upper bound on the amplitude before applying the lemma. The angle in `summand` uses orthogonal projection. The numerators of the four original rows can be used without the factor $c$ by putting that factor, the denominator and the integrality test into each one-variable function.

In §12, `Zero.four` keeps two U³ norms and two L² norms, all in probability measure. It applies without size restrictions on the four functions over any finite field. `Zero.three` is the analogous bound for three forms with U², U² and L².

The file [SquareTwist](../MixedCube/SquareTwist.lean) treats arbitrary real quadratic modulations on the short support. [TileEstimate](../MixedCube/TileEstimate.lean) includes completion with a linear phase and the clipping to the ambient square. [QuadraticCuts](../MixedCube/QuadraticCuts.lean) controls integral quadratic tests. The periodic coefficient and the summation over common divisors enter in the following steps.

[FourthMask](../MixedCube/FourthMask.lean) treats the three- and four-direction cases of §12 together. The coefficient on the last row is a parameter. The bound includes all the original divisibility and size tests, and all linear phases.

[PrimitiveSurvey](../MixedCube/PrimitiveSurvey.lean) gives the bound on visible points after a table of one-coordinate Fourier coefficients has been supplied. [ModeEnergy](../MixedCube/ModeEnergy.lean) proves the sum of quadratic norms, [PairPrice](../MixedCube/PairPrice.lean) sums the pair of densities, and [VisibilityCost](../MixedCube/VisibilityCost.lean) bounds the tail by 18 times the squared box radius divided by the cutoff.

[OneCoordinate](../MixedCube/OneCoordinate.lean) constructs the table by Fourier transformation of a sparse fibre. [SignalTests](../MixedCube/SignalTests.lean) applies the estimate to the actual determinant phase, for every integral character, with arbitrary choice of the complement. [WeightedZero](../MixedCube/WeightedZero.lean) treats the Jacobian 1/x₁ uniformly in the cuts and the remaining additive character. These estimates are inputs to the determinant expansion.

[ZeroSlot](../MixedCube/ZeroSlot.lean) treats the actual discrete zero mode over a family of integral half-spaces, including a common average over shifted thresholds. It is uniform in the linear phase. The bounds on the period, heights, small divisors and the support of the region are explicit inputs.

[NormalizedKernel](../MixedCube/NormalizedKernel.lean) supplies the regularity and support needed for the nonzero modes. This holds pointwise in the extra integer displacement. The scalar in the additive character is the real number h/m.

[OscillatingSum](../MixedCube/OscillatingSum.lean) applies the proved nonzero-mode estimate to every retained frequency and adds the answers. Its `ModeRule` is proved eventually by `eventually_rule`. [ActiveMass](../MixedCube/ActiveMass.lean) handles the unit average for any stable set, even if it contains non-unimodular classes.

[TruncatedFormula](../MixedCube/TruncatedFormula.lean) proves the finite Fourier formula for the determinant progression, with a uniform error at most L⁻¹¹⁰⁰ per primitive point and character. The spectrum is first taken modulo m x₁. The surviving indices have absolute value at most m L²⁵.

[SmoothedEstimate](../MixedCube/SmoothedEstimate.lean) combines the constant and oscillatory terms, using a dual Fourier bound on a general periodic weight. `Fourier.dvd` evaluates the cost of a single congruence, including signed divisors of the period.

[SharpDeterminant](../MixedCube/SharpDeterminant.lean) handles all the faces of the actual integral polytope. The error is at most 54 times the number of faces, the displacement allowance, the common box radius and the divisor bound. The general estimate keeps its geometric, arithmetic and scale hypotheses explicit.

[SharpSaving](../MixedCube/SharpSaving.lean) gives the finite two-term bound of §10. With Y = L⁴⁸⁰⁰ the two terms are Y²/L¹⁶ and (LM/c)²δ/L⁹. The factor U¹¹³ covers the uniformity losses and the Fourier bound. `reserve_eventually` permits U = L^ε for every fixed ε > 0. `Feasible` records the size and support conditions to be supplied by the two parameter sets.

[ShortAmplification](../MixedCube/ShortAmplification.lean) handles the first Cauchy step for the weight with its common-divisor restriction. The matching records two interval indices. [ShortProducts](../MixedCube/ShortProducts.lean) proves the resulting lower and upper bounds on the second entry constructed in §8.

[FirstTrim](../MixedCube/FirstTrim.lean) removes equal products and both prime divisibility obstructions for the weight with its common-divisor restriction. The estimate uses the parameter A = L^((1−2ρ)/24) and saves A²⁰ on these terms.

[AllRows](../MixedCube/AllRows.lean) changes variables to the reduced pair of moduli and the signed ratio. `sum_rows` proves the exact identity even after dropping the second product exclusion. [RowCoprime](../MixedCube/RowCoprime.lean) recovers coprimality with both primes.

[WeightedGcd](../MixedCube/WeightedGcd.lean) treats the first count with a nonconstant weight. [RatioBins](../MixedCube/RatioBins.lean) uses two indices for g and the absolute value of r.

[SecondSquare](../MixedCube/SecondSquare.lean) treats the weighted and unweighted sums. [PartnerAbsorption](../MixedCube/PartnerAbsorption.lean) proves the resulting bound on the number of exceptions given the count of surviving terms.

[SecondConclusion](../MixedCube/SecondConclusion.lean) supplies the required double-row count, verifies the injection into Lemma 7.2 and finishes the cost of discarding both vanishing minors and the prime obstructions. [ColumnData](../MixedCube/ColumnData.lean) records the inverse formulas for admissible pairs.

[ColumnRestriction](../MixedCube/ColumnRestriction.lean) deduces the content cutoff from just the first coefficient on X. [LineSpacing](../MixedCube/LineSpacing.lean) counts solutions on each integral line. [ColumnCodes](../MixedCube/ColumnCodes.lean) sums their reciprocal minor weights. [ThirdSquare](../MixedCube/ThirdSquare.lean) gives the third Cauchy inequality with an explicit cost of x¹³ M² L.

[ColumnRecovery](../MixedCube/ColumnRecovery.lean) proves uniqueness at fixed columns and pattern. [RepeatSavings](../MixedCube/RepeatSavings.lean) applies Lemma 8.1 in both orders and bounds the repeated contribution by A₀/A¹⁶.

[Readout](../MixedCube/Readout.lean) gives eight integer divisions per pattern. [RecoveredTests](../MixedCube/RecoveredTests.lean) collects the inequalities, six prime tests, four lifts, two large coprimalities per pattern and two support conditions. [InverseRows](../MixedCube/InverseRows.lean) proves that a solution gives admissible rows with the prescribed data, and reconstruction recovers every input.

[Packets](../MixedCube/Packets.lean) fixes the minor, content, orientations and both parameter patterns. [PacketSum](../MixedCube/PacketSum.lean) proves the resulting sum identity on primitive frames. The unscaled frame has determinant −ad and the primitive frame has determinant −ad/c.

[FourMobius](../MixedCube/FourMobius.lean) and [DominantDivisors](../MixedCube/DominantDivisors.lean) expand the four tests against a and reduce to a single choice of divisors at a cost of x⁴. [LongDivisor](../MixedCube/LongDivisor.lean) bounds every term with a divisor above L²⁰ by x²Y²/L¹⁹.

[PeriodBound](../MixedCube/PeriodBound.lean) proves m ≤ L⁹⁸. [LinearArithmetic](../MixedCube/LinearArithmetic.lean) clears every denominator. [PeriodFactors](../MixedCube/PeriodFactors.lean) proves that each congruence modulus divides the resulting common period. [CongruenceFee](../MixedCube/CongruenceFee.lean) gives a Fourier mass of at most 4096 for the periodic indicator.

[ActiveSet](../MixedCube/ActiveSet.lean) constructs a unit-stable support and proves the visibility condition and both row tests for every lift. [ShortRows](../MixedCube/ShortRows.lean) verifies the L⁴ bounds on the numerators and signed denominators. [ActiveDensity](../MixedCube/ActiveDensity.lean) prepares these sets for the joint density estimate of Lemma 9.1.

[SignedAxis](../MixedCube/SignedAxis.lean) normalizes signs while retaining the exact height. [IsolatedRows](../MixedCube/IsolatedRows.lean) constructs a permutation for each possible cross-coincidence. [PacketQuad](../MixedCube/PacketQuad.lean) proves the four-weight identity and both U³ bounds for the permuted forms.

[PatternGates](../MixedCube/PatternGates.lean) translates twelve inequalities per pattern, including the two strict exclusions. [PacketGates](../MixedCube/PacketGates.lean) shares eight walls between the patterns, for a total of at most 32 nonconstant tests with integral normals.

[WallControl](../MixedCube/WallControl.lean) handles all threshold translates. [FitTube](../MixedCube/FitTube.lean) checks the complete set of hypotheses for the sharp determinant bound, including the boundary thickness and the ratio of the two radii.

[SelectFrame](../MixedCube/SelectFrame.lean) equates each selected matrix sum to the determinant sum with all gates and periodic filters. [PacketEstimate](../MixedCube/PacketEstimate.lean) proves both savings for every packet of the third square, including the cost of the Möbius expansion. Its density certificate satisfies the visibility and activity tests of Lemma 9.1.

[TwoPacketPrices](../MixedCube/TwoPacketPrices.lean) cancels the squared content. [SumPacket](../MixedCube/SumPacket.lean) applies the joint density estimate to the actual residue sets. [SumContent](../MixedCube/SumContent.lean) counts contents and orientations. [SumMinors](../MixedCube/SumMinors.lean) sums the two estimates with the positive and reciprocal powers of the signed minor.

`Band.third_gain` absorbs both determinant sums and the deleted repeated parameters. `BackwardSquares` and `ControlledRaw` give a single finite inequality for the original congruence sum under the gcd cutoff and a cyclic norm hypothesis. The square of this sum is at most x¹³Y⁴/A, where A = L^((1−2ρ)/24). The factor x includes the loss from the lower bound for the common prime pool.

`ProgressionCut` handles all steps, including steps larger than the prefix. `GcdExpansion` and `GcdCyclic` transport the cutoff into U³. `RejectedTriples` distinguishes exact products, for which the modulus is free. `RestoreRaw` puts the discarded terms back under the sum of absolute values. `finite_raw` now bounds the square by x¹⁴Y⁴/A.

`Bilinear.Sizes` uses a single comparison constant B. With the notation of (6.1), `radius ρ` is ρ/4800 and `below ρ` is ζ/4800. The comparison at the lower end of Q is exact. `Target` has no factorization restriction on a. `Season.raw_bound` allows the comparison constant to grow with Y up to Y^((1−2ρ)/10¹¹). `proposition_6_2` specializes this estimate to the norm and a uniform threshold for any fixed comparison constants.

For §6, `Projection.Bounded.dvd` realizes conductor divisibility as an average over the kernel of reduction on units. `Bounded.pool_bound` extends this to any set of conductors by Möbius inversion. `projected_lines` removes all additive denominators below the same threshold. `spectral_projection` combines the higher denominators with the free numerator bound. Its two intervals, input of bounded additive mass and unit class may all vary with the modulus.

`CyclicSplit` supplies one prime, one extension and one pair of functions on the entire product support. `ShortPoint` proves the missing pointwise bound by summing the divisors common to the level and the sampled integer. The value at zero is treated by support. `CyclicCoefficient` bounds each Fourier coefficient by U³ directly by summing translates of the modulated input. `ShiftProjection` uses this bound and the same interval kernel as the model.

`CentralMargins` and `CentralCharges` take the intermediate conductor level D = Y^(1/32). They verify all power comparisons for M and 2M, uniformly down to the lower limit for Q. `CentralDyad` applies the multiplicative large sieve only to the short model to lower the threshold to M^(1/2400). `Frame.trilinear` prices all three coefficients at the same subpower majorant.

`TriplePrefix` uses the logarithm code from `PrimeVariance.LogCode`. `Projection.separate` in `TripleInterval` separates every product cutoff on three factors. `Frame.each` allows each modulus its own interval and `Frame.sum_over` still retains the actual cardinality of the signed list. `theorem_6_1` includes arbitrary fixed divisor bounds on all three dyads, the stated comparison constants and the endpoint saving.

### The variant following Theorem 6.1

[SWInterval](../MixedCube/SWInterval.lean) restricts the factor satisfying the interval Siegel–Walfisz condition after fixing the other two and permits all three choices by cyclic permutation. [SWLow](../MixedCube/SWLow.lean) sums the small conductors, and [SWMedium](../MixedCube/SWMedium.lean) applies Fourier separation and the two large-sieve bounds to the intermediate band. Both estimates have a common bound for every residue and interval at one modulus.

[SWProjection](../MixedCube/SWProjection.lean) chooses the logarithmic orders and proves the uniform correction on a larger range of sizes. [SWTheorem](../MixedCube/SWTheorem.lean) restores the coprime average. It proves boundedness before using each supremum to dominate a term, and gives the no-cut version by taking the full interval up to the fourth power of Y.

### Rectangular products and rational classes

`Progressions.Classes` uses reduced representatives in [0,q), with a nonzero signed numerator, positive denominator and the full condition modulo q/e. `Family.all_lifts` and `Balanced.lift_adjust` turn estimates for common fractions into a maximum over all admissible classes. The proof uses the exact factorization of conductors in `JointConductor`. `StripProduct` controls each regrouping by the number of divisors, and `StripDyads` distributes the weight without multiplicity. `Balanced.small_q` and `Balanced.adjust` are the two sieve steps.

`long_group` and `three_group` include all unit classes and the prescribed height as a consequence. The latter uses `compares_eventually` in [ThreeInput](../MixedCube/ThreeInput.lean), which imports the full proof of the rectangular comparison. `central_groups` uses the uncut form of Theorem 6.1 and transfers it back through all twists, common fractions and small conductors. [RectangleReduction](../MixedCube/RectangleReduction.lean) connects the cases. The two dispersion estimates enter this step as explicit hypotheses `ShortEstimate` and `AboveEstimate` in [OpenInputs](../MixedCube/OpenInputs.lean). The first is proved below.

### Selection before splitting a product into dyads

[ChooseGroups](../MixedCube/ChooseGroups.lean) checks the alternatives on the list of original exponents. The selected smaller factor in the three-group alternative is a single interval. The result uses the regrouping budget in [CollectSides](../MixedCube/CollectSides.lean) for an arbitrary fixed number of inputs.

### Uniformity in Proposition 14.1

`Rectangular` in [RectangleStatement](../MixedCube/RectangleStatement.lean) is the target at comparable scales. The fixed number j of sides may be greater than fourteen. The theorem `Uniformity.rectangular` specializes a statement with a wider range for the product Y, as low as X^(1−μ). `uniform_reduction` proves that wider statement under the two dispersion estimates grouped in `Dispersions`. The two estimates enter explicitly as hypotheses and share a single smaller height. The parameters are chosen before the list, the dyad, its coefficients and the cutoff.

[PairRemainder](../MixedCube/PairRemainder.lean) starts the short-factor argument. `Marked.kernel_orthogonal` gives exact zero mean for a product of high kernels as soon as the common divisor of the levels is at most the cutoff. `Marked.blocks_budget` and `Marked.pair_remainder` work for arbitrary finite mixtures of translated intervals of the same length.

[CleanSquare](../MixedCube/CleanSquare.lean) reduces the full high-kernel square to the centred indicator on the active pairs. `Marked.Dyad.compare` includes the large-gcd terms, projection remainders and both discarded sets of short arguments.

[BeforeFourier](../MixedCube/BeforeFourier.lean) connects this analysis to a dyadic bilinear sum by exact linearisation, Cauchy–Schwarz and an expansion with two independent moduli. `Marked.Dyad.initial` isolates the centred oscillatory sum on compatible pairs.

[Truncation](../MixedCube/Truncation.lean) and [StepVariation](../MixedCube/StepVariation.lean) give exact discrete Fourier inversion with an explicit tail and multiplier variation.

`Marked.Dyad.by_fourier` in [BareControl](../MixedCube/BareControl.lean) reduces the short-factor contribution to partial sums of the bare phase, with no remaining Fourier multiplier. A common subset of signed frequencies and an arbitrary weight depending on the moduli are allowed.

[PacketControl](../MixedCube/PacketControl.lean) reduces the bare phases to packets with fixed gcds, the full part of the first short argument supported on the shared primes, and two residue classes. `Marked.Dyad.join` proves both directions of the test used to recombine rows and columns.

`Marked.Dyad.bill_bound` in [AtomSum](../MixedCube/AtomSum.lean) rewrites a packet as an inner sum with pairwise cross-coprimality. It uses the exact finite prime-colouring average of the Goldbach Proofs contributors via `TwinSwitch.ETwo` in the pinned KloostermanComplements checkout.

[DIAdapter](../MixedCube/DIAdapter.lean) connects the corrected Deshouillers–Iwaniec inequality to a single dyadic-block interface. The source is `Conjectures.Goldbach.Maynard11over21.fouvry_di_theorem12` in the pinned KloostermanComplements checkout, originally from the Goldbach Proofs contributors. The proof checks the lower bound on every auxiliary spectral height and identifies the inverse and the phase conventions.

[RowEnergy](../MixedCube/RowEnergy.lean) and [ModeSum](../MixedCube/ModeSum.lean) identify the second square with the smoothed reciprocal-phase sum. The two extended moduli have the precise order used by the spectral input, and the proof of the identity on the common denominator permits non-coprime numerators on each side.

[ZeroCount](../MixedCube/ZeroCount.lean) and [RefinedEnergy](../MixedCube/RefinedEnergy.lean) control zero numerators and the full multiplicity second moment respectively.

[PowerMargin](../MixedCube/PowerMargin.lean) gives a finite bound on every cross-coprime packet. It combines the multiplicity estimates, the zero response and the corrected dyadic estimate. The partition handles overlapping input windows by assigning each nonzero mode to one window.

[FiniteShort](../MixedCube/FiniteShort.lean) puts the analytic pieces together for one common integer target. `Marked.Room.finite` gives the squared bound 800 Z¹¹ (MN)²/W, including all exceptional moduli and frequencies from the reduction. The spectral range is a field of the finite hypotheses with a separate eventual proof.

`Marked.short_eventually` in [ShortFinal](../MixedCube/ShortFinal.lean) gives `ShortEstimate` unconditionally, with the original signed numerator, rational denominator, moving lengths and high-conductor threshold. [SingleInput](../MixedCube/SingleInput.lean) leaves exactly `AboveRange` as a hypothesis of `Progressions.uniform_of_above`.

### The product above the modulus

[TwoHeights](../MixedCube/TwoHeights.lean) and [TwoColumns](../MixedCube/TwoColumns.lean) allow different growth factors on either side of the trace formula. [LevelEnergy](../MixedCube/LevelEnergy.lean) controls one exceptional spectral measure by its ordinary geometric sum. [LevSigned](../MixedCube/LevSigned.lean) treats both signs of the first frequency, including the holomorphic contribution for equal signs. These are individual-level estimates. See [NOTICE](../NOTICE) for the adapted proofs.

[LevReciprocal](../MixedCube/LevReciprocal.lean) gives an explicit correlation bound over the units of any modulus q with d |aᵢ| < q for both nonzero slopes. The two additive offsets have common denominator d and can differ. The coefficient is 16 Z² |a₁| in front of H² + qd under the divisor and dyadic count assumptions of `Scope`.

[LevAtLevel](../MixedCube/LevAtLevel.lean) reduces a column supported in [P,2P] to finite Kloosterman sums on multiples of its level N. Only the multipliers c with PY/N < c ≤ 100000 PY/N enter. The bound includes the exact fourth Fourier moment of the positive test.

[LevRational](../MixedCube/LevRational.lean) proves the second column estimate for every interval in one dyad, for either additive sign and any Mellin parameter. The height can be taken as N/d at level N > d.

[LevMixed](../MixedCube/LevMixed.lean) proves the mixed Kloosterman estimate with a smooth modulus weight and a prescribed energy bound on each column. [LevCusps](../MixedCube/LevCusps.lean) fixes the orientation of the inverse, the divisibility condition on the modulus and both signs.

[LevCrossing](../MixedCube/LevCrossing.lean) controls the energy of equal differences in two independent rows by integral spacing. [LevSparse](../MixedCube/LevSparse.lean) applies the Weil–Estermann bound on the unramified part of each slope.

[LevDense](../MixedCube/LevDense.lean) treats the difference column on each full rectangle. [LevIncrement](../MixedCube/LevIncrement.lean) and [LevGridSum](../MixedCube/LevGridSum.lean) give the variation estimate for a logarithmic phase on an affine grid. [LevReduce](../MixedCube/LevReduce.lean) projects a unit onto two quotient moduli whose least common multiple is the original modulus.

[LevBlockRate](../MixedCube/LevBlockRate.lean) keeps the exceptional loss explicit through the spectral estimate for one pair of dyads. The quantity ppm in [LevOverhead](../MixedCube/LevOverhead.lean) equals one millionth in the exponent. The constants are uniform once the main parameter is sufficiently large.

[LevFullJ](../MixedCube/LevFullJ.lean), `Levels.Bench.price_signed`, proves the saving for a nonzero difference and either sign of the second frequency. The two rows and the second frequency run over arbitrary integer intervals up to the prescribed heights. The factor involving the common divisor g of the two slopes is at most √g.

[SwFold](../MixedCube/SwFold.lean) projects a finite Fejér weight to a smaller period. [SwFourier](../MixedCube/SwFourier.lean) gives exact completion on the lifted progression. [SwBeamPrice](../MixedCube/SwBeamPrice.lean) estimates the noncoincident part after summing all frequencies, including the Ramanujan term at zero.

[SwGramPrice](../MixedCube/SwGramPrice.lean) estimates one entry of the positive quadratic form, including compatible classes and both kinds of frequencies. [SwCoincidence](../MixedCube/SwCoincidence.lean) identifies the zero difference exactly with equality of two integer products.

[SwWeighted](../MixedCube/SwWeighted.lean), `Switch.Deck.weighted`, bounds the sum of the second moments with weight r. [SwMatchLevel](../MixedCube/SwMatchLevel.lean) verifies both ends of the level range after the short variable is divided by a factor of w. [SwCountDiag](../MixedCube/SwCountDiag.lean) and [SwCountLive](../MixedCube/SwCountLive.lean) count equal products and sum the remaining entries, respectively.

[SwControl](../MixedCube/SwControl.lean) removes the two nonnegative weights. [SwFirstPower](../MixedCube/SwFirstPower.lean) applies weighted Cauchy. [SwMoving](../MixedCube/SwMoving.lean), `Switch.Deck.moving`, allows the remaining short interval to depend on all three outer variables.

[SwGoTransfer](../MixedCube/SwGoTransfer.lean) gives an explicit bijection including both endpoints of the gap condition. [SwGoTerms](../MixedCube/SwGoTerms.lean) transports the phases as well. [SwGoFinish](../MixedCube/SwGoFinish.lean), `Switch.Scales.switched`, sums the resulting estimate over all common parts and residue data.

[RiMainPair](../MixedCube/RiMainPair.lean), `Rise.Field.retained`, applies the switched estimate to the actual product dyads. The auxiliary scale is X^(4000ξ), the cutoff on w is X^(30ξ) and the original frequency interval has length at most ⌊Q/(20M)⌋.

[RiMainSquare](../MixedCube/RiMainSquare.lean) estimates the full unprojected contribution on each interval of nonzero frequencies. [RiLostSum](../MixedCube/RiLostSum.lean) includes the coincidence of the two product indices, the large common divisors and the large square factors. [RiSwapTotal](../MixedCube/RiSwapTotal.lean) handles the reciprocity error separately.

[RiCrossed](../MixedCube/RiCrossed.lean), `Rise.Field.crossed`, bounds the mixed product for each pair of original indices before summing over them. [RiFactor](../MixedCube/RiFactor.lean) handles the totient, [RiLow](../MixedCube/RiLow.lean) gives the finite expansion into progression tests and [RiWeilCost](../MixedCube/RiWeilCost.lean) estimates the reciprocal phase.

[RiDamp](../MixedCube/RiDamp.lean) and [RiBB](../MixedCube/RiBB.lean) handle two low factors at a time. [RiOff](../MixedCube/RiOff.lean), `Rise.Field.off`, puts all four contributions together for the actual centered square, uniformly on every subinterval of positive frequencies up to the Fejér length. The negative frequencies follow by conjugation.

[RiPlancherel](../MixedCube/RiPlancherel.lean), `Rise.parseval`, gives the exact energy identity on the units. [RiZero](../MixedCube/RiZero.lean) estimates the zero mode after counting all factorizations of a modulus. [RiLit](../MixedCube/RiLit.lean), `Rise.Field.lit_bound`, combines it with the nonzero estimate through the discrete Fejér expansion.

[RiTrace](../MixedCube/RiTrace.lean) and [RiFibre](../MixedCube/RiFibre.lean) give `Rise.fibre_trace`. [RiFibreSize](../MixedCube/RiFibreSize.lean) counts the lifts and [RiGain](../MixedCube/RiGain.lean) returns the saving on the sum of absolute values over the original set of moduli.

[RiTotalDelete](../MixedCube/RiTotalDelete.lean) counts the omissions by reusing the dyadic pointwise estimates from the short-factor proof. [RiRecover](../MixedCube/RiRecover.lean) controls arbitrary independent coefficients in the two short factors. [RiAbove](../MixedCube/RiAbove.lean) proves `Rise.above` and discharges the last input of the uniform estimate. [RectangleTheorem](../MixedCube/RectangleTheorem.lean) gives both the uniform moving-length result and the assertion for product lengths comparable with the reference parameter.

### Transfer from boxes to maximal prefixes

[TrTiling](../MixedCube/TrTiling.lean) gives an exact decomposition of a finite Dirichlet convolution. [TrMajor](../MixedCube/TrMajor.lean) bounds the sum of absolute contributions by the ordered divisor function before cutting the product. [TrBox](../MixedCube/TrBox.lean) applies the moving-scale theorem to every whole cell.

[TrEdges](../MixedCube/TrEdges.lean) localizes missed terms and [TrResponse](../MixedCube/TrResponse.lean) proves the exact split. [TrProduct](../MixedCube/TrProduct.lean), `Transfer.plain_products`, provides a common maximal prefix estimate at level 1/2 + η for products of any fixed number of interval or short, bounded factors, with a conductor cutoff.

[TrLog](../MixedCube/TrLog.lean) writes the logarithm exactly as a nonnegative sum of interval indicators. [TrMangoldt](../MixedCube/TrMangoldt.lean), `Transfer.mangoldt_high`, applies the seven-convolution identity from `FreeNumerator.HB` at half the reference length.

[TrPsiSaving](../MixedCube/TrPsiSaving.lean) proves `Transfer.psi_saving`. Both the residue class and the endpoint can depend on the modulus. The twist estimate is [the checked sharp bound from Windows](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean/blob/4efb3b705af54850a096b06076dcd656c5898155/Windows/SharpBridge.lean#L29), which itself uses the PrimeVariance proof with the external nonvanishing theorem. The principal character is restored separately, including the floor error.

[TrThin](../MixedCube/TrThin.lean) and [TrEnergy](../MixedCube/TrEnergy.lean) give a second moment for an arbitrary nonnegative sparse weight, uniform over the chosen class. [TrPowers](../MixedCube/TrPowers.lean) applies it to higher prime powers. [TrTheta](../MixedCube/TrTheta.lean) uses the modulus one term and [TrPi](../MixedCube/TrPi.lean) finishes the prime count for every prefix by summation by parts.

[TrIntervals](../MixedCube/TrIntervals.lean) identifies interval discrepancies with differences of prefix errors. [TrSup](../MixedCube/TrSup.lean) takes the supremum over $0\leq s\leq t\leq X$ and the maximum over the canonical representatives in `Classes q` inside the sum. [TrSmallRange](../MixedCube/TrSmallRange.lean) restricts control at a fixed large scale to cover the full range $X\geq 3$. [TrPrimes](../MixedCube/TrPrimes.lean) gives both the power bound and Theorem 1.3.

[TrPrimitive](../MixedCube/TrPrimitive.lean) reduces an arbitrary nonprincipal character to its primitive character with a Möbius sum over divisors. [TrCofactor](../MixedCube/TrCofactor.lean) separates tuples with all entries short from those with a distinguished long factor. [TrUnit](../MixedCube/TrUnit.lean) combines this with Proposition 14.1 and proves the full unit prefix estimate in the proof of Corollary 1.4.

[TrLocalPairs](../MixedCube/TrLocalPairs.lean) and [TrLocalSum](../MixedCube/TrLocalSum.lean) classify the first factor of an ordered factorization by its gcd with d. [TrLocalCopy](../MixedCube/TrLocalCopy.lean) inserts the resulting Möbius divisor into the shift. [TrLocalIdentity](../MixedCube/TrLocalIdentity.lean) proves the local expansion for every j ≥ 1 and d ≥ 1.

[TrGcdClass](../MixedCube/TrGcdClass.lean) defines the discrepancy with the gcd average. [TrDivide](../MixedCube/TrDivide.lean) handles both failure of invertibility and growth of the rational height. [TrRange](../MixedCube/TrRange.lean) and [TrLargeOffset](../MixedCube/TrLargeOffset.lean) handle small and large shifts. [TrTotal](../MixedCube/TrTotal.lean) puts the real interval supremum inside all three sums. [TrCollect](../MixedCube/TrCollect.lean) sums over gcds. [TrDivisors](../MixedCube/TrDivisors.lean) gives Corollary 1.4 for every real X ≥ 1 and [TrOrdered](../MixedCube/TrOrdered.lean) identifies the coefficient with the cardinality of the set of ordered factorizations.

### Real side lengths in Proposition 14.1

[TupleLengths](../MixedCube/TupleLengths.lean) converts each length to an exponent in base $Y=\prod X_i$. An interval indicator on its entire dyad gives the required restricted test, even when the interval is empty. [TupleTheorem](../MixedCube/TupleTheorem.lean) evaluates the product recursively, with the original sequences on their own dyads. It gives the exponent $\sigma_0=\omega/5$ directly.

### The extremal example and consequences for primes

[ExamplePairs](../MixedCube/ExamplePairs.lean) counts ordered pairs on the grid, including and then removing the diagonal. [ExampleEdges](../MixedCube/ExampleEdges.lean) parametrizes all the chosen edges. [ExampleSharp](../MixedCube/ExampleSharp.lean) checks both scales, the density threshold and the exact pair count.

[TrFixed](../MixedCube/TrFixed.lean) includes the signed numerator at every coprime modulus and deduces the fixed-numerator estimate of the abstract. [TrLong](../MixedCube/TrLong.lean) bounds the prime logarithm sum on any long interval using two prefixes. [TrExceptional](../MixedCube/TrExceptional.lean) constructs the common exceptional set and gives the lower bound for all classes and intervals at once.

### Sharpness of the arc estimate

* [ArcBlocks](../MixedCube/ArcBlocks.lean), [ArcCodes](../MixedCube/ArcCodes.lean) and [ArcFrame](../MixedCube/ArcFrame.lean) index the sparse edges and add a complete square at the end. [ArcSeparated](../MixedCube/ArcSeparated.lean) separates blocks on the circle. [ArcMissed](../MixedCube/ArcMissed.lean) counts uncovered edges.
* [ArcPeriods](../MixedCube/ArcPeriods.lean) and [ArcPrices](../MixedCube/ArcPrices.lean) compare the two budgets with this count. [ArcWindows](../MixedCube/ArcWindows.lean) checks the vertex ranges. [ArcLifts](../MixedCube/ArcLifts.lean) gives one denominator on both sides.
* [ArcSharpness](../MixedCube/ArcSharpness.lean) proves that no exponent above δ/2 works in the positive box, and that the constants 4 and 2 fail at equality in the signed box. The positive endpoint remains undecided by these examples.

### Comparison

The [statement table](statements.md) links each of the 36 self-contained statements to its proof. The [verification guide](verification.md) distinguishes the inputs reached by those proofs from the additional statements checked separately.

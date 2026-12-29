module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Units
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import MixedCube

/-! # Equal frequencies in a mixed cube and primes in arithmetic progressions

Numbering follows the first edition. Power losses hold for each fixed positive
exponent, with the other variables uniform beyond a common threshold. All circle
coordinates are given by real representatives. Intervals have real endpoints. -/
open Finset Real Filter
open scoped BigOperators Classical ComplexConjugate ArithmeticFunction
@[expose] public section
noncomputable section
-- Keep the same additive instance on cyclic groups as in the standalone statements.
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
namespace CollisionRecord
variable {ε δ γ η ρ σ u : ℝ} {j n : ℕ}
/-- Positive integers up to the real endpoint X. -/ def upto (X : ℝ) := Ioc 0 ⌊X⌋₊
/-- Integers with absolute value at most L. -/ def axis (L : ℝ) : Finset ℤ := Icc (-⌊L⌋) ⌊L⌋
/-- Circle distance to zero at most w. -/ def Near (x w : ℝ) := ∃ k : ℤ, |x-k| ≤ w

/-! ## 1.1–1.2. Coincident labels and covers by arcs -/
namespace Labels
variable {ι : Type*}
/-- One left and one right vertex. -/ abbrev Edge := ℤ × ℤ
/-- Signed vertex boxes and the required difference interval. -/
structure Geometry (M : ℝ) (E : Finset Edge) : Prop where
  left : ∀ e ∈ E, |(e.1:ℝ)| ≤ 4*M
  right : ∀ e ∈ E, |(e.2:ℝ)| ≤ 4*M
  size : ∀ e ∈ E, M < (e.2:ℝ)-e.1 ∧ (e.2:ℝ)-e.1 ≤ 2*M
/-- Density threshold with a fixed positive margin. -/ def Dense (X M ε ρ : ℝ) :=
  X^ε * max (M^(-(1:ℝ)/4)) (X^(-(1:ℝ)/20)) ≤ ρ
/-- Circle constraint allowing error 4/N. -/
def TestEdges (N b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge) : Prop :=
  ∀ e ∈ E, Near (((e.2:ℝ)-e.1)*(g e.2-f e.1)-b) (4/N)
/-- Allowed right vertex set. -/
structure Box (M : ℝ) (S : Finset ℤ) : Prop where
  scale : 1 ≤ M
  loc : ∀ s ∈ S, |(s:ℝ)| ≤ 4*M
/-- Labels on the grid of step 1/p. -/ def Grid (S : Finset ι) (p : ℕ) (g : ι → ℝ) :=
  ∀ s ∈ S, ∃ z : ℤ, (p:ℝ)*g s = z
/-- Equality modulo one. -/ def Same (x y : ℝ) := ∃ z : ℤ, x-y = z
/-- Ordered coincident pairs including the diagonal. -/ def equalPairs (S : Finset ι) (g : ι → ℝ) :=
  (S ×ˢ S).filter fun z => Same (g z.1) (g z.2)
/-- Two-sided comparison of p with X. -/ def Comparable (X C : ℝ) (p : ℕ) := (p:ℝ) ≤ C*X ∧ X ≤ C*p
/-- Coincident pairs at distinct right vertices. -/ def offDiag (S : Finset ℤ) (g : ℤ → ℝ) :=
  (equalPairs S g).filter fun z => z.1 ≠ z.2
/-- Circle constraint allowing error 3/N before rounding. -/
def ApproxGraph (N b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge) :=
  ∀ e ∈ E, Near (((e.2:ℝ)-e.1)*(g e.2-f e.1)-b) (3/N)
/-- Membership in an arc of length 1/X with a listed centre. -/
def Covered (X : ℝ) (W : Finset ℝ) (x : ℝ) := ∃ y ∈ W, Near (x-y) (1/(2*X))
/-- Numbers of arcs on the two sides and a single exceptional set of edges. -/
def DoubleCover (X M ρ δ γ : ℝ) (f g : ℤ → ℝ) (E : Finset Edge) :=
  ∃ L R : Finset ℝ, (L.card:ℝ) ≤ 4*X^δ/ρ^2 ∧ (R.card:ℝ) ≤ 4*X^δ/ρ^2 ∧
    ((E.filter fun e => ¬ (Covered X L (f e.1) ∧ Covered X R (g e.2))).card:ℝ) ≤
      2*(ρ/X^γ*M^2)
/-- Theorem 1.1. The count is for distinct vertices and uses the square of the density. -/
theorem theorem_1_1 {ε δ C : ℝ} (he : 0 < ε) (hd : 0 < δ) (hc : 1 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N ρ b : ℝ) (p : ℕ) (f g : ℤ → ℝ)
      (S : Finset ℤ) (E : Finset Edge), X = M*N → 1 ≤ M → M ≤ N →
      0 < ρ → ρ ≤ 1 → Dense X M ε ρ → Comparable X C p →
      Geometry M E → ρ*M^2 ≤ E.card → TestEdges N b f g E →
      Box M S → Grid S p g → (∀ e ∈ E, e.2 ∈ S) →
      ρ^2*M^2/X^δ ≤ (offDiag S g).card := by
  filter_upwards [Collisions.Labels.theorem_1_1 he hd hc] with X h M N ρ b p f g S E
    hx hm hn hr hu hρ hp hg hE ht hs hG hS
  exact h M N ρ b p f g S E hx hm hn hr hu hρ hp ⟨hg.left,hg.right,hg.size⟩
    hE ht ⟨hs.scale,hs.loc⟩ hG hS
/-- One cover on each side for any exceptional exponent below ε and δ/2. -/
theorem covers (hd : 2*γ < δ) (hg : 0 < γ) (he : γ < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N ρ b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge), X = M*N →
      1 ≤ M → M ≤ N → 0 < ρ → ρ ≤ 1 → Dense X M ε ρ → Geometry M E →
      ApproxGraph N b f g E → DoubleCover X M ρ δ γ f g E := by
  filter_upwards [Collisions.Labels.covers hd hg he] with X h M N ρ b f g E hx hm hn hr hu hρ hG ht
  exact h M N ρ b f g E hx hm hn hr hu hρ ⟨hG.left,hG.right,hG.size⟩ ht
/-- Corollary 1.2. The exceptional exponent is δ/4 and the constant is two. -/
theorem corollary_1_2 (hd : 0 < δ) (he : δ < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N ρ b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge), X = M*N →
      1 ≤ M → M ≤ N → 0 < ρ → ρ ≤ 1 → Dense X M ε ρ → Geometry M E →
      ApproxGraph N b f g E → DoubleCover X M ρ δ (δ/4) f g E := by
  filter_upwards [Collisions.Labels.corollary_1_2 hd he] with X h M N ρ b f g E hx hm hn hr hu hρ hG ht
  exact h M N ρ b f g E hx hm hn hr hu hρ ⟨hG.left,hG.right,hG.size⟩ ht
/-- Sharpness in §1. Here p = X = M² = t²⁴. The edge error is zero. -/
theorem sharpness {t : ℕ} (ht : 2 ≤ t) :
    let M := (t:ℝ)^12
    let ρ := 1/(t:ℝ)
    let S := Ioc (0:ℤ) (4*t^12)
    Dense (M*M) M (1/120) ρ ∧
    ∃ (g : ℤ → ℝ) (E : Finset Edge), Grid S (t^24) g ∧
      (∀ e ∈ E, 1 ≤ e.1 ∧ (e.1:ℝ) ≤ M ∧ e.2 ∈ S ∧ M < (e.2:ℝ)-e.1 ∧
        (e.2:ℝ)-e.1 ≤ 2*M ∧ Same (((e.2:ℝ)-e.1)*(g e.2-g e.1)) 0) ∧
      (E.card:ℝ) = ρ*M^2 ∧ ((offDiag S g).card:ℝ) + 4*M = 16*ρ^2*M^2 :=
  Collisions.Sharp.sharpness ht
/-- No γ above δ/2 works for 1.2 in the original box, even with arbitrary fixed constants. -/
theorem exponent_sharp {C : ℝ} (hd : 0 ≤ δ) (hu : δ < 1/10) (he : ε < 1/20)
    (hg : δ < 2*γ) (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∃ (M N : ℝ) (f g : ℤ → ℝ) (E : Finset Edge),
      X = M*N ∧ 1 ≤ M ∧ M ≤ N ∧ Dense X M ε (1/16) ∧ (1/16)*M^2 ≤ E.card ∧
      (∀ e ∈ E, 1 ≤ e.1 ∧ (e.1:ℝ) ≤ M ∧ 1 ≤ e.2 ∧ (e.2:ℝ) ≤ 4*M ∧
        M < (e.2:ℝ)-e.1 ∧ (e.2:ℝ)-e.1 ≤ 2*M ∧ Same (((e.2:ℝ)-e.1)*(g e.2-f e.1)) 0) ∧
      (∃ p : ℕ, X ≤ p ∧ (p:ℝ) ≤ 2*X ∧ ∀ z : ℤ,
        (∃ i : ℤ, (p:ℝ)*f z = i) ∧ (∃ j : ℤ, (p:ℝ)*g z = j)) ∧
      ∀ R : Finset ℝ, (R.card:ℝ) ≤ C*X^δ/(1/16)^2 →
        C*((1/16)/X^γ*M^2) < ((E.filter fun e => ¬ Covered X R (g e.2)).card:ℝ) := by
  filter_upwards [Collisions.Packing.exponent_sharp hd hu he hg hc] with X h
  obtain ⟨M,N,f,g,E,hx,hm,hn,hd,hE,hf,hp,hR⟩ := h
  refine ⟨M,N,f,g,E,hx,hm,hn,hd,hE,hf,hp,?_⟩
  intro R hmax
  refine lt_of_lt_of_eq (hR R hmax) (congrArg Nat.cast (congrArg Finset.card ?_))
  ext e
  rw [Finset.mem_filter,Finset.mem_filter]
  exact Iff.rfl
/-- At δ = 2γ the constants four and two fail on the larger signed box. -/
theorem signed_endpoint {C : ℝ} (he : ε < 1/20) (hg : 0 < γ) (hu : γ < 1/20)
    (hc : 0 < C) (hC : C < 33/16) :
    ∀ᶠ X : ℝ in atTop, ∃ (M N : ℝ) (f g : ℤ → ℝ) (E : Finset Edge),
      X = M*N ∧ 1 ≤ M ∧ M ≤ N ∧ Dense X M ε (1/16) ∧ Geometry M E ∧
      (1/16)*M^2 ≤ E.card ∧ (∀ e ∈ E, Same (((e.2:ℝ)-e.1)*(g e.2-f e.1)) 0) ∧
      (∃ p : ℕ, X ≤ p ∧ (p:ℝ) ≤ 2*X ∧ ∀ z : ℤ,
        (∃ i : ℤ, (p:ℝ)*f z = i) ∧ (∃ j : ℤ, (p:ℝ)*g z = j)) ∧
      ∀ R : Finset ℝ, (R.card:ℝ) ≤ 4*X^(2*γ)/(1/16)^2 →
        C*((1/16)/X^γ*M^2) < ((E.filter fun e => ¬ Covered X R (g e.2)).card:ℝ) := by
  filter_upwards [Collisions.Packing.signed_endpoint he hg hu hc hC] with X h
  obtain ⟨M,N,f,g,E,hx,hm,hn,hd,hG,hE,hf,hp,hR⟩ := h
  refine ⟨M,N,f,g,E,hx,hm,hn,hd,⟨hG.left,hG.right,hG.size⟩,hE,hf,hp,?_⟩
  intro R hmax
  refine lt_of_lt_of_eq (hR R hmax) (congrArg Nat.cast (congrArg Finset.card ?_))
  ext e
  rw [Finset.mem_filter,Finset.mem_filter]
  exact Iff.rfl
end Labels

/-! ## 1.3–1.4. Primes and divisor functions at a level above one half -/
namespace Distribution
/-- Nonzero signed numerator and positive denominator, both bounded by U. -/
def Small (U : ℝ) (a : ℤ) (b : ℕ) : Prop :=
  a ≠ 0 ∧ (a.natAbs:ℝ) ≤ U ∧ 0 < b ∧ (b:ℝ) ≤ U
/-- A congruence with invertible denominator. -/ def Represents (q c : ℕ) (a : ℤ) (b : ℕ) : Prop :=
  b.Coprime q ∧ (b:ZMod q) * c = a
/-- Reduced classes with the stated witnesses. Includes all unit lifts and the class modulo one. -/
def Classes (q : ℕ) (U : ℝ) : Finset ℕ :=
  (range q).filter fun c => c.Coprime q ∧
    ∃ (e : ℕ) (a : ℤ) (b : ℕ), e ∣ q ∧ 0 < e ∧ (e:ℝ) ≤ U ∧
      Small U a b ∧ Represents (q/e) c a b
/-- Upper bound on the modulus. -/ def level (X η : ℝ) := X^(1/2+η)
/-- Integer points of the real interval (s,t]. -/ def cells (s t : ℝ) : Finset ℕ := Ioc ⌊s⌋₊ ⌊t⌋₊
/-- The specified residue in I. -/ def slice (I : Finset ℕ) (q c : ℕ) := I.filter fun n => n ≡ c [MOD q]
/-- Sum of von Mangoldt weights in one class. -/
def psi (I : Finset ℕ) (q c : ℕ) : ℝ := ∑ n ∈ slice I q c, Λ n
/-- Number of primes in a finite set. -/ def primeCount (I : Finset ℕ) := (I.filter Nat.Prime).card
/-- Pairs of endpoints from zero to X. -/
def spans (X : ℝ) : Set (ℝ × ℝ) := {w | 0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ X}
/-- Supremum over all the allowed intervals. -/ def intervalSup (X : ℝ) (g : ℝ → ℝ → ℝ) :=
  sSup ((fun w : ℝ × ℝ => g w.1 w.2) '' spans X)
/-- Error against the length divided by the totient. -/ def psiDiscrepancy (s t : ℝ) (q c : ℕ) :=
  |psi (cells s t) q c - (t-s)/q.totient|
/-- Error against the actual prime count divided by the totient. -/
def piDiscrepancy (s t : ℝ) (q c : ℕ) :=
  |(primeCount (slice (cells s t) q c):ℝ) - primeCount (cells s t)/q.totient|
/-- Normalized interval supremum for a single residue. -/
def localRatio (ψ : ℝ → ℝ → ℕ → ℕ → ℝ) (X δ : ℝ) (q c : ℕ) :=
  intervalSup X fun s t => ψ s t q c / (X^(1-δ)+(t-s))
/-- Sum over moduli of the maximum over the permitted classes. -/
def maximal (ψ : ℝ → ℝ → ℕ → ℕ → ℝ) (X η δ : ℝ) :=
  ∑ q ∈ upto (level X η), ⨆ c : ℕ, if c ∈ Classes q (X^δ) then localRatio ψ X δ q c else 0
/-- Theorem 1.3. Simultaneous estimates for both errors with one height exponent. -/
theorem theorem_1_3 (hl : 0 < η) (hu : η < 1/19200) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      maximal psiDiscrepancy X η κ ≤ C/(Real.log X)^A ∧
      maximal piDiscrepancy X η κ ≤ C/(Real.log X)^A :=
  Collisions.Transfer.theorem_1_3 hl hu
/-- A power saving with the same exponent for height, short interval scale and saving. -/
theorem primes_power (hl : 0 < η) (hu : η < 1/19200) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      maximal psiDiscrepancy X η κ ≤ C*X^(-κ) ∧
      maximal piDiscrepancy X η κ ≤ C*X^(-κ) :=
  Collisions.Transfer.primes_power hl hu
/-- Real arithmetic functions with Dirichlet convolution. -/ abbrev Fn := ArithmeticFunction ℝ
/-- Constant one on positive integers. -/ abbrev ones : Fn := ArithmeticFunction.zeta
/-- The j-fold divisor function. -/ def divisor (k : ℕ) := ones^k
/-- Ordered factorizations of n into j factors. -/ def ordered (j n : ℕ) :=
  (Fintype.piFinset (fun _ : Fin j => n.divisors)).filter fun f => ∏ i, f i = n
/-- Indicator of d c less the average for gcd d. -/ def gcdDelta (q d c n : ℕ) : ℝ :=
  (if n ≡ d*c [MOD q] then 1 else 0) -
    (if n.gcd q = d then 1 else 0) / (q/d).totient
/-- Absolute error for one interval in a single gcd class. -/ def divError (j q d c : ℕ) (s t : ℝ) :=
  |∑ n ∈ cells s t, divisor j n * gcdDelta q d c n|
/-- Sum of the suprema for fixed q and d. -/ def gcdTotal (j : ℕ) (X U : ℝ) (q d : ℕ) :=
  ∑ c ∈ Classes (q/d) U, intervalSup X (divError j q d c)
/-- All classes of all gcds at all moduli up to the level. -/ def divisorTotal (j : ℕ) (X η ρ : ℝ) :=
  ∑ q ∈ upto (level X η), ∑ d ∈ q.divisors, gcdTotal j X (X^ρ) q d
/-- The coefficient is the number of ordered factorizations for every positive n. -/
theorem divisor_eq_card (hn : 0 < n) (j : ℕ) :
    divisor j n = ((ordered j n).card:ℝ) :=
  Collisions.Transfer.divisor_eq_card hn j
/-- Corollary 1.4. The supremum is inside all three sums. -/
theorem corollary_1_4 (hj : 0 < j) (hl : 0 < η) (hu : η < 1/19200) :
    ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ δ = 6*κ ∧ 0 < C ∧
      ∀ X : ℝ, 1 ≤ X → divisorTotal j X η κ ≤ C*X^(1-δ) :=
  Collisions.Transfer.corollary_1_4 hj hl hu
/-- The shifted divisor identity. Each offset divides the indicated power of d. -/
theorem local_identity (hj : 0 < j) (d : ℕ) (hd : 0 < d) :
    ∃ (ι : Type) (S : Finset ι) (b : ι → ℕ) (w : ι → ℂ),
      (S.card:ℝ) ≤ (d.divisors.card:ℝ)^(2*(j-1)) ∧
      (∀ i ∈ S, b i ∣ d^(j-1)) ∧ (∀ i ∈ S, ‖w i‖ ≤ 1) ∧
      ∀ m : ℕ, 0 < m → (divisor j (d*m):ℂ) =
        ∑ i ∈ S, w i * (if b i ∣ m then (divisor j (m/b i):ℂ) else 0) := by
  obtain ⟨ι,G,h⟩ := Collisions.Transfer.local_identity hj
  have he := h d hd
  exact ⟨ι,(G d).indices,(G d).offset,(G d).coeff,he.size,he.factors,he.weight,he.eval⟩
/-- Weight of a prime power other than a prime. -/
def residuePower (n : ℕ) := if n.Prime then (0:ℝ) else Λ n
/-- Sum of squared class sums over all residue classes at modulus q. -/
def energy (I : Finset ℕ) (u : ℕ → ℝ) (q : ℕ) :=
  ∑ n ∈ I, ∑ m ∈ I, if n ≡ m [MOD q] then u n*u m else 0
/-- Control of the contribution of higher prime powers even for unrestricted classes. -/
theorem power_second (he : 0 < ε) (hl : 0 ≤ η) :
    ∀ᶠ X : ℝ in atTop, ∑ q ∈ upto (level X η), √(energy (upto X) residuePower q) ≤
      X^(3/4+η+ε) := by
  let t := min (ε/3) (1/10^6)
  have ht : 0 < t := lt_min (div_pos he (by norm_num)) (by norm_num)
  filter_upwards [Collisions.Progressions.ambient_eventually ht (min_le_right ..)] with X hx
  exact (Collisions.Transfer.power_second hx hl).trans (hx.order
    (add_le_add le_rfl ((le_div_iff₀' (by norm_num : (0:ℝ) < 3)).mp (min_le_left ..))))
/-- Sum of the maximal prime count errors for a fixed signed numerator. -/
def fixed (X η : ℝ) (a : ℤ) :=
  ∑ q ∈ upto (level X η) with IsCoprime ((q:ℕ):ℤ) a,
    ⨆ y : Set.Icc (0:ℝ) X, piDiscrepancy 0 y q (a:ZMod q).val
/-- Fixed numerator from the abstract. The uniform estimate allows it to grow with X. -/
theorem signed_power (hl : 0 < η) (hu : η < 1/19200) :
    ∃ γ σ : ℝ, 0 < γ ∧ 0 < σ ∧ ∀ᶠ X : ℝ in atTop,
      ∀ a : ℤ, a ≠ 0 → (a.natAbs:ℝ) ≤ X^γ → fixed X η a ≤ X^(1-σ) :=
  Collisions.Transfer.signed_power hl hu
/-- In particular, arbitrary logarithmic saving for each fixed numerator. -/
theorem fixed_prime {a : ℤ} {B : ℝ} (hl : 0 < η) (hu : η < 1/19200) (ha : a ≠ 0) :
    ∀ᶠ X : ℝ in atTop, fixed X η a ≤ X / (Real.log X)^B :=
  Collisions.Transfer.fixed_prime hl hu ha
/-- A common exceptional set for all classes and all long intervals. -/
def Exceptional (X η κ : ℝ) :=
  ∃ S : Finset ℕ, S ⊆ upto (level X η) ∧
    (∑ q ∈ S, 1/(q.totient:ℝ)) ≤ X^(-κ) ∧ (S.card:ℝ) ≤ level X η * X^(-κ) ∧
    ∀ q ∈ upto (level X η), q ∉ S → ∀ c ∈ Classes q (X^κ),
      ∀ s t : ℝ, 0 ≤ s → t ≤ X → X^(1-κ) ≤ t-s →
        (t-s)/(2*q.totient) ≤ primeCount (slice (cells s t) q c)*Real.log X ∧
        ∃ n ∈ slice (cells s t) q c, n.Prime
/-- Almost all moduli simultaneously for every permitted class and every long interval. -/
theorem almost_all (hl : 0 < η) (hu : η < 1/19200) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℝ in atTop, Exceptional X η κ :=
  Collisions.Transfer.almost_all hl hu
end Distribution

/-! ## 2–3. Recurrence, square fibres and two-edge paths -/
namespace Labels
/-- Lemma 2.1. A reduced rational approximation to the quadratic coefficient. -/
theorem lemma_2_1 {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ (M δ w α ν ζ : ℝ) (s : Finset ℤ), M ≤ X →
      0 < δ → δ ≤ 1 → X^η ≤ δ^2*M → X^η*w ≤ δ^2 → δ*M ≤ s.card →
      (∀ i ∈ s, 1 ≤ (i:ℝ) ∧ (i:ℝ) ≤ 4*M) →
      (∀ i ∈ s, Near (α*(i:ℝ)^2+ν*i+ζ) w) →
      ∃ (q : ℕ) (p : ℤ), 0 < q ∧ IsCoprime (q:ℤ) p ∧
        (q:ℝ) ≤ X^ε/δ^2 ∧ M^2*|q*α-p| ≤ X^ε*w/δ^2 :=
  Collisions.Recurrence.lemma_2_1 hη hε
/-- Half of each exponent rounded upwards. -/
def half (q : ℕ) := Finsupp.mapRange (fun k : ℕ => (k+1)/2) rfl q.factorization
/-- Least positive integer whose square is divisible by q. -/
def step (q : ℕ) : ℕ := (half q).prod (· ^ ·)
/-- Residues whose quadratic phase falls in the given arc. -/ def hits (q : ℕ) (a t : ℤ) (b U : ℝ) :=
  (Ico 0 (q:ℤ)).filter fun x : ℤ =>
    ∃ k : ℤ, (a*x*((x:ℝ)-t)/q-k) ∈ Set.Icc b (b+U)
/-- Lemma 2.2. Arc counts and concentration of each exact fibre. -/
theorem lemma_2_2 (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ C*X →
      ∀ a t : ℤ, IsCoprime (q:ℤ) a →
        (∀ b U : ℝ, 0 ≤ U →
          ((hits q a t b U).card:ℝ) ≤ 8*X^ε*(q*U+Real.sqrt q)) ∧
        Real.sqrt q ≤ step q ∧
        ∀ (c : ℤ) (s : Finset ℤ), (∀ x ∈ s, (q:ℤ) ∣ a*x*(x-t)-c) →
          ((s.image fun x => x%(step q:ℤ)).card:ℝ) ≤ X^ε :=
  Collisions.Fibre.lemma_2_2 C he
/-- Edge difference. -/ def diff (e : Edge) : ℤ := e.2-e.1
/-- Equality of rational classes. -/ def modOne (x y : ℚ) : Prop := ∃ i : ℤ, x-y=i
/-- Neighbours of s. -/ def column (E : Finset Edge) (s : ℤ) := (E.filter fun e => e.2 = s).image Prod.fst
/-- Distance to the next larger element, zero at the end. -/ def gap (S : Finset ℤ) (r : ℤ) : ℤ :=
  if h : (S.filter (r < ·)).Nonempty then (S.filter (r < ·)).min' h - r else 0
/-- The left vertex and the consecutive gap. -/
def key (E : Finset Edge) (e : Edge) : Edge := (e.1,gap (column E e.2) e.1)
/-- Rational data and the two approximation budgets on one edge. -/
structure Mark (M N A B b : ℝ) (f g : ℤ → ℝ) (e : Edge) (u x : ℚ) : Prop where
  product : modOne ((diff e:ℚ)*x) u
  den : (x.den:ℝ) ≤ A
  budget : (x.den:ℝ)*(1+N*|b-u|) ≤ B
  lift : |g e.2-f e.1-x-(b-u)/diff e| ≤ 4/(M*N)
/-- A large subgraph with common bounds and one rational per key. -/
structure Selection (M N R A B C b : ℝ) (f g : ℤ → ℝ)
    (E F : Finset Edge) (u x : Edge → ℚ) : Prop where
  subset : F ⊆ E
  many : M^2/(2*R) ≤ F.card
  positive : 1 ≤ A
  order : A ≤ B
  consecutive : ∀ e ∈ F, 0 < (key E e).2 ∧ ((key E e).2:ℝ) ≤ 100000*R ∧
    (e.1+(key E e).2,e.2) ∈ E
  mark : ∀ e ∈ F, Mark M N A B b f g e (u (key E e)) (x e)
  close : ∀ e ∈ F, |g e.2-f e.1-x e| ≤ B/(4*(x e).den*(M*N))
  common : M ≤ R^9 → ∃ v : ℚ, (v.den:ℝ) ≤ C ∧ ∀ e ∈ F, u (key E e) = v
/-- Lemma 2.3. Selection with an additional common value in the small range. -/
theorem lemma_2_3 (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N ρ b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge),
      X = M*N → 1 ≤ M → M ≤ N → 0 < ρ → ρ ≤ 1 → Dense X M ε ρ →
      Geometry M E → ρ*M^2 ≤ E.card → TestEdges N b f g E →
      ∃ (A B : ℝ) (F : Finset Edge) (u x : Edge → ℚ),
        A ≤ X^δ*(1/ρ)^5 ∧ B ≤ X^δ*(1/ρ)^6 ∧
        Selection M N (1/ρ) A B (X^δ*(1/ρ)^4) b f g E F u x := by
  filter_upwards [Collisions.Graph.lemma_2_3 he hd] with X h M N ρ b f g E hx hm hn hr hu hρ hG hE ht
  obtain ⟨A,B,F,u,x,a,b',w⟩ := h M N ρ b f g E hx hm hn hr hu hρ
    ⟨hG.left,hG.right,hG.size⟩ hE ht
  refine ⟨A,B,F,u,x,a,b',w.subset,w.many,w.positive,w.order,w.consecutive,?_,w.close,w.common⟩
  intro e he'
  have r := w.mark e he'
  exact ⟨r.product,r.den,r.budget,r.lift⟩
/-- Left degree. -/ def deg (E : Finset Edge) (r : ℤ) := ((E.filter fun e => e.1 = r).card:ℝ)
/-- Sum of the squared left degrees. -/
def moment (M : ℝ) (E : Finset Edge) := ∑ r ∈ axis (4*M), (deg E r)^2
/-- Error terms for the path count. -/ def pathError (M A B : ℝ) (p d : ℕ) :=
  A^2/((d:ℝ)^2*p) + Real.sqrt d/M + B*A^3/((d:ℝ)^2*Real.sqrt d*p*M)
/-- Lemma 3.1. Two bounds from a common rational mark. -/
theorem lemma_3_1 {δ C : ℝ} (hδ : 0 < δ) (hc : 1 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N A B b : ℝ) (p : ℕ) (f g : ℤ → ℝ) (S : Finset ℤ)
      (E : Finset Edge) (i : ℚ) (x : Edge → ℚ), X = M*N → 1 ≤ M → 1 ≤ N →
      1 ≤ A → A ≤ X → 1 ≤ B → 32*B < X → Comparable X C p → Geometry M E →
      Box M S → Grid S p g → (∀ e ∈ E, e.2 ∈ S) →
      (∀ e ∈ E, Mark M N A B b f g e i (x e)) →
      moment M E/M^3 ≤ X^δ*(((equalPairs S g).card:ℝ)/M^2+pathError M A B p i.den) ∧
      (A ≤ M → moment M E/M^3 ≤ X^δ*(1/(i.den:ℝ)+pathError M A B p i.den)) := by
  filter_upwards [Collisions.Pairs.lemma_3_1 hδ hc] with X h M N A B b p f g S E i x
    hx hm hn ha au hb bu hp hG hS hGrid hE ht
  refine h M N A B b p f g S E i x hx hm hn ha au hb bu hp ⟨hG.left,hG.right,hG.size⟩
    ⟨hS.scale,hS.loc⟩ hGrid hE ?_
  intro e he
  have r := ht e he
  exact ⟨r.product,r.den,r.budget,r.lift⟩
end Labels

/-! ## 4. A mixed cube with one convolution input -/
/-- The real phase exp(2πiu). -/ def additive (u : ℝ) : ℂ := Complex.exp (u * (2 * Real.pi * Complex.I))
/-- Integers in (M,2M]. -/ def dyad (M : ℝ) := Ioc ⌊M⌋ ⌊2*M⌋
/-- Standard additive character for positive q. -/
def ch (q : ℕ) (u : ZMod q) : ℂ := if h : q = 0 then 1 else @ZMod.stdAddChar q ⟨h⟩ u
/-- Units in the standard residue system. -/ def units (d : ℕ) := (range d).filter fun v => v.Coprime d
/-- Complex Dirichlet characters. -/ abbrev DC (q : ℕ) := DirichletCharacter ℂ q
namespace Cubes
variable {H : Type*} [AddCommGroup H] [Fintype H] {p : ℕ} [NeZero p]
/-- Product with the conjugate translate. -/ def multiplicativeDerivative (f : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (f (x + h))
/-- Recursive normalized cube product. -/
def gowersMoment : ℕ → (H → ℂ) → ℂ
  | 0, f => 𝔼 x, f x
  | j + 1, f => 𝔼 h, gowersMoment j (multiplicativeDerivative f h)
/-- The real root of order 2ʲ of the cube moment. -/
def gowersNorm (j : ℕ) (f : H → ℂ) : ℝ :=
  (gowersMoment j f).re ^ (((2 ^ j : ℕ) : ℝ)⁻¹)
/-- Product with the conjugate translate of a second function. -/
def crossDerivative (f g : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (g (x + h))
/-- Cube with one input per vertex, conjugated at odd vertices. -/
def mixedGowersMoment : (j : ℕ) → ((Fin j → Bool) → H → ℂ) → ℂ
  | 0, F => 𝔼 x, F default x
  | j + 1, F => 𝔼 h, mixedGowersMoment j
      (fun ω ↦ crossDerivative (F (Fin.cons false ω)) (F (Fin.cons true ω)) h)
/-- Replace the input at the origin by B. -/ def initial (j : ℕ) (B F : ZMod p → ℂ) (ω : Fin j → Bool) :=
  if ω = fun _ => false then B else F
/-- Mixed moment with this replacement. -/ def insertAt (j : ℕ) (B F : ZMod p → ℂ) :=
  mixedGowersMoment j (initial j B F)
/-- Product convolution reduced modulo p. -/
def convolution (p : ℕ) (M N : ℝ) (a b : ℤ → ℂ) (x : ZMod p) :=
  ∑ m ∈ dyad M, ∑ n ∈ dyad N, if (m:ZMod p)*n = x then a m*b n else 0
/-- Normalized fourth moment bound. -/ def Fourth (F : ZMod p → ℂ) (B : ℝ) := (𝔼 x, ‖F x‖^4) ≤ B^4
/-- Cutoff for the gain. -/ def sigmaStar (γ : ℝ) := min (γ/8) (1/40)
/-- Proposition 4.2. The normalized estimate on cyclic groups. -/
theorem proposition_4_2 (hs : 0 < σ) (hσ : σ < sigmaStar γ) (hu : 5*σ < 4*u)
    (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N : ℝ) (p : ℕ) [NeZero p] (a b : ℤ → ℂ) (F : ZMod p → ℂ),
      X = M*N → X^γ ≤ M → M ≤ N → 4000*X ≤ p → (p:ℝ) ≤ 8000*X →
      (∀ i ∈ dyad M, ‖a i‖ ≤ 1) → (∀ j ∈ dyad N, ‖b j‖ ≤ 1) →
      Fourth F 1 → gowersNorm 2 F ≤ X^(-u) →
      ‖insertAt 3 (convolution p M N a b) F‖ ≤ X^(ε-σ/2)*gowersNorm 3 F^4 :=
  Collisions.Cube.proposition_4_2 hs hσ hu he
end Cubes
open Cubes

/-! ## 4–5. The three models on a cyclic group -/
namespace Models
variable {W Ψ : ℝ → ℂ} {p d : ℕ} [NeZero p] {ι : Type*}
/-- Support, smoothness and normalization of the two test functions. -/
structure Tests (W Ψ : ℝ → ℂ) : Prop where
  compact : HasCompactSupport W
  smooth : ContDiff ℝ (⊤ : ℕ∞) W
  center : W 0 = 1
  support : ∀ t, W t ≠ 0 → |t| ≤ 1
  compact_cut : HasCompactSupport Ψ
  smooth_cut : ContDiff ℝ 1 Ψ
  range : ∀ t, Ψ t ≠ 0 → t ∈ Set.Icc (1/2:ℝ) 5
  plateau : ∀ t ∈ Set.Icc (1:ℝ) 4, Ψ t = 1
/-- The real cutoff is one near the origin. -/ def plateau (W : ℝ → ℂ) := ∀ t : ℝ, |t| ≤ 1/4 → W t = 1
/-- Window hypotheses for both models. -/
structure Windows (W Ψ : ℝ → ℂ) : Prop extends Tests W Ψ where
  flat : Models.plateau W
  smooth_all : ContDiff ℝ (⊤ : ℕ∞) Ψ
/-- Admissible auxiliary cutoff and convolution data. -/
structure Ranges (p : ℕ) (X B U V : ℝ) (a b : ℤ → ℂ) : Prop where
  size : 1 ≤ B
  sixth : B^6 ≤ X
  short : B ≤ U
  order : U ≤ V
  prod : U*V = X
  lo : 4000*X ≤ p
  hi : (p:ℝ) ≤ 8000*X
  left : ∀ i ∈ dyad U, ‖a i‖ ≤ 1
  right : ∀ j ∈ dyad V, ‖b j‖ ≤ 1
/-- Finite weighted sequence with repeated locations allowed. -/
structure Series (ι : Type*) where
  support : Finset ι
  place : ι → ℕ
  amount : ι → ℂ
/-- Terms of the convolution before grouping. -/ def input (U V : ℝ) (a b : ℤ → ℂ) : Series (ℤ × ℤ) where
  support := dyad U ×ˢ dyad V
  place u := u.1.toNat*u.2.toNat
  amount u := a u.1 * b u.2
/-- Ramanujan sum at z minus w. -/ def ramanujan (q z w : ℕ) : ℂ :=
  ∑ i ∈ units q,
    ch q ((z*i:ℕ):ZMod q) * conj (ch q ((w*i:ℕ):ZMod q))
/-- Sum over denominators up to R. -/ def kernel (R z w : ℕ) := ∑ q ∈ Icc 1 R, ramanujan q z w
/-- Closed symmetric interval of radius T. -/ def window (T : ℝ) := Set.Icc (-T) T
/-- Fourier integral of the dilated cutoff. -/ def arch (T : ℝ) (W : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t in window T, W (t/T) * additive (t*u)
/-- Model with a common real cutoff. -/
def smooth (S : Series ι) (R : ℕ) (X T : ℝ) (W Ψ : ℝ → ℂ) (z : ℕ) :=
  Ψ (z/X) * ∑ i ∈ S.support, S.amount i / (S.place i:ℂ) * kernel R z (S.place i) *
    arch T W (log z - log (S.place i))
/-- The original model on the cyclic group. -/
def original (p : ℕ) (X Z U V : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) (z : ZMod p) :=
  smooth (input U V a b) ⌊Z⌋₊ X (100*Z) W Ψ z.val
/-- Real cutoff depending on the denominator. -/ def length (B : ℝ) (k : ℕ) := 100*B/k
/-- Model with a variable real cutoff. -/
def model (Y : Series ι) (R : ℕ) (X : ℝ) (L : ℕ → ℝ) (W Ψ : ℝ → ℂ) (z : ℕ) :=
  Ψ (z/X) * ∑ i ∈ Y.support, Y.amount i / (Y.place i:ℂ) *
    ∑ k ∈ Icc 1 R, ramanujan k z (Y.place i) *
      arch (L k) W (log z - log (Y.place i))
/-- The auxiliary model on the cyclic group. -/
def auxiliary (p : ℕ) (X B U V : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) (z : ZMod p) :=
  model (input U V a b) ⌊B⌋₊ X (length B) W Ψ z.val
/-- Unnormalized transform at an arbitrary real frequency. -/ def circle (F : ZMod p → ℂ) (ξ : ℝ) :=
  ∑ x, F x * additive (-ξ*x.val)
private theorem Windows.toArc (w : Windows W Ψ) : Collisions.Arc.Windows W Ψ :=
  ⟨⟨w.compact,w.smooth,w.center,w.support,w.compact_cut,w.smooth_cut,w.range,w.plateau⟩,
    w.flat,w.smooth_all⟩

omit [NeZero p] in
private theorem Ranges.toArc {X B U V : ℝ} {a b : ℤ → ℂ} (h : Ranges p X B U V a b) :
    Collisions.Arc.Ranges p X B U V a b :=
  ⟨h.size,h.sixth,h.short,h.order,h.prod,h.lo,h.hi,h.left,h.right⟩
/-- Lemma 5.2. Uniform Fourier estimate and normalized quadratic uniformity. -/
theorem lemma_5_2 (hw : Windows W Ψ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (B U V : ℝ) (a b : ℤ → ℂ),
      Ranges p X B U V a b →
      let F := convolution p U V a b - auxiliary p X B U V a b W Ψ
      (∀ ξ : ℝ, ‖circle F ξ‖ ≤ X^ε*X/√B) ∧ gowersNorm 2 F ≤ X^ε/B^(1/4:ℝ) := by
  filter_upwards [Collisions.Arc.lemma_5_2 hw.toArc he] with X h p _ B U V a b hr
  exact h p B U V a b hr.toArc
end Models

/-! ## 5.1. Primitive characters, mass and fourth moment -/
namespace Models
variable {W Ψ : ℝ → ℂ} {d r : ℕ} {ι : Type*}
/-- Primitive characters of conductor d. -/
def primitive (d : ℕ) : Finset (DC d) :=
  letI : Fintype (DC d) := @DirichletCharacter.fintype ℂ Complex.commRing Field.isDomain d
  univ.filter DirichletCharacter.IsPrimitive
/-- Normalized sum at the induced level. We index the paper's character by its inverse. -/
def profile (r : ℕ) (χ : DC d) (n : ℕ) : ℂ :=
  let ψ := (DirichletCharacter.changeLevel (show d ∣ r*d from dvd_mul_left _ _) χ)⁻¹
  (∑ h ∈ range (r*d), ch (r*d) ((n*h:ℕ):ZMod (r*d)) * ψ h) / (√((r*d:ℕ):ℝ):ℂ)
/-- Coefficient at level rd and frequency t with real cutoff T. -/
def weight (Y : Series ι) (W : ℝ → ℂ) (T : ℝ) (r : ℕ) (χ : DC d) (t : ℝ) :=
  W (t/T)*(((r*d:ℕ):ℂ)/(r*d).totient)*∑ i ∈ Y.support, Y.amount i/(Y.place i:ℂ) *
    conj (profile r χ (Y.place i))*additive (-(t*log (Y.place i)))
/-- Absolute coefficient mass before the factor √r. -/
def mass (Y : Series ι) (W : ℝ → ℂ) (T H : ℝ) (r d : ℕ) :=
  ∑ χ ∈ primitive d, ∫ t in window H, ‖weight Y W T r χ t‖
/-- Weighted mass with the denominator-dependent cutoff. -/
def price (Y : Series ι) (W : ℝ → ℂ) (B : ℝ) (r d : ℕ) :=
  let T := length B (r*d)
  √(r:ℝ) * mass Y W T T r d
/-- Three bounds including unrestricted dilations on the smaller frequency interval. -/
def Assertions (p : ℕ) [NeZero p] (X B U V ε : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) :=
  (∀ r ∈ Icc 1 ⌊B⌋₊,
    (∑ d ∈ Icc 1 ⌊B/r⌋₊, price (input U V a b) W B r d ^ 2) ≤ X^ε) ∧
  (𝔼 x, ‖auxiliary p X B U V a b W Ψ x‖^4) ≤ X^ε ∧
  (∀ Z : ℝ, 1 ≤ Z → Z ≤ B → Z^3 ≤ U → ∀ r ∈ Icc 1 ⌊Z⌋₊, ∀ τ : ℕ → ℝ,
    (∑ d ∈ Icc 1 ⌊Z/r⌋₊, mass (input U V a b) W (τ d) (100*Z) r d) ≤ X^ε/√(r:ℝ))
private theorem weight_eq (hr : 0 < r) (Y : Series ι) (W : ℝ → ℂ) (T : ℝ)
    (f : Complements.Mellin.Frequency) :
    weight Y W T r f.character =
      Collisions.Mass.weight ⟨Y.support,Y.place,Y.amount⟩ W T (r,f) :=
  funext fun t => (Collisions.Mass.weight_eq (s := (r,f)) hr
    ⟨Y.support,Y.place,Y.amount⟩ W T t).symm

private theorem mass_eq (hr : 0 < r) (hd : 0 < d) (Y : Series ι) (W : ℝ → ℂ) (T H : ℝ) :
    mass Y W T H r d = ∑ f ∈ Complements.Model.group d,
      ∫ t in window H, ‖Collisions.Mass.weight ⟨Y.support,Y.place,Y.amount⟩ W T (r,f) t‖ := by
  rw [mass,← sum_attach,Complements.Model.sum_group hd]
  refine sum_congr rfl fun i _ => ?_
  have h := weight_eq hr Y W T ⟨d,⟨hd.ne'⟩,i.val,(PrimeVariance.mem_primitive _).mp i.property⟩
  exact congrArg (fun g : ℝ → ℂ => ∫ t in window H, ‖g t‖) h
/-- Lemma 5.1. The mass, fourth moment and low-frequency estimates. -/
theorem lemma_5_1 (hw : Windows W Ψ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (B U V : ℝ) (a b : ℤ → ℂ),
      Ranges p X B U V a b → Assertions p X B U V ε a b W Ψ := by
  filter_upwards [Collisions.Mass.lemma_5_1 hw.toArc he] with X h p _ B U V a b hr
  obtain ⟨hm,h4,hl⟩ := h p B U V a b hr.toArc
  refine ⟨fun r hR => le_trans ?_ (hm r hR),h4,fun Z hZ hB hU r hR τ => ?_⟩
  · refine le_of_eq (sum_congr rfl fun d hd => ?_)
    dsimp only [price]
    rw [mass_eq (mem_Icc.mp hR).1 (mem_Icc.mp hd).1]
    rfl
  · refine le_trans (le_of_eq (sum_congr rfl fun d hd => ?_)) (hl Z hZ hB hU r hR τ)
    exact mass_eq (mem_Icc.mp hR).1 (mem_Icc.mp hd).1 _ _ _ _
end Models

/-! ## 5.3 and 4.1. Product cutoff and matching lower bound -/
namespace Models
variable {W Ψ : ℝ → ℂ} {p : ℕ} [NeZero p]
/-- The joint cutoff on conductor, multiplicity and frequency. -/
def keep (Z : ℝ) (r d : ℕ) := {t : ℝ | (r:ℝ)^2*d*(1+|t|) ≤ Z}
/-- Smooth cutoff times a real phase. -/ def archTerm (p : ℕ) (X : ℝ) (Ψ : ℝ → ℂ) (t : ℝ) (z : ZMod p) :=
  Ψ (z.val/X) * additive (t * log z.val)
/-- The short model with the real weight identically one on the retained range. -/
def short (p : ℕ) (X Z U V : ℝ) (a b : ℤ → ℂ) (Ψ : ℝ → ℂ) (z : ZMod p) :=
  ∑ r ∈ Icc 1 ⌊Z⌋₊, ∑ d ∈ Icc 1 ⌊Z/r⌋₊, ∑ χ ∈ primitive d,
    ∫ t in keep Z r d, weight (input U V a b) (fun _ => 1) 1 r χ t *
      (profile r χ z.val * archTerm p X Ψ t z)
/-- Eighth root of the cutoff parameter. -/ def eighth (Z : ℝ) := Z^(1/8:ℝ)
/-- Additive character of frequency ξ. -/ def wave (ξ x : ZMod p) : ℂ := ZMod.stdAddChar (x*ξ)
/-- Normalized Fourier transform. -/ def ft (V : ZMod p → ℂ) (ξ : ZMod p) := 𝔼 x, V x * star (wave ξ x)
/-- Additive Fourier mass. -/ def cost (V : ZMod p → ℂ) := ∑ x, ‖ft V x‖
/-- Combined tail bound and Fourier mass for the short model. -/
def LowBounds (p : ℕ) [NeZero p] (X B Z U V ε : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) :=
  gowersNorm 3 (auxiliary p X B U V a b W Ψ - short p X Z U V a b Ψ) +
    gowersNorm 3 (auxiliary p X B U V a b W Ψ - original p X Z U V a b W Ψ) ≤
      X^ε/eighth Z ∧
  cost (short p X Z U V a b Ψ) ≤ X^ε*√Z
/-- Pointwise bounds on the two sequences. -/ def Inputs (U V : ℝ) (a b : ℤ → ℂ) :=
  (∀ i ∈ dyad U, ‖a i‖ ≤ 1) ∧ (∀ j ∈ dyad V, ‖b j‖ ≤ 1)
/-- Range of scales and cyclic group orders. -/
structure Room (p : ℕ) (X U V γ : ℝ) : Prop where
  size : 1 ≤ X
  pos : 0 < γ
  left : X^γ ≤ U
  order : U ≤ V
  prod : U*V = X
  lo : 4000*X ≤ p
  hi : (p:ℝ) ≤ 8000*X
/-- Upper bounds for all admissible inputs. -/
def UpperAt (p : ℕ) [NeZero p] (X Z U V ε : ℝ) (W Ψ : ℝ → ℂ) :=
  ∀ a b, Inputs U V a b →
    gowersNorm 3 (convolution p U V a b - original p X Z U V a b W Ψ) ≤ X^ε/eighth Z ∧
    gowersNorm 3 (convolution p U V a b - short p X Z U V a b Ψ) ≤ X^ε/eighth Z ∧
    cost (short p X Z U V a b Ψ) ≤ X^ε*√Z
/-- Lower bounds attained simultaneously by one choice of inputs. -/
def LowerAt (p : ℕ) [NeZero p] (X Z U V : ℝ) (W Ψ : ℝ → ℂ) :=
  ∃ a b, Inputs U V a b ∧
    (1/512000)/eighth Z ≤ gowersNorm 3 (convolution p U V a b - original p X Z U V a b W Ψ) ∧
    (1/512000)/eighth Z ≤ gowersNorm 3 (convolution p U V a b - short p X Z U V a b Ψ)
private theorem short_eq (p : ℕ) (X Z U V : ℝ) (a b : ℤ → ℂ) (Ψ : ℝ → ℂ) :
    short p X Z U V a b Ψ = Collisions.Mass.short p X Z U V a b Ψ := by
  funext z
  refine sum_congr rfl fun r hr => sum_congr rfl fun d hd => ?_
  unfold Collisions.Mass.component
  have hd' : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_attach,Complements.Model.sum_group hd']
  refine sum_congr rfl fun i _ => ?_
  have h := weight_eq (mem_Icc.mp hr).1 (input U V a b) (fun _ => 1) 1
    ⟨d,⟨hd'.ne'⟩,i.val,(PrimeVariance.mem_primitive _).mp i.property⟩
  exact congrArg (fun g : ℝ → ℂ => ∫ t in keep Z r d, g t *
    (profile r i.val z.val * archTerm p X Ψ t z)) h
/-- Lemma 5.3. Additive estimate for both tails and Fourier mass. -/
theorem lemma_5_3 (hw : Windows W Ψ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (B Z U V : ℝ) (a b : ℤ → ℂ),
      Ranges p X B U V a b → 1 ≤ Z → Z^2 ≤ B → Z^3 ≤ U →
      LowBounds p X B Z U V ε a b W Ψ := by
  filter_upwards [Collisions.Mass.lemma_5_3 hw.toArc he] with X h p _ B Z U V a b hr hZ hB hU
  unfold LowBounds
  rw [short_eq]
  exact h p B Z U V a b hr.toArc hZ hB hU
/-- Theorem 4.1. Both models have order Z to the power −1/8 on cyclic groups. -/
theorem theorem_4_1 (hw : Windows W Ψ) (hg : 0 < γ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (U V Z : ℝ),
      Room p X U V γ → 1 ≤ Z → Z ≤ X^sigmaStar γ →
      UpperAt p X Z U V ε W Ψ ∧ LowerAt p X Z U V W Ψ := by
  filter_upwards [Collisions.ModelBound.theorem_4_1 hw.toArc hg he] with X h p _ U V Z r hZ hU
  obtain ⟨hi,a,b,hab,hl,hs⟩ := h p U V Z
    ⟨r.size,r.pos,r.left,r.order,r.prod,r.lo,r.hi⟩ hZ hU
  refine ⟨fun a b ha => ?_,a,b,hab,hl,?_⟩
  · rw [short_eq]
    exact hi a b ha
  · rw [short_eq]
    exact hs
end Models

/-! ## 6. Projection and bilinear estimate -/
variable {q : ℕ}
/-- Natural numbers in (X,2X]. -/ def box (X : ℝ) : Finset ℕ := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
/-- Character product at c and n. -/ def zeta (c n : ℕ) (χ : DC q) := conj (χ c) * χ n
/-- Congruence indicator minus the contribution from conductors up to F. -/
def chiDelta (F : ℝ) (q c t : ℕ) : ℂ :=
  letI : Fintype (DC q) := @DirichletCharacter.fintype ℂ Complex.commRing Field.isDomain q
  (if (t:ZMod q) = c then 1 else 0) -
    (q.totient:ℂ)⁻¹ * ∑ χ : DC q with (χ.conductor:ℝ) ≤ F, zeta c t χ
/-- Divisor count. -/ def tau (q : ℕ) := (q.divisors.card:ℝ)
/-- Bound by a fixed power of the divisor count in one dyad. -/
def Mild (C : ℝ) (k : ℕ) (U : ℝ) (u : ℕ → ℂ) : Prop :=
  ∀ i ∈ box U, ‖u i‖ ≤ C*tau i^k
namespace Bilinear
/-- Upper margin for M and Q. -/ def radius (ρ : ℝ) : ℝ := ρ/4800
/-- Lower margin for Q. -/ def below (ρ : ℝ) : ℝ := (1-2*ρ)/460800
/-- Exponent of §6. -/ def beta (ρ : ℝ) : ℝ := (1-2*ρ)/300000
/-- Larger saving in the raw sum. -/ def improved (ρ : ℝ) : ℝ := (1-2*ρ)/240000
/-- Size conditions with a single comparison constant B. -/
structure Sizes (ρ Y B M N Q : ℝ) : Prop where
  constant : 1 ≤ B
  m : 0 < M
  n : 0 < N
  q : 0 < Q
  lo : Y^2 ≤ B*(M*N)
  hi : M*N ≤ B*Y^2
  mlo : Y ≤ B*M
  mhi : M ≤ B*Y^(1+radius ρ)
  qlo : Y^(1-below ρ) ≤ Q
  qhi : Q ≤ B*Y^(1+radius ρ)
/-- Signed nonzero numerator in the allowed range. -/
def Target (B M N : ℝ) (a : ℤ) := a ≠ 0 ∧ |(a:ℝ)| ≤ B*(M*N)
/-- Standard representative of a. -/ def target (a : ℤ) (q : ℕ) := (a:ZMod q).val
/-- Conductor cutoff of Theorem 6.1. -/ def low (M : ℝ) := M^(1/2400:ℝ)
/-- Trilinear discrepancy with product in the interval. -/
def restricted (q : ℕ) (a : ℤ) (W U V N : ℝ) (u v G : ℕ → ℂ) (I : ℕ × ℕ) :=
  ∑ n ∈ box N, G n * ∑ i ∈ box U, ∑ j ∈ box V,
    (if i*j*n ∈ Ioc I.1 I.2 then (1:ℂ) else 0) *
      (u i * v j * chiDelta W q (target a q) (i*j*n))
/-- Supremum over all product intervals. -/ def maximum (q : ℕ) (a : ℤ) (W U V N : ℝ) (u v G : ℕ → ℂ) :=
  ⨆ I : ℕ × ℕ, ‖restricted q a W U V N u v G I‖
/-- Raw bilinear sum for one modulus. -/ def response (M N : ℝ) (a : ℤ) (F ξ : ℤ → ℂ) (q : ℤ) :=
  ∑ n ∈ dyad N, ∑ m ∈ dyad M with q ∣ m*n-a, F m * ξ n
/-- Sum of absolute values over coprime moduli. -/ def raw (M N Q : ℝ) (a : ℤ) (F ξ : ℤ → ℂ) :=
  ∑ q ∈ dyad Q with IsCoprime q a, ‖response M N a F ξ q‖
private theorem Sizes.toSizes {Y B M N Q : ℝ} (h : Sizes ρ Y B M N Q) :
    Collisions.Bilinear.Sizes ρ Y B M N Q :=
  ⟨h.constant,h.m,h.n,h.q,h.lo,h.hi,h.mlo,h.mhi,h.qlo,h.qhi⟩
/-- Theorem 6.1. A list of signed numerators and varying intervals. -/
theorem theorem_6_1 (hp : 0 < ρ) (hr : ρ < 1/2) (B : ℝ) (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {U V M N Q : ℝ} {S : Finset ℤ} {u v G : ℕ → ℂ},
      Sizes ρ Y B M N Q → U*V = M → M^(2/15:ℝ) ≤ U → M^(2/15:ℝ) ≤ V →
      Mild B k U u → Mild B k V v → Mild B k N G →
      (S.card:ℝ) ≤ Y^(beta ρ/2) → (∀ a ∈ S, Target B M N a) →
      ∑ q ∈ box Q, ∑ a ∈ S with IsCoprime (q:ℤ) a, maximum q a (low M) U V N u v G ≤
        Y^(2-beta ρ/2) := by
  filter_upwards [Collisions.Projection.theorem_6_1 hp hr B k] with Y h U V M N Q S u v G hs
  exact @h U V M N Q S u v G hs.toSizes
/-- Reduced class indicator minus the coprime average. -/
def delta (q c t : ℕ) : ℂ :=
  (if (t:ZMod q) = c then 1 else 0) - (if t.Coprime q then (q.totient:ℂ)⁻¹ else 0)
/-- Interval Siegel–Walfisz condition with an additional independent coprimality test. -/
def Bias (U : ℝ) (b j : ℕ) (C : ℝ) (u : ℕ → ℂ) : Prop :=
  ∀ I : Finset ℕ, I ⊆ box U → (∀ i ∈ I, ∀ n ∈ I, ∀ k, i ≤ k → k ≤ n → k ∈ I) →
    ∀ r : ℕ, 0 < r → ∀ d : ℕ, 0 < d → ∀ c : ℕ, c.Coprime d →
      ‖∑ i ∈ I with i.Coprime r, u i * delta d c i‖ ≤ U*tau r^b*(C/(log U)^j)
/-- One of the three factors satisfies the condition on its own scale. -/
def OnOne (U V N : ℝ) (u v G : ℕ → ℂ) (b j : ℕ) (C : ℝ) :=
  Bias U b j C u ∨ Bias V b j C v ∨ Bias N b j C G
/-- The discrepancy after restoring the coprime average. -/
def restored (q : ℕ) (a : ℤ) (U V N : ℝ) (u v G : ℕ → ℂ) (I : ℕ × ℕ) :=
  ∑ n ∈ box N, G n * ∑ i ∈ box U, ∑ j ∈ box V,
    (if i*j*n ∈ Ioc I.1 I.2 then (1:ℂ) else 0) *
      (u i * v j * delta q (target a q) (i*j*n))
/-- The residue and both endpoints can depend on the modulus. -/
def joint (q : ℕ) (S : Finset ℤ) (U V N : ℝ) (u v G : ℕ → ℂ) :=
  ⨆ x : ℤ × ℕ × ℕ, if x.1 ∈ S ∧ IsCoprime (q:ℤ) x.1 then
    ‖restored q x.1 U V N u v G x.2‖ else 0
private theorem OnOne.convert {U V N C : ℝ} {u v G : ℕ → ℂ} {b j : ℕ}
    (h : OnOne U V N u v G b j C) : Complements.Central.OnOne U V N u v G b j C := by
  rcases h with h|h|h
  · exact .inl (fun I hi => h I hi.sub hi.between)
  · exact .inr (.inl (fun I hi => h I hi.sub hi.between))
  · exact .inr (.inr (fun I hi => h I hi.sub hi.between))
/-- The correction for nonprincipal characters is uniform in all signed representatives.
A single error per modulus works for all product intervals. -/
theorem projection_cost (A : ℝ) (k b : ℕ) :
    ∃ j : ℕ, 0 < j ∧ ∀ B C : ℝ, 1 ≤ B → 1 ≤ C →
      ∀ᶠ Y : ℝ in atTop, ∀ {U V M N Q : ℝ} {u v G : ℕ → ℂ},
        U*V = M → Y^(1/10:ℝ) ≤ U → Y^(1/10:ℝ) ≤ V → Y^(1/10:ℝ) ≤ N →
        8*(M*N) ≤ Y^4 → 1 ≤ Q → Q ≤ Y^4 →
        Mild B k U u → Mild B k V v → Mild B k N G → OnOne U V N u v G b j C →
        ∃ r : ℕ → ℝ, (∀ q ∈ box Q, ∀ (a : ℤ) (I : ℕ × ℕ),
          ‖restricted q a 1 U V N u v G I - restricted q a (low M) U V N u v G I‖ ≤ r q) ∧
          ∑ q ∈ box Q, r q ≤ M*N/(log Y)^A := by
  obtain ⟨j,hj,h⟩ := Collisions.Projection.Siegel.projection_cost A k b
  refine ⟨j,hj,?_⟩
  intro B C hB hC
  filter_upwards [h B C hB hC] with Y H
  intro U V M N Q u v G he hU hV hN hvol hQ hq hu hv hg hb
  exact H ⟨he,hU,hV,hN,hvol,hQ,hq⟩ hu hv hg hb.convert
/-- The variant following Theorem 6.1, allowing a different product interval for each modulus. -/
theorem siegel_walfisz (hp : 0 < ρ) (hr : ρ < 1/2) (A : ℝ) (k b : ℕ) :
    ∃ j : ℕ, 0 < j ∧ ∀ B C : ℝ, 1 ≤ B → 1 ≤ C →
      ∀ᶠ Y : ℝ in atTop, ∀ {U V M N Q : ℝ} {S : Finset ℤ} {u v G : ℕ → ℂ},
        Sizes ρ Y B M N Q → U*V = M → M^(2/15:ℝ) ≤ U → M^(2/15:ℝ) ≤ V →
        Mild B k U u → Mild B k V v → Mild B k N G →
        (S.card:ℝ) ≤ Y^(beta ρ/2) → (∀ a ∈ S, Target B M N a) →
        OnOne U V N u v G b j C →
        ∑ q ∈ box Q, joint q S U V N u v G ≤ Y^2/(log Y)^A := by
  obtain ⟨j,hj,h⟩ := Collisions.Projection.Siegel.siegel_walfisz hp hr A k b
  refine ⟨j,hj,?_⟩
  intro B C hB hC
  filter_upwards [h B C hB hC] with Y H
  intro U V M N Q S u v G hs he hU hV hu hv hg hs' ha hb
  exact H hs.toSizes he hU hV hu hv hg hs' ha hb.convert
/-- Proposition 6.2. The exponent is increased by one quarter. -/
theorem proposition_6_2 (hp : 0 < ρ) (hr : ρ < 1/2) (B : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {M N Q : ℝ} {a : ℤ} {p : ℕ} [Fact p.Prime] {F ξ : ℤ → ℂ}
      {f : ZMod p → ℂ}, Sizes ρ Y B M N Q → Target B M N a →
      (∀ m ∈ dyad M, F m = f m) → (∀ z, ‖f z‖ ≤ 1) →
      10*M < (p:ℝ) → (p:ℝ) ≤ B*M → gowersNorm 3 f ≤ Y^(-(1/480):ℝ) →
      (∀ n ∈ dyad N, ‖ξ n‖ ≤ 1) →
      raw M N Q a F ξ ≤ Y^(2-improved ρ) := by
  filter_upwards [Collisions.Bilinear.proposition_6_2 hp hr B] with Y h M N Q a p hp' F ξ f hs
  exact @h M N Q a p hp' F ξ f hs.toSizes
end Bilinear

/-! ## 7.1. Congruences in two progressions -/
namespace Counts
/-- Containment in a single class modulo d with diameter at most H. -/
def Progression (d : ℕ) (H : ℝ) (S : Finset ℤ) :=
  ∀ x ∈ S, ∀ y ∈ S, (d:ℤ) ∣ x-y ∧ (x:ℝ)-y ≤ H
/-- Lemma 7.1. Rectangle count uniform in the unit on the right. -/
theorem lemma_7_1 :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) (d : ℕ) (Δ C : ℝ)
      (S T : Finset ℤ) (P : Finset (ℤ × ℤ)) (a : (ZMod q)ˣ),
      L^81 ≤ (q:ℝ) → 0 < d → (d:ℝ) ≤ L^12 → 1/L^3 ≤ Δ →
      d.Coprime q → 1 ≤ C → Δ ≤ C →
      Progression d (C*q) S → Progression d (Δ*q) T →
      P ⊆ S ×ˢ T → (∀ z ∈ P, (z.1:ZMod q)*(z.2:ZMod q) = a.val) →
        (P.card:ℝ) ≤ 340*C*(Δ*q/(d:ℝ)^2) :=
  Collisions.Bezout.lemma_7_1
/-- The same estimate throughout a larger range for d. -/
theorem hyperbola :
    ∀ᶠ q : ℕ in atTop, ∀ (d : ℕ) (Δ C : ℝ)
      (S T : Finset ℤ) (P : Finset (ℤ × ℤ)) (a : (ZMod q)ˣ),
      0 < d → 0 < Δ → (d:ℝ)^2 ≤ Δ*(q:ℝ)^(1/3:ℝ) →
      d.Coprime q → 1 ≤ C → Δ ≤ C →
      Progression d (C*q) S → Progression d (Δ*q) T →
      P ⊆ S ×ˢ T → (∀ z ∈ P, (z.1:ZMod q)*(z.2:ZMod q) = a.val) →
        (P.card:ℝ) ≤ 340*C*(Δ*q/(d:ℝ)^2) :=
  Collisions.Bezout.hyperbola
end Counts

/-! ## 7.2. The second count -/
/-- Pair of integer coordinates. -/ abbrev Point := ℤ × ℤ
/-- Pair of residues. -/ abbrev Residue (p : ℕ) := ZMod p × ZMod p
/-- Coordinatewise reduction. -/ def red (p : ℕ) (x : Point) : Residue p := ((x.1:ZMod p),(x.2:ZMod p))
/-- Determinant of two rows. -/ def det (x y : Point) := x.1*y.2 - x.2*y.1
/-- Scalar product. -/ def dot (l x : Point) := l.1*x.1 + l.2*x.2
namespace Counts
/-- Lower bounds for scale parameters. -/
structure Scales (K G L R J : ℝ) : Prop where
  const : 1 ≤ K
  small : 1 ≤ G
  primes : 1 ≤ L
  ratios : 1 ≤ R
  step : 1 ≤ J
/-- One set of prime, ratio and shift parameters. -/
structure Arm where
  p : ℤ
  r : ℤ
  j : ℤ
  k : ℤ
/-- Data for an ordered pair of arms. -/
structure Pattern where
  g : ℤ
  ell : ℤ
  left : Arm
  right : Arm
/-- The two ratio coordinates. -/ def Pattern.ratios (π₁ : Pattern) := (π₁.left.r,π₁.right.r)
/-- Differences of the shifts. -/
def Pattern.shifts (π₁ : Pattern) : Point := (π₁.left.k-π₁.left.j,π₁.right.k-π₁.right.j)
/-- Oriented minor. -/ def Pattern.minor (π₁ : Pattern) :=
  π₁.left.j*π₁.right.r-π₁.right.j*π₁.left.r
/-- Gcd of the coordinates. -/ def content (x : Point) := x.1.gcd x.2
/-- Common divisor of the ratios. -/ def Pattern.common (π₁ : Pattern) := content π₁.ratios
/-- Dyadic constraint on the ratios. -/ def Dyadic (R : ℝ) (A : Point) :=
  R ≤ |(A.1:ℝ)| ∧ |(A.1:ℝ)| ≤ 2*R ∧ |(A.2:ℝ)| ≤ 2*R
/-- Box and divisibility conditions before testing any column. -/
structure Boxed (K G L R J : ℝ) (d : ℤ) (π₁ : Pattern) : Prop where
  dyad : Dyadic R π₁.ratios
  common : (π₁.common:ℤ) ∣ d
  height : (π₁.common:ℝ) ≤ K*L
  divisor : |(π₁.g:ℝ)| ≤ K*G
  middle : |(π₁.ell:ℝ)| ≤ K*L
  left : |(π₁.left.p:ℝ)| ≤ K*L
  right : |(π₁.right.p:ℝ)| ≤ K*L
  minor : π₁.minor = π₁.ell*d
  offset : |(π₁.left.j:ℝ)| ≤ K*(R+J)
  shift₁ : |(π₁.shifts.1:ℝ)| ≤ K*J
  shift₂ : |(π₁.shifts.2:ℝ)| ≤ K*J
/-- Data before choosing g and the inverse pair. -/
structure Base where
  s : ℕ
  d : ℤ
  ell : ℤ
  left : Arm
  right : Arm
/-- Common divisor of the two ratios. -/ def Base.common (b : Base) := b.left.r.gcd b.right.r
/-- Least common multiple of the ratios. -/ def Base.step (b : Base) := b.left.r.lcm b.right.r
/-- Product of the three prime parameters. -/ def Base.three (b : Base) := b.ell*b.left.p*b.right.p
/-- Joint modulus for the two coordinates. -/ def Base.modulus (b : Base) := b.step*b.three.natAbs
/-- Recover the ordered pattern for a given g. -/
def Base.pattern (b : Base) (g : ℤ := 0) : Pattern := ⟨g,b.ell,b.left,b.right⟩
/-- Nonzero quantity divisible by the last parameter g. -/
def Base.difference (a : ℤ) (b : Base) (z : Point) :=
  (b.left.j*b.s+b.left.r*z.2)*(b.s*b.left.p-z.1*b.ell) - a*b.left.r*b.ell
/-- Size and coprimality hypotheses of the second count. -/
structure Range (Y K G L R J B₀ : ℝ) (a : ℤ) (b : Base) : Prop where
  sLarge : L^81 ≤ (b.s:ℝ)
  sSmall : (b.s:ℝ) ≤ K*B₀
  aUnit : IsCoprime (b.s:ℤ) a
  boxed : Boxed K G L R J b.d (b.pattern 0)
  large : R ≤ |(b.right.r:ℝ)|
  diff : b.left.p ≠ b.right.p
  gap : |((b.left.p-b.right.p:ℤ):ℝ)| ≤ Y^20
  hdiv : (b.common:ℤ) ∣ b.left.p-b.right.p
  minor : b.d ≠ 0
  small : |(b.d:ℝ)| ≤ K*R*J/L
  cop : IsCoprime b.ell b.left.p
  rel : IsCoprime (b.ell*b.left.p) b.right.p
  regular : b.modulus.Coprime b.s
  top : (b.modulus:ℝ) ≤ L^12
  bottom : L^3 ≤ (b.three.natAbs:ℝ)
/-- Divisibility tests for one arm of the pattern. -/
structure Side (a : ℤ) (s : ℕ) (l : ℤ) (A : Arm) (z : Point) : Prop where
  r : A.r ∣ s*A.p-z.1*l
  p : A.p ∣ s*A.k*z.1+A.r*(a+z.1*z.2)
  cop : IsCoprime A.r l
  reg : IsCoprime A.p (A.r*z.1)
/-- Inverse congruence and the remaining conditions on z. -/
structure Hit (a : ℤ) (K J : ℝ) (b : Base) (z : Point) : Prop where
  inverse : (b.s:ℤ) ∣ a+z.1*z.2
  t : |(z.1:ℝ)| ≤ K*b.s
  v : |((b.left.j*b.s+b.left.r*z.2:ℤ):ℝ)| ≤ K*J*b.s
  ell : b.ell ∣ b.left.j*b.s+b.left.r*z.2
  left : Side a b.s b.ell b.left z
  right : Side a b.s b.ell b.right z
/-- All parameters counted once. -/
structure Summand where
  data : Base
  z : Point
  g : ℤ
/-- Conditions defining the second count. -/
structure Member (Y K G L R J B₀ : ℝ) (a : ℤ) (w : Summand) : Prop where
  range : Range Y K G L R J B₀ a w.data
  hit : Hit a K J w.data w.z
  exclude : w.data.difference a w.z ≠ 0
  height : |(w.data.difference a w.z:ℝ)| ≤ Y^20
  gdiv : w.g ∣ w.data.difference a w.z
/-- Reference size in Lemma 7.2. -/ def V₀ (Y L U T G : ℝ) := Y^2*L^3*U^4*G/T^2
private def arm : Arm ≃ Collisions.Column.Arm where
  toFun x := ⟨x.p,x.r,x.j,x.k⟩
  invFun x := ⟨x.p,x.r,x.j,x.k⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def pattern : Pattern ≃ Collisions.Column.Pattern where
  toFun x := ⟨x.g,x.ell,arm x.left,arm x.right⟩
  invFun x := ⟨x.g,x.ell,arm.symm x.left,arm.symm x.right⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def term : Summand ≃ Collisions.Second.Summand where
  toFun w := ⟨⟨w.data.s,w.data.d,w.data.ell,arm w.data.left,arm w.data.right⟩,w.z,w.g⟩
  invFun w := ⟨⟨w.data.s,w.data.d,w.data.ell,arm.symm w.data.left,arm.symm w.data.right⟩,w.z,w.g⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem toScales {K G L R J : ℝ} (h : Scales K G L R J) :
    Collisions.Column.Scales K G L R J :=
  ⟨h.const,h.small,h.primes,h.ratios,h.step⟩

private theorem toBox {K G L R J : ℝ} {d : ℤ} {π₁ : Pattern} (h : Boxed K G L R J d π₁) :
    Collisions.Column.Boxed K G L R J d (pattern π₁) :=
  ⟨h.dyad,h.common,h.height,h.divisor,h.middle,h.left,h.right,h.minor,h.offset,h.shift₁,h.shift₂⟩

private theorem toMember {Y K G L R J B₀ : ℝ} {a : ℤ} {w : Summand}
    (h : Member Y K G L R J B₀ a w) :
    Collisions.Second.Member Y K G L R J B₀ a (term w) := by
  have r := h.range
  have z := h.hit
  exact ⟨⟨r.sLarge,r.sSmall,r.aUnit,toBox r.boxed,r.large,r.diff,r.gap,r.hdiv,r.minor,
    r.small,r.cop,r.rel,r.regular,r.top,r.bottom⟩,
    ⟨z.inverse,z.t,z.v,z.ell,⟨z.left.r,z.left.p,z.left.cop,z.left.reg⟩,
      ⟨z.right.r,z.right.p,z.right.cop,z.right.reg⟩⟩,h.exclude,h.height,h.gdiv⟩
/-- Lemma 7.2. Uniform count with both arms and the last divisor. -/
theorem lemma_7_2 (K : ℝ) (he : 0 ≤ ε) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y G R U T J B₀ : ℝ} {a : ℤ} {U₁ : Finset Summand},
      L ≤ Y → Scales K G L R J → 1 ≤ B₀ → 1/L^3 ≤ J/R → J/R ≤ K*L^(3*ε) →
      0 < T → J = L*G*U/T → B₀ = Y*T/G →
      (∀ i ∈ U₁, Member Y K G L R J B₀ a i) →
      (U₁.card:ℝ) ≤ Y^δ*L^(3*ε)*(V₀ Y L U T G*G) := by
  filter_upwards [Collisions.Second.lemma_7_2 K he hδ] with L h Y G R U T J B₀ a S
    hY hs hB hl hu ht hj hb hm
  rw [← card_map term.toEmbedding]
  refine h hY (toScales hs) hB hl hu ht hj hb (a := a) ?_
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
  exact toMember (hm i hi)
end Counts

/-! ## 8–9. Recovery from directions and density of retained classes -/
namespace Counts
variable {o : ℕ}
/-- Two rows have determinant zero. -/ def parallel (A B : Point) := det A B = 0
/-- Polynomial bounds on the numerator and the columns. -/
structure Small (Y : ℝ) (a : ℤ) (X Z : Point) : Prop where
  large : 2 ≤ Y
  target : |(a:ℝ)| ≤ Y^2
  X₁ : |(X.1:ℝ)| ≤ Y^2
  X₂ : |(X.2:ℝ)| ≤ Y^2
  Z₁ : |(Z.1:ℝ)| ≤ Y^2
  Z₂ : |(Z.2:ℝ)| ≤ Y^2
/-- Direction from one arm with the other fixed. -/
def Arm.row (v w : Arm) : Point := (v.k*w.r-v.r*w.j, v.r*(v.j-v.k))
/-- First prescribed direction. -/ def Pattern.first (π₁ : Pattern) := π₁.left.row π₁.right
/-- Second prescribed direction. -/ def Pattern.last (π₁ : Pattern) : Point :=
  ((π₁.right.k-π₁.right.j)*π₁.right.r,π₁.left.j*π₁.right.r-π₁.right.k*π₁.left.r)
/-- Linear form using the two ratios. -/ def Pattern.cross (π₁ : Pattern) (Z : Point) :=
  π₁.right.r*Z.1-π₁.left.r*Z.2
/-- Arithmetic conditions on a single arm. -/
structure Arm.Admissible (Y : ℝ) (m b t : ℤ) (v : Arm) : Prop where
  prime : Prime v.p
  regular : ¬ v.p ∣ v.r
  primeSize : |(v.p:ℝ)| ≤ Y^2
  rSize : |(v.r:ℝ)| ≤ Y^2
  jSize : |(v.j:ℝ)| ≤ Y^2
  kSize : |(v.k:ℝ)| ≤ Y^2
  nz : b ≠ 0
  divides : v.r ∣ v.p*m-b
  exclude : v.p*m ≠ b
  test : v.p ∣ b+(v.k-v.j)*t
  support : b+(v.k-v.j)*t ≠ 0
/-- Conditions tying both arms to a common inverse pair. -/
structure Location (a d : ℤ) (X Z : Point) (π₁ : Pattern) (s t u n : ℤ) : Prop where
  minor : π₁.minor = π₁.ell*d
  den : π₁.minor ≠ 0
  fst : π₁.cross X = d*s
  snd : π₁.cross Z = π₁.minor*t
  cop : IsCoprime s t
  lower : 1 ≤ u
  upper : u ≤ t
  bezout : t ∣ s*u-a
  line : π₁.left.r*n = s*π₁.left.p-t*π₁.ell
  left : Z.1 = π₁.left.j*t+π₁.left.r*u
  right : Z.2 = π₁.right.j*t+π₁.right.r*u
  main : π₁.g ∣ X.1*n-a
  exc : X.1*n ≠ a
/-- Existence of the inverse pair and the auxiliary variables. -/
def Fits (Y : ℝ) (a d : ℤ) (X Z : Point) (π₁ : Pattern) :=
  ∃ s t u n, Location a d X Z π₁ s t u n ∧ |(n:ℝ)| ≤ Y^2 ∧
    π₁.left.Admissible Y X.1 Z.1 t ∧ π₁.right.Admissible Y X.2 Z.2 t
private theorem toArm {Y : ℝ} {m b t : ℤ} {v : Arm} (h : v.Admissible Y m b t) :
    (arm v).Admissible Y m b t :=
  ⟨h.prime,h.regular,h.primeSize,h.rSize,h.jSize,h.kSize,h.nz,h.divides,h.exclude,h.test,h.support⟩
/-- Lemma 8.1. Multiplicity bound for two fixed columns and ordered directions. -/
theorem lemma_8_1 (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ (a d : ℤ) (X Z A B : Point) (I : Finset Pattern),
      Small Y a X Z → A ≠ 0 → B ≠ 0 →
      (∀ i ∈ I, Fits Y a d X Z i) →
      (∀ i ∈ I, parallel A i.first ∧ parallel B i.last) →
      (I.card:ℝ) ≤ Y^ε := by
  filter_upwards [Collisions.Column.lemma_8_1 hε] with Y h a d X Z A B I s ha hb hf hp
  rw [← card_map pattern.toEmbedding]
  refine h a d X Z A B _ ⟨s.large,s.target,s.X₁,s.X₂,s.Z₁,s.Z₂⟩ ha hb ?_ ?_
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    obtain ⟨s,t,u,n,l,hn,h₁,h₂⟩ := hf i hi
    exact ⟨s,t,u,n,⟨l.minor,l.den,l.fst,l.snd,l.cop,l.lower,l.upper,l.bezout,l.line,
      l.left,l.right,l.main,l.exc⟩,hn,toArm h₁,toArm h₂⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact hp i hi
/-- Row orthogonal to the ratios. -/ def Pattern.coeff (π₁ : Pattern) : Point := (π₁.right.r,-π₁.left.r)
/-- Nonzero row of bounded size. -/ def CompactRow (Y : ℝ) (A : Point) :=
  A ≠ 0 ∧ |(A.1:ℝ)| ≤ Y^5 ∧ |(A.2:ℝ)| ≤ Y^5
/-- Size conditions on the three rows. -/ def CompactRows (Y : ℝ) (π₁ : Pattern) :=
  CompactRow Y π₁.coeff ∧ CompactRow Y π₁.first ∧ CompactRow Y π₁.last
/-- Three divisibility tests after clearing denominators. -/ def Accepts (π₁ : Pattern) (Z : Point) :=
  π₁.ell ∣ dot π₁.coeff Z ∧ π₁.left.p ∣ dot π₁.first Z ∧ π₁.right.p ∣ dot π₁.last Z
/-- Activity of the column scaled by c. -/ def Active (c d : ℤ) (X : Point) (π₁ : Pattern) :=
  d ∣ c*det π₁.ratios X ∧ Accepts π₁ (c • X)
/-- All retained tests on one pattern. -/
def Eligible (Y K G L R J : ℝ) (c d : ℤ) (X : Point) (i : Pattern) :=
  Boxed K G L R J d i ∧ CompactRows Y i ∧ Active c d X i
/-- The two coordinates and the minor have no common divisor above one. -/
def Visible (X : Point) (d : ℤ) := ∃ i j k : ℤ, X.1*i + X.2*j + d*k = 1
/-- Every lift of every retained class passes both tests. -/
structure Retained (Y K G L R J : ℝ) (c d : ℤ) (D₂ : Finset (Pattern × Pattern))
    {m₀ : Pattern × Pattern → ℕ}
    (F : (i : Pattern × Pattern) → Finset (Residue (m₀ i))) : Prop where
  period : ∀ i ∈ D₂, 0 < m₀ i ∧ (m₀ i:ℝ) ≤ Y
  test : ∀ i ∈ D₂, ∀ X, red (m₀ i) X ∈ F i → Visible X d ∧
    Eligible Y K G L R J c d X i.1 ∧ Eligible Y K G L R J c d X i.2
/-- Volume factor for the pair count. -/ def volume (G R J : ℝ) := G*R^2*J^2*(1+J/R)
/-- Fraction of the residue plane covered by the given set. -/
def density (F : Finset (Residue o)) := (F.card:ℝ)/(o:ℝ)^2
private theorem toEligible {Y K G L R J : ℝ} {c d : ℤ} {X : Point} {i : Pattern}
    (h : Eligible Y K G L R J c d X i) :
    Collisions.Column.Eligible Y K G L R J c d X (pattern i) :=
  ⟨toBox h.1,h.2⟩
/-- Lemma 9.1. Each pair can have its own period and retained residue set. -/
theorem lemma_9_1 (K : ℝ) (he : 0 ≤ ε) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {G L R J : ℝ} {c d : ℤ} {D₂ : Finset (Pattern × Pattern)}
      {m₀ : Pattern × Pattern → ℕ} {F : (i : Pattern × Pattern) → Finset (Residue (m₀ i))},
      Scales K G L R J → J/R ≤ K*L^(3*ε) → d ≠ 0 → |(d:ℝ)| ≤ Y^20 →
      |(d:ℝ)| ≤ K*R*J/L → 0 < c → (c:ℝ) ≤ Y^2 → Retained Y K G L R J c d D₂ F →
      (∑ i ∈ D₂, density (F i)) ≤
        Y^δ*(volume G R J ^ 2 * L^(6*ε) * (c:ℝ)^2/d^2) := by
  filter_upwards [Collisions.Column.lemma_9_1 K he hδ] with Y h G L R J c d D m F
    hs hr hd hd' hu hc hC ht
  let e := Equiv.prodCongr pattern pattern
  have H := @h G L R J c d (D.map e.toEmbedding) (fun i => m (e.symm i))
    (fun i => F (e.symm i)) (toScales hs) hr hd hd' hu hc hC
  refine le_trans (le_of_eq ?_) (H ⟨?_,?_⟩)
  · rw [sum_map]
    rfl
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact ht.period j hj
  · intro i hi X hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    obtain ⟨v,l,r⟩ := ht.test j hj X hx
    exact ⟨v,toEligible l,toEligible r⟩
end Counts

/-! ## 10. Oscillation over primitive lattice points -/
namespace Modes
variable {d r : ℕ}
/-- Sup norm of a point. -/ def size (x : Point) : ℝ := max |(x.1:ℝ)| |(x.2:ℝ)|
/-- Coprime coordinates. -/ def primitive (x : Point) := IsCoprime x.1 x.2
/-- Primitive points of the set. -/ def visible (s : Finset Point) : Finset Point := s.filter primitive
/-- Integer box of radius L. -/ def square (L : ℝ) : Finset Point := axis L ×ˢ axis L
/-- Projection coordinate along v measured by l. -/
def position (l v w : ℤ × ℤ) := ((dot l w : ℤ):ℝ) / (dot l v : ℤ)
/-- The phase of frequency k with denominator d. -/ def liftPhase (k d : ℤ) (l v w : ℤ × ℤ) :=
  additive ((k:ℝ) / d * position l v w)
/-- Product of weights on linear forms. -/
def factor (A : Fin r → Point) (f : Fin r → ℤ → ℂ) (x : Point) : ℂ :=
  ∏ i, f i (dot (A i) x)
/-- Unit bound for each weight. -/ def small (f : Fin r → ℤ → ℂ) : Prop := ∀ i z, ‖f i z‖ ≤ 1
/-- Fixed determinant and a common lift modulo d on each primitive class. -/
structure Coherent (d : ℕ) (D : ℤ) (w : Point → Point) : Prop where
  det_eq : ∀ x, primitive x → det x (w x) = D
  congr : ∀ x y, primitive x → primitive y → red d x = red d y → red d (w x) = red d (w y)
/-- Forms, coefficients, modulus, frequency and lift. -/
structure Data (d r : ℕ) where
  D : ℤ
  k : ℤ
  w : Point → Point
  l : Fin r → Point
  f : Fin r → ℤ → ℂ
  A : Residue d → ℂ
  coherent : Coherent d D w
  hf : small f
  ha : ∀ a, ‖A a‖ ≤ 1
/-- Range for the auxiliary prime. -/
structure PrimeBand (L : ℝ) (p : ℕ) : Prop where
  large : 1024 ≤ L
  low : L^120 ≤ (p:ℝ)
  high : (p:ℝ) ≤ L^2305
/-- Scale hypotheses on the annulus, period, rows and frequency. -/
structure Scaled (G : Data d 4) (L T R H U : ℝ) : Prop where
  radius : L^4798 ≤ T
  outer : T ≤ R
  step : (d:ℝ) ≤ L^98
  major : 0 ≤ U
  rows : U ≤ L^4
  weight : H ≤ L^55
  phase : |((G.k*G.D:ℤ):ℝ)| ≤ d*L^34*T^2
/-- Nondegeneracy and row bounds. -/
structure Valid (G : Data d 4) (p : ℕ) (U : ℝ) : Prop where
  period : (d:ZMod p) ≠ 0
  freq : ((G.k*G.D:ℤ):ZMod p) ≠ 0
  size : ∀ i, Modes.size (G.l i) ≤ U
  rows : ∀ i, G.l i ≠ 0
  clear : U < (p:ℝ)
/-- Support, unit bound and first difference estimate on the lattice. -/
structure Annular (T R H : ℝ) (Ψ : Point → ℂ) : Prop where
  inner : 0 < T
  pos : 0 ≤ H
  bound : ∀ x, ‖Ψ x‖ ≤ 1
  support : ∀ x, Ψ x ≠ 0 → T ≤ size x ∧ size x ≤ R
  lip : ∀ x y, ‖Ψ x - Ψ y‖ ≤ H/T*size (x-y)
/-- Periodic factor, oscillatory phase and four arbitrary weights. -/
def summand (G : Data d 4) (x : Point) :=
  G.A (red d x) * liftPhase G.k d x x (G.w x) * factor G.l G.f x
/-- Weighted sum on primitive points. -/ def total (G : Data d 4) (Ψ : Point → ℂ) (R : ℝ) :=
  ∑ x ∈ visible (square R), summand G x*Ψ x
private def transfer (G : Data d 4) : Complements.Plane.Data d 4 :=
  ⟨G.D,G.k,G.w,fun _ => 0,G.l,G.f,G.A,⟨G.coherent.det_eq,G.coherent.congr⟩,G.hf,G.ha⟩
/-- Lemma 10.1. The nonzero mode estimate needs only a first difference bound. -/
theorem lemma_10_1 (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ {p d : ℕ} [Fact p.Prime] [NeZero d] {G : Data d 4}
        {T R H U : ℝ} {Ψ : Point → ℂ},
      PrimeBand L p → Scaled G L T R H U → Valid G p U → Annular T R H Ψ →
      ‖total G Ψ R‖ ≤ L^δ *
        (R^2*((p:ℝ)^(-(1/256:ℝ)) * ((∑ α, ‖G.A α‖)/(d:ℝ)^2) + 1/√(p:ℝ))) := by
  filter_upwards [Collisions.Axes.lemma_10_1 hδ] with L h p d hp hd G T R H U Ψ hb hs hv ha
  exact @h p d hp hd (transfer G) T R H U Ψ ⟨hb.large,hb.low,hb.high⟩
    ⟨hs.radius,hs.outer,hs.step,hs.major,hs.rows,hs.weight,hs.phase⟩
    ⟨hv.period,hv.freq,hv.size,hv.rows,hv.clear⟩ ⟨ha.inner,ha.pos,ha.bound,ha.support,ha.lip⟩
end Modes

/-! ## 14. Rectangular products and removal of small conductors -/
namespace Products
open CollisionRecord.Distribution (Classes)
/-- An interval of integers inside the dyad. -/
structure Segment (N : ℝ) (I : Finset ℕ) : Prop where
  sub : I ⊆ box N
  between : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I
/-- A dyadic length and one sequence, independent of the modulus. -/
structure Side where
  scale : ℝ
  coeff : ℕ → ℂ

/-- Apply the test to the product, with the product of the individual weights. -/
def tuple : List Side → (ℕ → ℂ) → ℂ
  | [], g => g 1
  | r :: p, g => ∑ i ∈ box r.scale, r.coeff i * tuple p (fun n => g (i*n))

/-- The subinterval can be empty, and is required only on the given dyad. -/
def Indicator (r : Side) :=
  ∃ J, Segment r.scale J ∧ ∀ i ∈ box r.scale, r.coeff i = if i ∈ J then 1 else 0

/-- The product of the given lengths is Y. -/
def Layout (Y C : ℝ) (k : ℕ) (p : List Side) :=
  (p.map Side.scale).prod = Y ∧ ∀ r ∈ p, 1 ≤ r.scale ∧
    (∀ i ∈ box r.scale, ‖r.coeff i‖ ≤ C*tau i^k) ∧ (Y^(16/100:ℝ) ≤ r.scale → Indicator r)

/-- Maximize the tuple error over the reduced classes after summing each tuple. -/
def error (p : List Side) (U W Q : ℝ) :=
  ∑ q ∈ box Q, ⨆ c : ℕ, if c ∈ Classes q U then ‖tuple p (chiDelta W q c)‖ else 0
private def send (s : Side) : Collisions.Lengths.Side := ⟨s.scale,s.coeff⟩

private theorem toLayout {Y C : ℝ} {k : ℕ} {p : List Side} (h : Layout Y C k p) :
    Collisions.Lengths.Layout Y C k (p.map send) := by
  refine ⟨?_,?_⟩
  · rw [List.map_map]
    exact h.1
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  obtain ⟨ha,hb,hc⟩ := h.2 r hr
  refine ⟨ha,hb,fun h₀ => ?_⟩
  obtain ⟨J,hJ,hv⟩ := hc h₀
  exact ⟨J,⟨hJ.sub,hJ.between⟩,hv⟩

private theorem tuple_eq (p : List Side) (g : ℕ → ℂ) :
    tuple p g = Collisions.Lengths.tuple (p.map send) g := by
  induction p generalizing g with
  | nil => rfl
  | cons r p ih =>
    rw [tuple,List.map_cons,Collisions.Lengths.tuple]
    exact sum_congr rfl fun i _ => congrArg (r.coeff i * ·) (ih _)

private theorem error_eq (p : List Side) (U W Q : ℝ) :
    error p U W Q = Collisions.Lengths.error (p.map send) U W Q := by
  unfold error
  simp_rw [tuple_eq]
  rfl
/-- Proposition 14.1. The height and saving work for every fixed number of factors. -/
theorem proposition_14_1 (hl : 0 < η) (hu : η < 1/19200) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ξ →
      ∃ ω : ℝ, 0 < ω ∧ ∀ (j : ℕ) (B C : ℝ) (k : ℕ), 1 ≤ B →
        ∀ᶠ X : ℝ in atTop, ∀ Y Q W : ℝ, X ≤ B*Y → Y ≤ B*X →
          0 < Q → Q ≤ X^(1/2+η) → X^ν ≤ W → W ≤ X^(2*ν) →
          ∀ p : List Side, p.length ≤ j → Layout Y C k p →
            error p (X^ω) W Q ≤ X^(1-ω/5) := by
  obtain ⟨ξ,hξ,h⟩ := Collisions.Lengths.natural_lengths hl hu
  refine ⟨ξ,hξ,fun ν hν hν' => ?_⟩
  obtain ⟨ω,hω,H⟩ := h ν hν hν'
  refine ⟨ω,hω,fun j B C k hb => ?_⟩
  filter_upwards [H j B C k hb] with X hx Y Q W hy hY hq hQ hw hW p hp hh
  rw [error_eq]
  exact hx Y Q W hy hY hq hQ hw hW _ (by rwa [List.length_map]) (toLayout hh)

/-- Uniform estimate over a larger range for the product Y, allowing power-bounded weights. -/
theorem rectangular_uniform (hl : 0 < η) (hu : η < 1/19200) :
    ∃ μ ξ : ℝ, 0 < μ ∧ μ ≤ 1/4 ∧ 0 < ξ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ξ →
      ∃ ω : ℝ, 0 < ω ∧ ∀ j : ℕ, ∃ z : ℝ, 0 < z ∧ ∀ᶠ X : ℝ in atTop,
        ∀ Y Q W : ℝ, X^(1-μ) ≤ Y → Y ≤ X^2 →
          0 < Q → Q ≤ X^(1/2+η) → X^ν ≤ W → W ≤ X^(2*ν) →
          ∀ p : List Side, p.length ≤ j → Layout Y (Y^z) 0 p →
            error p (X^ω) W Q ≤ Y / X^(2*ω/5) := by
  obtain ⟨μ,ξ,hm,hm',hξ,h⟩ := Collisions.Progressions.rectangular_uniform η hl hu
  refine ⟨μ,ξ,hm,hm',hξ,fun ν hν hν' => ?_⟩
  obtain ⟨w,hw,_,hw'⟩ := h ν hν hν'
  refine ⟨w/2,by positivity,fun j => ?_⟩
  obtain ⟨z,hz,hz'⟩ := hw' j
  refine ⟨z,hz,?_⟩
  filter_upwards [hz',eventually_gt_atTop (1:ℝ)] with X hx hX Y Q W hy hY hq hQ hw hW p hp hh
  have hy' := (Real.one_lt_rpow hX (by linarith : 0 < 1-μ)).trans_le hy
  have hbox := (toLayout hh).convert hy'
  rw [error_eq,Collisions.Lengths.error_eq _ Y,show 2*(w/2) = w by ring]
  refine hx Y hy hY Q W hq hQ hw hW _ (by simpa only [List.length_map] using hp) ⟨hbox.1,?_⟩
  intro r hr
  obtain ⟨ha,hb,hc,hd⟩ := hbox.2 r hr
  refine ⟨ha,⟨r.set,r.coeff,rfl,?_⟩,hd⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := (Complements.Central.inside
    (by positivity : 0 ≤ Y^r.power)).mp (hb hi)
  exact ⟨Complements.Central.in_box (hb hi),h₁.le,h₂,by simpa using hc _ hi⟩
end Products

end CollisionRecord
end
end

module

public import MixedCube.LevelMixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The eighth moment of all discarded terms in one model -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Peaks Shifts
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}

variable {E₀ : ℕ → ℕ → Set ℝ} {w₁ : ℕ → ℕ → ℝ}


theorem row_embed (hh : A ≤ B) (hr : r ∈ Icc 1 ⌊A⌋₊) (hd : d ∈ Icc 1 ⌊A/r⌋₊) :
    r ∈ Icc 1 ⌊B⌋₊ ∧ d ∈ Icc 1 ⌊B/r⌋₊ :=
  ⟨Icc_subset_Icc_right (Nat.floor_mono hh) hr,
    Icc_subset_Icc_right (Nat.floor_mono (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _))) hd⟩

variable (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)
    (hX : 10^26 ≤ X) (hΨ : Cutoff Ψ D)
    (hA : Admissible (input U V a b) W A B D τ)
include h hC hX hΨ hA


theorem tail_level [NeZero p] (hz : 1 ≤ Z) (hk : k ∈ Icc 1 ⌊A⌋₊) :
    Mixture (factors X B C 1 (cubeCost p (Nat.factorial ⌊A⌋₊) (D^23/Z)) k)
      (collect (reducedMass (input U V a b) W τ) k)
      (sumAt p (input U V a b) X τ W Ψ (tail Z τ) k) := by
  refine mixture_sum k.divisors (fun d => component p (input U V a b) X
    (τ (k/d*d)) W Ψ (tail Z τ (k/d) d) (k/d) d)
    (fun d => reducedMass (input U V a b) W τ (k/d) d) (fun d hd => ?_) le_rfl
  have he := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  obtain ⟨hr,ht⟩ := factors_of_level hk hd
  obtain ⟨hr',ht'⟩ := row_embed hA.outer hr ht
  have hq : k/d*d ∣ Nat.factorial ⌊A⌋₊ := by
    rw [he];exact Nat.dvd_factorial (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  have hh := tail_slice h hC hX hΨ hz hr' ht' hq (τ := τ) (by rw [he];exact hA.cap k hk)
  rw [he] at hh
  rw [he]
  exact hh

theorem tail_moment [NeZero p] (hz : 1 ≤ Z) :
    gowersNorm 3 (synthesis p (input U V a b) X A τ W Ψ (tail Z τ))^8 ≤
      D^23/Z * (D^256*D^24)^2 + Separate.loss C X 8 * (X*D^6)^8 := by
  have hh := hC.pos
  have hu := zero_le_one.trans hC.fixed
  have ht := Nat.floor_mono hA.outer
  have ha := divisor_mono hC.div ht
  have hl : harmonicMass ⌊A⌋₊ ≤ D :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right ht)
      (fun _ _ _ => by positivity)).trans (harmonic_control h hC)
  rw [synthesis_sum]
  refine (cube_bound h.size h.sixth hC.large (by linarith [h.lo]) hu
    (Nat.floor_pos.mpr hA.positive) ha hC.one (fun _ _ => collect_nn (reduced_nn _ _ _) _)
    (hA.collected ha hl hC.one) (by positivity : 0 ≤ D^23/Z)
    (fun _ hk => tail_level h hC hX hΨ hA hz hk)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => collect_nn (reduced_nn _ _ _) _) (hA.total hC.one ha (cut_le h)) 8)
    (Separate.loss_nn hu ..))

end
end
end Collisions.Mass

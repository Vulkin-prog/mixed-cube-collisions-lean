module

public import MixedCube.DIForm
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropFouvryDI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Checking the height hypothesis of the corrected spectral bound -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}
open Progressions (Thin large_squares)
open Progressions (pair pair_apply common)
variable {Λ : ℕ → ℂ}
open FreeNumerator (e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e phase_add phase_sub phase_neg
  phase_norm phase_nat_mul)
variable {s₁ s₂ : ℤ} {T₁ T₂ : Finset ℤ} {n₀ j₀ j₁ k₀ l₀ a₀ t₀' : ℕ}
variable {b₁ b₂ c₁ c₂ d₀ e₀ g₀ v₀ p₀ q₀ u₀ r₀ : ℕ} {a₁ a₂ η₁ η₂ : ℤ}
variable {τ : Tag} {row col row' col' : ℕ × ℕ}
variable {Λ₀ : ℕ × ℕ → ℂ}
variable {Rows Cols : Finset (ℕ × ℕ)} {α₀ β₀ : ℕ × ℕ → ℂ}
variable {x₀ y₀ x₁ y₁ : Atom} {Atoms : Finset Atom} {f₀ : Atom → ℂ}
variable {ψ₀ : ℕ → ℝ} {β₁ : ℕ → ℕ → ℤ → ℂ}
open Erdos287.PairPrimeMoment Erdos287.ClassicalDI
open Erdos287.ClassicalDI.CorrectedBound
open TwinSwitch.ETwo (phaseInv DIKernel diWindow diSign spectralWeight
    spectralWeight_bounds spectralWeight_full window_bound)


private theorem spin_eq (hp : 0 < q) (u : ℕ) (s : ℤ) : spin u q s = phaseInv u q s := by
  have he : WeakChen17693.zmodInvNat q u = invN q u := by
    rw [WeakChen17693.zmodInvNat,dite_eq_right hp.ne']
    rfl
  rw [spin,FreeNumerator.e,FreeNumerator.phase_ofReal,phaseInv,he,SwitchSqrt.eC,
    Int.cast_mul,Int.cast_natCast,mul_comm _ (2*Real.pi)]

private theorem kernel_eq (R : ℝ) (ψ : ℕ → ℝ) (u v : ℕ) (hv : 0 < v) (s : ℤ) :
    kernel ψ R u v s = DIKernel ψ R u v s := by
  unfold kernel DIKernel wide
  refine sum_congr rfl fun t ht => sum_congr rfl fun r _ => ?_
  rw [spin_eq (Nat.mul_pos (mem_Icc.mp ht).1 hv)]

private theorem window_height (hx : 1 ≤ X) (hu : 1 ≤ U) (hv : 1 ≤ V)
    (ht : 1 ≤ T) (ht' : T ≤ X^(4/5:ℝ)) (hr : 1 ≤ R)
    (hl : 3200*Real.exp 6*X^(9/20:ℝ) ≤ R)
    (j : ℕ) (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss X V R R) + 1)) :
    100 * Real.exp 6 ≤ sourceWindowY U V R (secondHWindowScale j) T := by
  have hp := zero_lt_one.trans_le hx
  have hu' := zero_lt_one.trans_le hu
  have hv' := zero_lt_one.trans_le hv
  have ht₀ := zero_lt_one.trans_le ht
  have hs := zero_lt_one.trans_le (secondHWindowScale_one_le j)
  have he : Real.sqrt (secondHWindowScale j * T) ≤ 4*V*X^(9/20:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc
      _ ≤ 15*X^spectralLoss*V * X^(4/5:ℝ) := by
        exact mul_le_mul (window_bound hx hr hv j hj) ht' ht₀.le (by positivity)
      _ = 15*V * X^(spectralLoss+4/5:ℝ) := by rw [Real.rpow_add hp];ring
      _ ≤ 16*V^2 * X^(9/20+9/20:ℝ) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · nlinarith
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [spectralLoss])
      _ = _ := by rw [Real.rpow_add hp];ring
  unfold sourceWindowY
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 100 * Real.exp 6 * (2 * 4 * (4*V*X^(9/20:ℝ))) := by gcongr;exact Real.pi_le_four
    _ = V * (3200 * Real.exp 6 * X^(9/20:ℝ)) := by ring
    _ ≤ V*R * Real.sqrt U := by
      exact (mul_le_mul_of_nonneg_left hl hv'.le).trans (le_mul_of_one_le_right
        (by positivity) (Real.one_le_sqrt.mpr hu))

theorem spectral_eventually (he : 0 < ε) (he' : ε ≤ 1/100) :
    ∀ᶠ X : ℝ in atTop, SpectralRange X (X^ε) := by
  obtain ⟨x₀,C,hx₀,hC,h⟩ :=
    Conjectures.Goldbach.Maynard11over21.fouvry_di_theorem12
      (show 0 < ε/2 by positivity) (by linarith)
  filter_upwards [eventually_ge_atTop x₀,eventually_rpow_dominates C (show ε/2 < ε by linarith),
    eventually_rpow_dominates (3200*Real.exp 6) (show (9:ℝ)/20 < 49/100 by norm_num)]
    with X hx hcost hheight
  have hx' : 1 ≤ X := by linarith
  have hxp := zero_lt_one.trans_le hx'
  have hmax : X ≤ X^3 := by simpa using pow_le_pow_right₀ hx' (show 1 ≤ 3 by decide)
  intro R hl hr
  have hr' : 1 ≤ R := (Real.one_le_rpow hx' (show (0:ℝ) ≤ 49/100 by norm_num)).trans hl
  have hr₀ := zero_lt_one.trans_le hr'
  refine ⟨spectralWeight R,⟨⟨spectralWeight_bounds _,?_⟩,?_⟩⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := (mem_box hr₀.le).mp hi
    exact spectralWeight_full hr₀ _ h₁.le h₂
  intro U V T hu hv ht hU hV hT neg β
  have hu' : 1 ≤ U := by linarith
  have ht' : T ≤ X := hT.trans ((Real.rpow_le_rpow_of_exponent_le hx'
    (show (4:ℝ)/5 ≤ 1 by norm_num)).trans_eq (Real.rpow_one X))
  have hi := h X R U V T neg β hx hu hv ht hr' (hr.trans hmax)
    (hU.trans hmax) (hV.trans hmax) (ht'.trans hmax)
    (window_height hx' hu' hv ht hT hr' (hheight.trans hl))
  have hsum : (∑ u ∈ interval U, ∑ v ∈ interval V, ∑ k ∈ interval T,
        β u v (signed neg k) * kernel (spectralWeight R) R u v (signed neg k)) =
      ∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow T,
        β u v (diSign neg k) * DIKernel (spectralWeight R) R u v (diSign neg k) := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun v h₁ => sum_congr rfl fun k _ => ?_
    rw [kernel_eq _ _ _ _ (mem_Icc.mp (mem_filter.mp h₁).1).1]
    rfl
  rw [hsum]
  refine hi.trans ?_
  have hk := ks_pos (zero_le_one.trans hu') (zero_le_one.trans hv) (zero_le_one.trans ht) hr₀.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost hk) (by positivity)

end
end
end Collisions.Marked

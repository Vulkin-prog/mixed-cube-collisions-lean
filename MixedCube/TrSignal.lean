module

public import MixedCube.TrLow
public import Windows.SharpBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The character estimate at small conductors, including the pole -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)

theorem signals :
    ∀ᶠ X : ℝ in atTop, SharpTwists (2*X) (X^(0.6:ℝ)) := by
  filter_upwards [EHWindow.sharp_twists 0.1 (by norm_num),eventually_gt_atTop (0:ℝ)] with X h hx
  rwa [Real.sqrt_eq_rpow,← Real.rpow_add hx,show (1:ℝ)/2+0.1 = 0.6 by norm_num] at h

theorem signal (h : SharpTwists (2*X) B) (hx : 1 ≤ X) (hy : Y ≤ X)
    (hq : q ∈ upto Y) (χ : DC q) (hl : 0 ≤ y) (hu : y ≤ X) :
    ‖readChar (probe (upto y) ArithmeticFunction.vonMangoldt) χ - ⌊y⌋₊ * pole χ‖ ≤ B := by
  have hp := FreeNumerator.upto_pos hq
  have : NeZero q := ⟨hp.ne'⟩
  have hq' : (q:ℝ) ≤ (2*X)^2 := by
    refine (Nat.cast_le.mpr (mem_Ioc.mp hq).2).trans ?_
    exact (Nat.cast_le.mpr (Nat.floor_mono hy)).trans ((Nat.floor_le (show 0 ≤ X by linarith)).trans
      (by nlinarith))
  have hi := h.bound hq' χ ⌊y⌋₊ ((Nat.floor_le hl).trans (by linarith))
  rw [show Icc 1 ⌊y⌋₊ = upto y by ext n;simp [FreeNumerator.upto];omega] at hi
  simpa only [centred,sum_sub_distrib,sum_const,FreeNumerator.upto,Nat.card_Ioc,
    tsub_zero,nsmul_eq_mul,readChar,probe_apply] using hi

theorem small_twists (h : SharpTwists (2*X) B) (hx : 1 ≤ X) (hy : Y ≤ X) (W : ℝ) :
    TwistBound ArithmeticFunction.vonMangoldt X Y W B := by
  intro q hq χ hn _ y hl hu
  simpa [pole,hn] using signal h hx hy hq χ hl hu

theorem pole_error (h : SharpTwists (2*X) B) (hx : 1 ≤ X) (hy : Y ≤ X)
    (hq : q ∈ upto Y) (hl : 0 ≤ y) (hu : y ≤ X) :
    ‖readChar (probe (upto y) ArithmeticFunction.vonMangoldt) (1 : DC q) - y‖ ≤ B+1 := by
  have hh := signal h hx hy hq 1 hl hu
  simp only [pole,ite_true,mul_one] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ (⌊y⌋₊:ℂ) _).trans (add_le_add hh ?_)
  rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hl))]
  linarith [Nat.lt_floor_add_one y]

end
end
end Collisions.Transfer

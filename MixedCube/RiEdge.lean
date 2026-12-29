module

public import MixedCube.RiArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A divisor bound for the varying inverse frequency -/

namespace Collisions.Rise
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
variable {A₀ : ℕ × ℕ → ℂ} {χ₀ : ℕ → ℕ → ℂ}
variable {E₀ L₁ : Finset ℕ}
variable {S₄ : ℕ → Finset (ℕ × ℕ)} {A₄ : ℕ → ℕ × ℕ → ℂ}
variable {J₄ : ℕ → ℕ → ℕ → Finset ℕ}
open Marked (invN invN_mul invN_coe spin spin_norm spin_crt spin_replace phase_motion)
open Progressions (Thin)
variable {σ₀ τ₀ a₀' η₀ : ℤ} {b₀' y₁ y₂ y₃ c₂ c₃ t₄ e₃ q₀ q₁ q₂ : ℕ}
variable {F₀ G₀ U₀ V₀ : ℕ → ℂ} {K₀ L₂ R₁ Y₁ N₂ : ℝ}
open Levels (ppm ppm_pos pulse Regime)
open Progressions (Near)
open Switch (Badge lanes mem_lanes lane_pos spin_ch)
variable {n₀' q₃ : ℕ} {u₄ : ℕ → ℂ}
variable {p₃ : Badge}

theorem edge_tau (hx : Ambient X ε) (hn : (n:ℝ) ≤ X) (ha : |(a₁:ℝ)| < n)
    (hr : r ∈ upto X) : tau (edge a₁ n r) ≤ X^ε := by
  obtain ⟨hl,hu⟩ := (FreeNumerator.mem_upto hx.xp.le).mp hr
  have hp : |(a₁:ℝ)| < (n:ℝ)*r :=
    ha.trans_le (by exact_mod_cast Nat.le_mul_of_pos_right n hl)
  have he : 0 ≤ ((n:ℝ)*r)^2-(a₁:ℝ)^2 := by nlinarith [sq_abs (a₁:ℝ),abs_nonneg (a₁:ℝ)]
  have := hx.xp
  apply hx.tau_bound
  rw [edge,← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_pow,
    Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_pow,abs_of_nonneg he]
  calc
    _ ≤ ((n:ℝ)*r)^2 := sub_le_self _ (sq_nonneg _)
    _ ≤ (X*X)^2 := by gcongr
    _ = X^4 := by ring
    _ ≤ X^20 := pow_le_pow_right₀ hx.one (by decide)

theorem edge_sum (hx : Ambient X ε) (hn : (n:ℝ) ≤ X) (ha : |(a₁:ℝ)| < n) (hz : a₁ ≠ 0)
    (hq : 0 ≤ Q) (hu : Q ≤ X) (hs : ∀ q ∈ J, |(a₁:ℝ)| < q ∧ (q:ℝ) ≤ Q ∧ n.Coprime q)
    (hi : Row H I) :
    ∑ q ∈ J, ‖oscillation I a₁ n q‖ ≤ Q * X^ε * X^ε := by
  let f (q : ℕ) := (digit a₁ n q).natAbs
  have hp (q : ℕ) (h : q ∈ J) : 0 < q := by
    exact_mod_cast (abs_nonneg _).trans_lt (hs q h).1
  have hmap (q : ℕ) (h : q ∈ J) : f q ∈ upto X := by
    refine (FreeNumerator.mem_upto hx.xp.le).mpr
      ⟨digit_pos (hp q h) hz (hs q h).1 (hs q h).2.2,?_⟩
    unfold f
    rw [digit_size (hp q h)]
    exact (mul_le_of_le_one_right (by positivity) ((abs_sub_round _).trans (by norm_num))).trans
      ((hs q h).2.1.trans hu)
  have hy := hx.xp
  rw [← sum_fiberwise_of_maps_to hmap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hx.logs.harmonic
    (by linarith : X ≤ 2*X)) (by positivity : 0 ≤ Q * X^ε))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have h₀ : 0 < (r:ℝ) := by exact_mod_cast ((FreeNumerator.mem_upto hy.le).mp hr).1
  have he : (J.filter fun q => f q = r) ⊆ (edge a₁ n r).divisors := by
    intro q h
    obtain ⟨hq',rfl⟩ := mem_filter.mp h
    have hu' := ((FreeNumerator.mem_upto hy.le).mp (hmap q hq')).1
    have hh : |a₁| < (n:ℤ)*f q := by
      exact_mod_cast ha.trans_le (by exact_mod_cast Nat.le_mul_of_pos_right n hu' : (n:ℝ) ≤ n*(f q:ℝ))
    have hg : 0 < ((n:ℤ)*f q)^2-a₁^2 := by nlinarith [sq_abs a₁,abs_nonneg a₁]
    exact Nat.mem_divisors.mpr ⟨digit_mod (hp q hq') (hs q hq').2.2 _,
      Int.natAbs_ne_zero.mpr hg.ne'⟩
  have hl := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card he)).trans (edge_tau hx hn ha hr)
  refine le_trans (b:=∑ q ∈ J with f q = r, Q*(r:ℝ)⁻¹) ?_ ?_
  · refine sum_le_sum fun q h => ?_
    obtain ⟨hh,h'⟩ := mem_filter.mp h
    rw [← div_eq_mul_inv,le_div_iff₀ h₀,← h']
    exact (arc_sum (hp _ hh) hi _ _).trans (hs _ hh).2.1
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (by ring)

end
end
end Collisions.Rise

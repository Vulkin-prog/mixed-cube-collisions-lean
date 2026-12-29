module

public import MixedCube.SwBundle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Noncoincident terms with all three frequencies and the common positive weight -/

namespace Collisions.Switch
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
    {q r c d v u w p i j k l m n b g h e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
namespace Bundle
variable (h₁ : Bundle X s l' z' C p r d u v a₁ a₂ I₁ I₂)
include h₁

theorem zero (w t : ℕ) (k₁ k₂ : ℤ) :
    ‖freqSum C p r d u v a₁ a₂ I₁ I₂ w t k₁ k₂ 0‖ ≤ X^(2*s+z'/2-391*ppm) := by
  have h := h₁.basic
  have hx := h.xp
  have hc := h.full_card (show nonzero I₁ I₂ u v a₁ a₂ ⊆ I₁ ×ˢ I₂ from filter_subset ..)
  have he : 2*pulse s+(s+6*ppm) ≤ 2*s+z'/2-391*ppm := by
    have := h.pulse_small
    have hs := h.start
    have hz := h.gcd
    norm_num [ppm];linarith
  refine le_trans ?_ (h.order he)
  refine sum_price hx hc.le fun z hz => ?_
  obtain ⟨hl,hn⟩ := mem_filter.mp hz
  have hb : ((chord u v a₁ a₂ z).natAbs:ℝ) ≤ X^20 := by
    have hh := h.pitch_upper hl
    have hm := hh.trans (h.order h.punit)
    rw [Real.rpow_one] at hm
    simpa using hm.trans (le_self_pow₀ h.one (by decide : (20:ℕ) ≠ 0))
  simp only [rays,zero_mul,e_zero,one_mul,norm_mul,duet_one]
  have ht : Cover X (tau (chord u v a₁ a₂ z).natAbs) ppm := ⟨by unfold tau;positivity,h.tau_bound hb⟩
  have hm := (h.fix (c:=10) (by norm_num) (by norm_num)).mul ht hx
  exact (radial_zero h.modpos hn p r).trans
    ((h.modulus.high.mul hm hx).weaken h.one (by linarith)).le

theorem live_eq (hb : 0 < b) (hd : d ∣ b) (n w t : ℕ) (k₁ k₂ : ℤ) :
    (∑ z ∈ nonzero I₁ I₂ u v a₁ a₂, duet w k₁ k₂ z *
      sweep C p r b n d t (chord u v a₁ a₂ z)) =
    triangle (n*d) (freqSum C p r d u v a₁ a₂ I₁ I₂ w t k₁ k₂) / ((n*d:ℕ):ℂ)^2 := by
  simp_rw [sweep_eq h₁.basic.modpos hb hd h₁.cop,← mul_div_assoc,← sum_div]
  congr 1
  simp only [triangle,freqSum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem live (hb : 0 < b) (hd : d ∣ b) (hw : 0 < w) (hw' : (w:ℝ) ≤ X^ppm)
    (hr : 0 < r₀) (hlen : X^(l'-4*ppm)*r₀ ≤ ((n*d:ℕ):ℝ)) (hhi : ((n*d:ℕ):ℝ) ≤ X^jHigh s l')
    (t : ℕ) (k₁ k₂ : ℤ) :
    ‖∑ z ∈ nonzero I₁ I₂ u v a₁ a₂, duet w k₁ k₂ z *
      sweep C p r b n d t (chord u v a₁ a₂ z)‖ ≤ X^(2*s-l'+z'/2-385*ppm)/r₀ := by
  have h := h₁.basic
  have hx := h.xp
  have hp := lt_of_lt_of_le (by positivity) hlen
  have hh := triangle_norm (n:=n*d) _ (h₁.zero w t k₁ k₂)
    (fun _ hi => h₁.signed (init_row hhi hi) hw hw' t k₁ k₂ false)
    (fun _ hi => h₁.signed (init_row hhi hi) hw hw' t k₁ k₂ true)
  rw [h₁.live_eq hb hd,norm_div,norm_pow,Complex.norm_natCast]
  let a := 2*s+z'/2-391*ppm
  have hu : ‖triangle (n*d) (freqSum C p r d u v a₁ a₂ I₁ I₂ w t k₁ k₂)‖ /
      ((n*d:ℕ):ℝ)^2 ≤ 3*X^a/((n*d:ℕ):ℝ) := by
    refine (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq ?_
    unfold a
    field_simp
    ring
  refine hu.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hlen).trans ?_)
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact ((((h.fix (c:=3) (by norm_num) (by norm_num)).mul (h.pow a) hx).div (le_refl (X^(l'-4*ppm))) hx).weaken
    h.one (by unfold a;linarith [ppm_pos])).le

end Bundle

end
end
end Collisions.Switch

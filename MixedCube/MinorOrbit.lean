module

public import MixedCube.MajorOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The complementary frequencies for either the input or the central term -/

namespace Collisions.Arc
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model FourierModel Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate FourierTransform SchwartzMap Topology

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : RationalPoint}
    {Y : Series ι} {P : ℕ → ℂ} {t u v y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)}


theorem constant_nonneg (h : 0 ≤ K) : 0 ≤ constantCost K := by
  unfold constantCost;positivity

theorem plain_weight (h : Avoid X B ξ) (hu : 1 ≤ B) (hd : Data p R X U V 1 a b)
    (ho : U ≤ V) (hs : B ≤ U) (hk : 1 ≤ K) :
    ‖transformInput (input U V a b) ξ‖ ≤ constantCost K*X/√B := by
  have hb := zero_lt_one.trans_le hu
  have hx := zero_lt_one.trans_le hd.one
  have hv : Variation X K (fun _ => 1) := by
    refine ⟨by linarith,by rwa [norm_one],fun i hi => ?_⟩
    rw [sub_self,norm_zero]
    positivity
  have he := orbit_bound hd ho h hb hs hv le_rfl (fun i _ =>
    by rwa [norm_one,mul_div_cancel_right₀ _ hb.ne'])
  simpa only [weightedInput,transformInput,mul_one] using he

variable (h : Region p X B U V A C a b w₀ Ψ)
include h


theorem Region.minor (hh : Avoid X B ξ) (hs : s ∈ fractions ⌊B⌋₊) :
    ‖term (𝓕 w₀) Ψ X B (input U V a b) ξ s‖ ≤ constantCost (24*A*C)*X/√B := by
  have hb := zero_lt_one.trans_le h.pos
  have ha := h.left
  have hc := h.right
  have hx := zero_lt_one.trans_le h.data.one
  have ht := h.widths _ (mem_fractions.mp hs).1
  refine orbit_bound h.data h.order hh hb h.size (ht.variation _) le_rfl (fun i hi => ?_)
  rw [mul_div_cancel_right₀ _ hb.ne']
  obtain ⟨hl,hu⟩ := (mem_sourceBand hx.le).mp hi
  exact (ht.signal_sum hl.le (by linarith) _).2.trans (by nlinarith [mul_pos ht.bpos ht.cpos])

theorem Region.main (ξ : ℝ) :
    ‖transformInput (input U V a b) ξ -
      ∑ s ∈ closeSet ⌊B⌋₊ ξ, term (𝓕 w₀) Ψ X B (input U V a b) ξ s‖ ≤
      constantCost (49*A*C)*X/√B := by
  have ha := h.left
  have hc := h.right
  have hx := zero_lt_one.trans_le h.data.one
  have hb := zero_lt_one.trans_le h.pos
  have hm : 1 ≤ 25*A*C := one_le_mul_of_one_le_of_one_le (by linarith) hc
  by_cases hh : Avoid X B ξ
  · have hs := close_card ⌊B⌋₊ ξ
    have hu := sum_le_card_nsmul (closeSet ⌊B⌋₊ ξ)
      (fun s => ‖term (𝓕 w₀) Ψ X B (input U V a b) ξ s‖) _ (fun s hs => h.minor hh (mem_filter.mp hs).1)
    rw [nsmul_eq_mul] at hu
    refine (norm_sub_le ..).trans ((add_le_add
      (plain_weight hh h.pos h.data h.order h.size hm)
      ((norm_sum_le _ _).trans (hu.trans (mul_le_of_le_one_left
        (by unfold constantCost;positivity) (by exact_mod_cast hs))))).trans_eq ?_)
    unfold constantCost;ring
  obtain ⟨s,hs,_,hc'⟩ := levels hx hh
  have he : closeSet ⌊B⌋₊ ξ = {s} :=
    eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hs,hc'.close h.pos h.cube hs⟩,
      fun v hv => card_le_one.mp (close_card ⌊B⌋₊ ξ) v hv s (mem_filter.mpr ⟨hs,hc'.close h.pos h.cube hs⟩)⟩
  rw [he,sum_singleton]
  refine (h.major hs hc').trans ?_
  unfold constantCost
  gcongr;norm_num

end
end
end Collisions.Arc

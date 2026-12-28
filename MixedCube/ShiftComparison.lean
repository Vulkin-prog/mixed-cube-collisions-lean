module

public import MixedCube.ShiftTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Two separated points on a common reciprocal curve -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b Δ : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m a c : ℤ} {q d : ℕ} {e k : Edge} {f g : ℤ → ℝ}
variable {y : ℤ → ℝ}

namespace Bundle
variable (h : Bundle M N R T b Δ t y S q a)
include h

theorem many (hu : (l:ℝ) ≤ reach M R T (grid t q*|shift t q b|))
    {U : Finset ℤ} (hc : width M R T*reach M R T (grid t q*|shift t q b|) ≤
      (l:ℝ)*U.card) : width M R T ≤ U.card := by
  have ht := h.scale.rp
  have hv := h.reach_ok.1
  apply le_of_mul_le_mul_right _ (by linarith : 0 < reach M R T (grid t q*|shift t q b|))
  exact hc.trans ((mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg U.card)).trans_eq (mul_comm ..))

theorem far_comparison {U : Finset ℤ} (hu : U ⊆ S) (hl : 0 < l)
    (hv : (l:ℝ) ≤ reach M R T (grid t q*|shift t q b|))
    (hc : width M R T*reach M R T (grid t q*|shift t q b|) ≤ (l:ℝ)*U.card)
    (hz : ∀ i ∈ U, M < (i:ℝ)-l ∧ (i:ℝ)-l ≤ 2*M)
    {θ : ℝ} (he : ∀ i ∈ U, Near (((i:ℝ)-l)*(y i+θ)-b) (4/N)) :
    ∃ i ∈ U, ∃ j ∈ U, U.card*Real.sqrt q ≤ 4*T*((i:ℝ)-j) ∧
      grid t q*|shift t q b| * l*((i:ℝ)-j) ≤ 96*grid t q/N*M^2 := by
  have hm := h.scale.mp
  have hn := h.scale.np
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hg := h.gp
  have hw : 2*T ≤ width M R T := by
    rw [width,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) (h.scale.mB (by norm_num : (2:ℝ) ≤ 10^24)
      (by decide : 4 < 2048) (by decide : 3 ≤ 4))
  have hk := h.many hv hc
  have hp := h.scale.big
  obtain ⟨A,hA⟩ := remove_fraction (l := l) h.scale.m1 (by linarith : 12 ≤ width M R T)
    h.precision hk (fun i hi => by
      have hh := h.loc _ (hu hi)
      rw [abs_of_pos (hm.trans hh.1),abs_of_pos (hm.trans (hz i hi).1)]
      exact ⟨hh.2,(hz i hi).2⟩)
    (fun i hi => h.test_shift (hu hi) (hz i hi).2 (hm.trans (hz i hi).1) (he i hi))
    (fun _ hi => h.perturbation (hu hi) hl hv)
  obtain ⟨i,hi,j,hj,hij⟩ := h.spread hu (hw.trans hk)
  refine ⟨i,hi,j,hj,hij,?_⟩
  have hb := reciprocal_gap hm (h.loc _ (hu hi)) (h.loc _ (hu hj)) (hz i hi) (hz j hj)
    (hA i hi) (hA j hj)
  rw [abs_mul,abs_mul,abs_of_pos hg,abs_of_pos (by exact_mod_cast hl : (0:ℝ) < l)] at hb
  exact hb.trans_eq (by ring)

theorem cancellation {G : ℝ}
    (hg : 0 ≤ G)
    (hc : G*Real.sqrt q*(width M R T*reach M R T G) ≤ 4*T*(96*grid t q/N*M^2)) :
    N*G ≤ 384*T^4*R^3*(t*Real.sqrt q)*(1+T^5*R^3*G) := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hm := h.scale.mp
  have hn := h.scale.np
  have hp := Real.sqrt_pos.mpr h.qp
  rw [show (grid t q:ℝ) = t*Real.sqrt q^2 by rw [Real.sq_sqrt (Nat.cast_nonneg _),grid_cast h.pos]] at hc
  unfold width reach at hc
  field_simp at hc
  linarith

end Bundle

end
end
end Collisions.Graph

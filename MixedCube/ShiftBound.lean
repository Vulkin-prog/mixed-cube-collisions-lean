module

public import MixedCube.ShiftComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Absorption after choosing the distance continuously -/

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

theorem absorb {G : ℝ} (hg : 0 ≤ G)
    (hc : G*Real.sqrt q*(width M R T*reach M R T G) ≤ 4*T*(96*grid t q/N*M^2)) :
    N*G ≤ T^8*R^6 := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have he := h.cancellation hg hc
  have hu : 384*T^4*R^3*(t*Real.sqrt q) ≤ T^7*R^6 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h.small h.root (by positivity)
      (by positivity)) (by positivity)).trans ?_
    field_simp
    linarith [h.scale.big]
  have hv := he.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  have hb := h.scale.nB (by norm_num : (2:ℝ) ≤ 10^24)
    (by decide : 12 < 2048) (by decide : 9 ≤ 10)
  have hc' : N*G ≤ 2*T^7*R^6 := by
    linarith [mul_le_mul_of_nonneg_right hb hg]
  refine hc'.trans ?_
  field_simp
  linarith [h.scale.big]

end Bundle

theorem shift_bound (geo : Geometry M E) (he : TestEdges N b f g E)
    (h : Bundle M N R T b Δ k.2 (label f g k.1) (row M R T E k) q a) :
    N*(grid k.2 q*|shift k.2 q b|) ≤ T^8*R^6 := by
  obtain ⟨hl,hu,_⟩ := h.reach_ok
  obtain ⟨l,hv,hc⟩ := popular_length h.scale h.mass hl hu
  obtain ⟨hp,hv⟩ := mem_lengths.mp hv
  let U := common E (chosen M R T E) k l
  have hs : U ⊆ row M R T E k := filter_subset _ _
  obtain ⟨i,_,j,_,hh,hj⟩ := h.far_comparison hs hp hv hc
    (fun _ hi => ext_size geo (mem_filter.mp hi).2)
    (θ := slope f k.1 l) (fun _ hi => he.at_offset (mem_filter.mp hi).2)
  have ht := h.scale.tp
  let G := grid k.2 q*|shift k.2 q b|
  have hg : 0 ≤ G := by unfold G;positivity
  have hp' : (0:ℝ) < l := by exact_mod_cast hp
  refine h.absorb hg ?_
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ G*Real.sqrt q)).trans ?_
  change G*(l:ℝ)*((i:ℝ)-j) ≤ _ at hj
  change (U.card:ℝ)*Real.sqrt q ≤ _ at hh
  change G*Real.sqrt q*((l:ℝ)*U.card) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ G*l by positivity),
    mul_le_mul_of_nonneg_left hj ht.le]

end
end
end Collisions.Graph

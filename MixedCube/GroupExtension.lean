module

public import MixedCube.LocalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Injecting realised groups into the full positive sum -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

namespace Sheet

variable {d : ℕ} (C : Sheet d) {r r' s t : ℤ} {θ φ : ℚ}

variable [NeZero d]


theorem slots_bound {U : Finset (Label d)} {k : ℕ} (h : U ⊆ C.groups s t)
    (hk : ∀ z ∈ U, idx C.P z.1 = k) :
    ∑ z ∈ U, band C.p (C.offset s t z.1) ≤ ∑ w ∈ C.slots k, C.fee s t k w := by
  have hh (z : Label d) (hz : z ∈ U) :
      ∃ y ∈ range (C.D*k), ∃ j : ℤ,
        C.translate s t k y z.2.1 z.2.2 = C.offset s t z.1 + j := by
    rw [← hk _ hz]
    exact (C.alignment (h hz)).2
  choose! y hy hj using hh
  let f (z : Label d) := (z.2,y z)
  refine sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ => C.fee_nonneg ..)
  · intro a ha b hb he
    have hu : a.2 = b.2 := congrArg Prod.fst he
    have hv : y a = y b := congrArg Prod.snd he
    obtain ⟨i,hi⟩ := hj _ ha
    obtain ⟨j,hj'⟩ := hj _ hb
    rw [hu,hv,hj'] at hi
    have hh := near_injective (C.offset_tight (h ha)) (C.offset_tight (h hb)) (j := j-i)
      (by rw [Int.cast_sub];linarith)
    unfold offset at hh
    exact Prod.ext (Rat.cast_injective (by linarith : (a.1:ℝ) = b.1)) hu
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨mem_univ _,hy _ hz⟩
  · intro z hz
    obtain ⟨j,hj'⟩ := hj _ hz
    unfold f fee
    dsimp only
    rw [ite_eq_left (C.alignment (h hz)).1,hj',band_period]

theorem sum_kernel (s t : ℤ) :
    ∑ z ∈ C.groups s t, band C.p (C.offset s t z.1)/idx C.P z.1 ≤ C.localCost s t := by
  have hh : ∀ z ∈ C.groups s t, idx C.P z.1 ∈ Icc 1 C.K :=
    fun z hz => mem_Icc.mpr ⟨idx_pos ..,C.index_bound (C.key_angle hz)⟩
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_le_sum fun k _ => ?_
  let U := (C.groups s t).filter fun z => idx C.P z.1 = k
  have he (z : Label d) (hz : z ∈ U) : idx C.P z.1 = k := (mem_filter.mp hz).2
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (C.slots_bound (filter_subset _ _) he) (Nat.cast_nonneg k))
  rw [sum_div]
  exact sum_le_sum fun z hz => by rw [he z hz]

end Sheet

end
end
end Collisions.Pairs

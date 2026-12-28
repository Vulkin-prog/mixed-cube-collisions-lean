module

public import MixedCube.Centres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Regrouping the positive extension by endpoint pair -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

namespace Sheet

variable {d : ℕ} (C : Sheet d) {r r' s t : ℤ} {θ φ : ℚ}

variable [NeZero d]

variable {z : Label d}


def translate (s t : ℤ) (k y : ℕ) (a b : (ZMod d)ˣ) :=
  point C.D C.c C.g (s,a)-point C.D C.c C.g (t,b) - y/((C.D*k:ℕ):ℝ)

def fee (s t : ℤ) (k : ℕ) (w : ((ZMod d)ˣ × (ZMod d)ˣ) × ℕ) : ℝ :=
  if (C.P:ℤ) ∣ tag C.D (s,w.1.1)- tag C.D (t,w.1.2) then
    band C.p (C.translate s t k w.2 w.1.1 w.1.2) else 0

def slots (k : ℕ) := (univ : Finset ((ZMod d)ˣ × (ZMod d)ˣ)) ×ˢ range (C.D*k)

def localCost (s t : ℤ) :=
  ∑ k ∈ Icc 1 C.K, (∑ w ∈ C.slots k, C.fee s t k w)/k

omit [NeZero d] in
theorem fee_nonneg (s t : ℤ) (k : ℕ) (w) : 0 ≤ C.fee s t k w := by
  unfold fee; split
  · exact band_nonneg ..
  · exact le_rfl

theorem local_nonneg (s t : ℤ) : 0 ≤ C.localCost s t :=
  sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => C.fee_nonneg ..) (by positivity)

theorem local_sum :
    ∑ s ∈ C.S, ∑ t ∈ C.S, C.localCost s t = cost d C.S C.g C.c C.p C.D C.K := by
  unfold localCost cost cloud
  simp_rw [sum_comm (s := C.S) (t := Icc 1 C.K)]
  refine sum_congr rfl fun k _ => ?_
  simp only [← sum_div,transfer,states,sum_product,slots,← univ_product_univ,fee,P,translate]
  simp_rw [sum_comm (s := C.S) (t := (univ : Finset (ZMod d)ˣ))]
  rfl

theorem alignment (hz : z ∈ C.groups s t) :
    (C.P:ℤ) ∣ tag C.D (s,z.2.1)-tag C.D (t,z.2.2) ∧
    ∃ y ∈ range (C.D*idx C.P z.1), ∃ j : ℤ,
      C.translate s t (idx C.P z.1) y z.2.1 z.2.2 = C.offset s t z.1 + j := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  obtain ⟨hs,ht⟩ := C.mem_paths.mp hr
  exact ⟨same_tag (C.coord (r,s) hs) (C.coord (r,t) ht),pair_shift C.pos (C.coord (r,s) hs) (C.coord (r,t) ht) C.g⟩

omit [NeZero d] in
theorem offset_tight (hz : z ∈ C.groups s t) : |C.offset s t z.1| < 1/4 := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  exact C.tight hr

end Sheet

end
end
end Collisions.Pairs

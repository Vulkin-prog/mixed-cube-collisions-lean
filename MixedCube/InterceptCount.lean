module

public import MixedCube.Intercept
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting the hits of a monotone perturbation of a quadratic residue -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N D T w H μ b : ℝ} {S : Finset ℤ}
  {q : ℕ} {a t i j : ℤ} {f : ℤ → ℤ}

namespace Residual
variable (h : Residual M N w H μ b q a t S f)
include h

theorem bounded (hi : i ∈ S) (hj : j ∈ S) :
    (f i:ℝ)-f j ≤ 1000*q := by
  refine (h.first hi hj).trans ?_
  have ht := mul_le_mul_of_nonneg_left h.mn h.qr.le
  rw [← le_sub_iff_add_le',div_le_iff₀ h.np]
  linarith [mul_le_mul_of_nonneg_right h.q1 h.np.le,h.np]

theorem distance (hm : 8*M*|H| < |μ|) (hi : i ∈ S) (hj : j ∈ S) (he : f i = f j) :
    (i:ℝ)-j ≤ 4*w/|μ| := by
  have hp := h.qr
  have hn := h.mp
  have hu : 0 < |μ| := lt_of_le_of_lt (by positivity) hm
  have hh : |(i:ℝ)+j| ≤ 4*M := (abs_add_le ..).trans (by linarith [h.loc i hi,h.loc j hj])
  have hg := abs_sub (H*((i:ℝ)+j)+μ) (H*((i:ℝ)+j))
  rw [add_sub_cancel_left,abs_mul] at hg
  have ht : |μ| ≤ 2*|H*((i:ℝ)+j)+μ| := by
    linarith [mul_le_mul_of_nonneg_left hh (abs_nonneg H)]
  have he' := h.osc hi hj
  rw [he,sub_self,zero_add,abs_mul,abs_of_pos hp,abs_mul] at he'
  have hv : |(i:ℝ)-j| * |H*((i:ℝ)+j)+μ| ≤ 2*w :=
    le_of_mul_le_mul_left (by linarith) hp
  rw [le_div_iff₀ hu]
  linarith [mul_le_mul_of_nonneg_left ht (abs_nonneg ((i:ℝ)-j)),
    mul_le_mul_of_nonneg_right (le_abs_self ((i:ℝ)-j)) hu.le]

theorem one_class (hm : 8*M*|H| < |μ|) (x : ℤ) :
    ((S.filter fun i => residue q i = x).card:ℝ) ≤ 1001*(1+4*w/|μ|/q) := by
  let A := S.filter fun i => residue q i = x
  have hh : A ⊆ S := filter_subset _ _
  have he (i) (hi : i ∈ A) (j) (hj : j ∈ A) : residue q i = residue q j :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hc := lift_count h.qp (fun i hi => h.congr i (hh hi))
    (fun _ hi _ hj => h.bounded (hh hi) (hh hj)) he
  have hn := h.small
  have hp := h.qr
  refine le_trans (by_image f (C := 1+4*w/|μ|/q) ?_) (mul_le_mul_of_nonneg_right hc (by positivity))
  intro v _
  refine packing (fun i : ℤ => (i:ℝ)) hp (by positivity) ?_ ?_
  · intro i hi j hj
    obtain ⟨hi,h1⟩ := mem_filter.mp hi
    obtain ⟨hj,h2⟩ := mem_filter.mp hj
    exact h.distance hm (hh hi) (hh hj) (h1.trans h2.symm)
  · intro i hi j hj hn'
    exact Fibre.int_gap hn' (residue_dvd (he i (mem_filter.mp hi).1 j (mem_filter.mp hj).1))

theorem total (hm : 8*M*|H| < |μ|) (ht : (q.divisors.card:ℝ) ≤ T) :
    (S.card:ℝ) ≤ 10^6*T*(Real.sqrt q+q*M/N)+
      10^6*T*(Real.sqrt q+q*M*|μ|)*(4*w/|μ|/q) := by
  have hn := h.small
  have hp := h.qr
  have ht' := (Nat.cast_nonneg _).trans ht
  have hs : (1:ℝ) ≤ Real.sqrt q := Real.one_le_sqrt.mpr h.q1
  have hu := mul_le_mul_of_nonneg_left hs ht'
  have hx := h.mp
  have hy := h.np
  have hc := by_image (residue q) (s := S) (fun x _ => h.one_class hm x)
  rw [← mul_assoc,mul_add,mul_one] at hc
  refine hc.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · have he := (classes h.qp h.cop (by positivity) h.congr (fun _ hi _ hj => h.first hi hj)).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [show (96:ℝ)*q*M/N = 96*(q*M/N) by ring] at he
    linarith [show 0 ≤ T*(q*M/N) by positivity]
  · have he := (classes h.qp h.cop (by positivity) h.congr (fun _ hi _ hj => h.second hi hj)).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))
    linarith [show 0 ≤ T*q*M*|μ| by positivity]

end Residual

end
end
end Collisions.Graph

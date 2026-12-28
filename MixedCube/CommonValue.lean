module

public import MixedCube.ApproxEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Small left intervals force the same product fraction on the whole graph -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b Δ : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m a c : ℤ} {q d : ℕ} {e k : Edge} {f g : ℤ → ℝ}

theorem rat_close {A B : ℝ} {u v : ℚ} (hn : 0 < N) (hs : 2*B*A < N)
    (hu : (u.den:ℝ) ≤ A ∧ (u.den:ℝ)*(1+N*|b-u|) ≤ B)
    (hv : (v.den:ℝ) ≤ A ∧ (v.den:ℝ)*(1+N*|b-v|) ≤ B) : u = v := by
  have hb : 0 ≤ B := le_trans (by positivity) hu.2
  have hit (x y : ℚ) (hx : (x.den:ℝ)*(1+N*|b-x|) ≤ B) (hy : (y.den:ℝ) ≤ A) :
      |b-x| * x.den*y.den*N ≤ B*A := by
    have hu' := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg y.den)
    linarith [mul_le_mul_of_nonneg_left hy hb,show (0:ℝ) ≤ x.den*(y.den:ℝ) by positivity]
  apply rat_gap
  apply lt_of_mul_lt_mul_right _ hn.le
  have he : |(u:ℝ)-v| ≤ |b-u|+|b-v| := by
    rw [show (u:ℝ)-v = (b-v)-(b-u) by ring,add_comm]
    exact abs_sub ..
  have hg := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (u.den:ℝ)*v.den*N)
  linarith [hit u v hu.2 hv.1,hit v u hv.2 hu.1]

theorem Scale.common_range (h : Scale M N R T) (hm : M ≤ T^64*R^9) :
    2*(T^9*R^6)*(T^6*R^5) < N := by
  have ht := h.tp
  have hr := h.rp
  have hn := h.np
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ T^64*R^9)
  have he := (h.xB (by norm_num : (3:ℝ) ≤ 10^24)
    (by decide : 79 < 4096) (by decide : 20 ≤ 20)).trans (mul_le_mul_of_nonneg_right hm hn.le)
  linarith [show 0 < T^79*R^20 by positivity]

variable {Q : Edge → ℕ}

namespace OpenData
variable (h : OpenData M N R T b f g E Q)
include h

theorem has_edge : (chosen M R T E).Nonempty :=
  card_pos.mp (by exact_mod_cast (div_pos (pow_pos h.scale.mp 2)
    (mul_pos (by norm_num) h.scale.rp)).trans_le h.total)

theorem agree (hm : M ≤ T^64*R^9) (he : e ∈ chosen M R T E) :
    ∀ z ∈ chosen M R T E, value Q b (key E z) = value Q b (key E e) :=
  fun _ hz => rat_close h.scale.np (h.scale.common_range hm) (h.amount hz) (h.amount he)

theorem tau (he : e ∈ chosen M R T E) :
    (((value Q b (key E e)).den.divisors.card):ℝ) ≤ T := by
  apply h.scale.budget.tau
  refine (h.amount he).1.trans (le_trans ?_ ((le_mul_of_one_le_left h.scale.np.le h.scale.m1).trans
    (le_self_pow₀ h.scale.budget.scale (by decide))))
  simpa using h.scale.nB (by norm_num : (1:ℝ) ≤ 10^24)
    (by decide : 6 < 2048) (by decide : 5 ≤ 10)

theorem rows (k : Edge) :
    (((chosen M R T E).filter fun z => key E z = k).card:ℝ) *
      Real.sqrt (value Q b k).den ≤ 4*T*M*(k.2.natAbs.gcd (value Q b k).den:ℝ) := by
  have hc : ((chosen M R T E).filter fun z => key E z = k).card = (row M R T E k).card :=
    (card_image_of_injOn (f := diff) (fun _ hi _ hj =>
      diff_inj (mem_filter.mp hi).2 (mem_filter.mp hj).2)).symm
  rw [hc]
  have ht := h.scale.tp
  have hx := h.scale.mp
  by_cases hn : (row M R T E k).Nonempty
  · obtain ⟨a,hb⟩ := h.pair k hn
    have hf := shared_factor hb.approx.pos (value Q b k).den_pos (rounded_dvd k.2 (Q k) b)
    refine (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm,mul_comm (4*T*M)]
    exact mul_le_mul_of_nonneg_left hb.row_bound (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul]
    positivity

end OpenData

end
end
end Collisions.Graph

module

public import MixedCube.CommonLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # One rational line and a common grid for an entire row -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

structure Bundle (M N R T b Δ : ℝ) (t : ℤ) (y : ℤ → ℝ) (S : Finset ℤ)
    (q : ℕ) (a : ℤ) : Prop extends Pair M N b Δ t y S where
  scale : Scale M N R T
  pos : 0 < t
  small : (t:ℝ) ≤ 100000*R
  mass : quota M R T ≤ S.card
  approx : Line R T Δ q a
  close : ∀ i ∈ S, Near (t*y i-((i:ℝ)-t)*(a/q)) (1/(1000*q*M))

def grid (t : ℤ) (q : ℕ) := t.natAbs*q

def tick (t : ℤ) (q : ℕ) (y : ℝ) := round (grid t q*y)
def shift (t : ℤ) (q : ℕ) (b : ℝ) := b-(tick t q b:ℝ)/grid t q

variable {M N R T b Δ : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m a c : ℤ} {q d : ℕ} {e k : Edge} {f g : ℤ → ℝ}

theorem bundle_exists (h : Scale M N R T) (geo : Geometry M E) (he : TestEdges N b f g E)
    (hi : m ∈ row M R T E k) :
    ∃ (q : ℕ) (a : ℤ), Bundle M N R T b (slope f k.1 k.2) k.2
      (label f g k.1) (row M R T E k) q a := by
  obtain ⟨hk,ht,hn⟩ := row_good h geo hi
  obtain ⟨q,a,ha,_⟩ := line_exists h geo he hi
  refine ⟨q,a,support_pair h geo he chosen_useful k,h,ht,
    (le_abs_self _).trans (Plane.mem_axis.mp (mem_product.mp hk).2),hn,ha,?_⟩
  intro i hi
  obtain ⟨d,c,hc,hu⟩ := line_exists h geo he hi
  obtain ⟨rfl,rfl⟩ := ha.unique hc
  exact hu

theorem grid_cast (ht : 0 < t) (q : ℕ) : (grid t q:ℝ) = t*(q:ℝ) := by
  rw [grid,Nat.cast_mul,← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos ht]

theorem tick_of_close {x : ℝ} (h : |(grid t q:ℝ)*x-m| < 1/2) : tick t q x = m := by
  obtain ⟨h1,h2⟩ := abs_lt.mp h
  exact round_eq_iff.mpr ⟨by linarith,by linarith⟩

variable {y : ℤ → ℝ}
namespace Bundle
variable (h : Bundle M N R T b Δ t y S q a)
include h

theorem qp : 0 < (q:ℝ) := by exact_mod_cast h.approx.pos
theorem tp : 0 < (t:ℝ) := by exact_mod_cast h.pos
theorem gp : 0 < (grid t q:ℝ) := by rw [grid_cast h.pos];exact mul_pos h.tp h.qp
theorem g1 : 1 ≤ (grid t q:ℝ) := by
  exact_mod_cast (show 1 ≤ grid t q from (Nat.cast_pos (α := ℝ)).mp h.gp)
theorem small_grid : (grid t q:ℝ) ≤ T^5*R^7 := by
  have hr := h.scale.rp
  have ht := h.scale.tp
  rw [grid_cast h.pos]
  refine (mul_le_mul h.small h.approx.size h.qp.le (by positivity)).trans ?_
  field_simp
  linarith [h.scale.big]

theorem cost : 4*(grid t q:ℝ)/N ≤ 1/1000 := by
  have hn := h.scale.np
  rw [div_le_div_iff₀ hn (by norm_num)]
  linarith [h.small_grid,h.scale.nB (by norm_num : (4000:ℝ) ≤ 10^24)
    (by decide : 5 < 2048) (by decide : 7 ≤ 10)]

theorem tick_info (hi : m ∈ S) :
    |(grid t q:ℝ)*y m-tick t q (y m)| ≤ 1/(1000*M) ∧
    (q:ℤ) ∣ tick t q (y m)-a*(m-t) := by
  obtain ⟨z,hz⟩ := h.close m hi
  have hp := h.qp
  have hm := h.scale.mp
  have he : |(grid t q:ℝ)*y m-((a*(m-t)+q*z:ℤ):ℝ)| ≤ 1/(1000*M) := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hz hp.le).trans_eq ?_)
    · rw [grid_cast h.pos,← abs_of_pos hp,← abs_mul,abs_of_pos hp]
      congr 1
      push_cast
      field_simp
      ring
    · field_simp
  have hv : 1/(1000*M) < 1/2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)];linarith [h.scale.m1]
  rw [tick_of_close (he.trans_lt hv)]
  exact ⟨he,z,by ring⟩

end Bundle

end
end
end Collisions.Graph

module

public import MixedCube.ProductEcho
public import MixedCube.TwoLeft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The terminal bilinear estimate, with the two sets of exceptional steps -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Fact p.Prime] {c u v ξ η : ZMod p} {α β : Fin 3 → ZMod p}

theorem safe_le (α : Fin 3 → ZMod p) (u : ZMod p) :
    ((safeSet α u).card:ℝ) ≤ p := by
  exact_mod_cast (card_le_univ _).trans (by rw [ZMod.card])

def residual (c : ZMod p) (α β : Fin 3 → ZMod p) (u v : ZMod p) (t : Fin 2 → ZMod p) :=
  echo c α β (u+t 0) (v+t 1)

theorem echo_good (hc : c ≠ 0) (ha : Isolated α) (hb : Isolated β) (u v : ZMod p) :
    Capped 0 (residual c α β u v) (8/√(p:ℝ)) := by
  intro W hw
  obtain ⟨f,g,hf,hg,he⟩ := two_left W hw (fun i j => echo c α β (u+i) (v+j))
  change boxTestCorrelation (residual c α β u v) W = _ at he
  rw [pow_zero,pow_one,he,ZMod.card,norm_div,norm_div,Complex.norm_natCast,echo_sum_on]
  have hp := (Fact.out : p.Prime).pos
  have hh := eight c hc (safeSet α u) (safeSet β v) (fun i => alternating α (u+i))
    (fun j => alternating β (v+j)) f g (fun i _ => hf i) (fun j _ => hg j)
    (isolated_bound ha u) (isolated_bound hb v)
  have ht := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (safe_le α u) (by positivity))
      (safe_le β v) (by positivity) (by positivity)) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,div_pow,div_pow,Real.sq_sqrt (by positivity)]
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ht (by positivity))
    (by positivity)).trans_eq (by field_simp;norm_num)

theorem echo_all (hc : c ≠ 0) (α β : Fin 3 → ZMod p) (u v : ZMod p) :
    Capped 0 (residual c α β u v) (8/√(p:ℝ) + collisions α + collisions β) := by
  intro W hw
  have ha := weight_nonneg α
  have hb := weight_nonneg β
  have ht : 0 ≤ 8/√(p:ℝ) := by positivity
  by_cases h : Isolated α ∧ Isolated β
  · exact (echo_good hc h.1 h.2 u v _ hw).trans (by linarith)
  have hs : 1 ≤ 8/√(p:ℝ) + collisions α + collisions β := by
    rcases not_and_or.mp h with h|h
    · linarith [bad_weight h]
    · linarith [bad_weight h]
  rw [pow_zero,pow_one,boxTestCorrelation]
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect (fun t _ => ?_)).trans ((Fintype.expect_const (1:ℝ)).le.trans hs))
  rw [norm_mul,norm_prod]
  exact unit_mul (echo_bound _ _ _ _ _) (by positivity)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hw.1 i t))

end
end
end Collisions.Axes

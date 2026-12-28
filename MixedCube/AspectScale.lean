module

public import MixedCube.ConstantScale
public import MixedCube.OscillationScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Keeping the content in the aspect ratio and in the area -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}

variable {f : ℝ} {a₁ a₂ : ℝ} {i : Fin F.levels}


structure Aspect (F : Tube) (L Y M U : ℝ) (p c : ℕ) : Prop where
  positive : 0 < M
  size : M^2 ≤ L*Y^2
  prime : (p:ℝ) ≤ U*M
  content : 0 < c
  low : (c:ℝ) ≤ L^2
  ratio : F.width/F.inner ≤ U*c/L
  area : F.outer ≤ U*L*M/c

theorem Aspect.geometry (a : Aspect F L Y M U p c) (hl : 1 ≤ L) (hu : 1 ≤ U) :
    F.width/F.inner*(F.outer+(p:ℝ))^2 ≤ 4*U^3*L^2*Y^2 := by
  have hc : (1:ℝ) ≤ c := by exact_mod_cast a.content
  have hc' : (0:ℝ) < c := by linarith
  have ht := zero_lt_one.trans_le hl
  have hv := zero_lt_one.trans_le hu
  have hm := a.positive
  have hb : (c:ℝ)*(F.outer+(p:ℝ))^2 ≤ 4*U^2*L^2*M^2 := by
    have hh : (c:ℝ)*F.outer^2 ≤ U^2*L^2*M^2 := by
      have := F.outer_pos
      calc
        _ ≤ (c:ℝ)*(U*L*M/c)^2 := by gcongr;exact a.area
        _ = U^2*L^2*M^2/c := by field_simp
        _ ≤ _ := div_le_self (by positivity) hc
    have hh' : (c:ℝ)*(p:ℝ)^2 ≤ U^2*L^2*M^2 := by
      refine (mul_le_mul a.low (pow_le_pow_left₀ (by positivity) a.prime 2)
        (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    linarith [mul_nonneg hc'.le (sq_nonneg (F.outer-(p:ℝ)))]
  calc
    _ ≤ U*c/L*(F.outer+(p:ℝ))^2 := mul_le_mul_of_nonneg_right a.ratio (sq_nonneg _)
    _ = U/L*((c:ℝ)*(F.outer+(p:ℝ))^2) := by ring
    _ ≤ U/L*(4*U^2*L^2*(L*Y^2)) := mul_le_mul_of_nonneg_left (hb.trans
      (mul_le_mul_of_nonneg_left a.size (by positivity))) (by positivity)
    _ = _ := by field_simp

variable [Fact p.Prime]

theorem flat_uniform (h : Reserve L Y U) (a : Aspect F L Y M U p c)
    (hp : (p:ℝ) ≤ Y^20) (hn : (n:ℝ) ≤ Y^10)
    (hu : Zero.two Q ≤ U^2/L^20) (hd : ((Q.a 3).den:ℝ) ≤ L^4)
    (hk : F.gates.card+2 ≤ 1024) (hj : L^20 ≤ (j:ℝ)) (hj' : (j:ℝ) ≤ Y^20) :
    flatCost F Q n j U ≤ U^12*(Y^2/L^16) := by
  have hi := F.inner_pos
  have hw := F.width_pos
  have ht := h.pos
  have hv := h.counts.pos
  have hb := primitive_cost h hp hn hu F.outer_pos.le hd hk hj hj'
  calc
    _ ≤ 3*F.width * (3546*U^8*(F.outer+(p:ℝ))^2/L^18 / F.inner) := by
      unfold flatCost;gcongr
    _ = (3*3546*U^8/L^18)*(F.width/F.inner*(F.outer+(p:ℝ))^2) := by ring
    _ ≤ (3*3546*U^8/L^18)*(4*U^3*L^2*Y^2) :=
      mul_le_mul_of_nonneg_left (a.geometry h.one h.counts.one) (by positivity)
    _ = 42552*U^11*(Y^2/L^16) := by field_simp;ring
    _ ≤ _ := by
      rw [show (12:ℕ) = 11+1 by rfl,pow_succ' U 11]
      gcongr
      linarith [h.ample]

theorem tail_uniform (h : Reserve L Y U) (hf : Smooth F L) :
    tailCost F L ≤ U*(Y^2/L^16) := by
  have ht := h.pos
  have hv := h.counts.pos
  have ho := F.outer_pos
  calc
    _ ≤ U*(L^4802)^2*(1/L^1100) := by
      unfold tailCost;gcongr
      · linarith [h.ample]
      · exact hf.box
    _ = U*(Y^2/L^16)/L^1080 := by rw [h.scale];field_simp
    _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ h.one)

end
end
end Collisions.Determinant

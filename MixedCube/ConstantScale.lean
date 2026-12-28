module

public import MixedCube.ScaleReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Extracting two full uniformity savings from the constant mode -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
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


variable [Fact p.Prime]

theorem complete_fee (h : Reserve L Y U) (hp : (p:ℝ) ≤ Y^20) :
    fee p (Zero.radius p) ≤ 7*U := by
  have hh := (h.fee_le hp).trans h.log_le
  have hn := Fact.out (p := p.Prime)
  have he : 3*Zero.radius p / p ≤ 3 := by
    rw [div_le_iff₀ (by exact_mod_cast hn.pos : 0 < (p:ℝ))]
    exact mul_le_mul_of_nonneg_left (Zero.radius_upper p) (by norm_num)
  unfold fee
  linarith [h.counts.one]

theorem complete_tiled (h : Reserve L Y U) (hp : (p:ℝ) ≤ Y^20)
    (hn : (n:ℝ) ≤ Y^10) (hu : Zero.two Q ≤ U^2/L^20) :
    Zero.cost Q n R ≤ 441*U^5*(R+(p:ℝ))^2/L^20 := by
  have hh := h.over hn (by decide : 12 ≤ 1024)
  have ht := h.pos
  have hv := h.counts.pos
  have hp₀ : (0:ℝ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  have ha := Zero.two_nn Q
  have hf : 0 ≤ fee p (Zero.radius p) := by
    have := Real.log_nonneg (by exact_mod_cast (Fact.out (p := p.Prime)).one_le : (1:ℝ) ≤ p)
    unfold fee Zero.radius Sampling.Arc.fee
    positivity
  calc
    _ ≤ 9*(R/(p:ℝ)+1)^2*(U*((7*U)^2*(p:ℝ)^2)*(U^2/L^20)) := by
      unfold Zero.cost Zero.basic Zero.ticket
      have := zero_le_one.trans (one_le_overhead n)
      gcongr
      exact complete_fee h hp
    _ = _ := by field_simp;ring

theorem primitive_cost (h : Reserve L Y U) (hp : (p:ℝ) ≤ Y^20)
    (hn : (n:ℝ) ≤ Y^10) (hu : Zero.two Q ≤ U^2/L^20) (hr : 0 ≤ R)
    (hd : ((Q.a 3).den:ℝ) ≤ L^4) (hk : k ≤ 1024) (hj : L^20 ≤ (j:ℝ))
    (hj' : (j:ℝ) ≤ Y^20) :
    Zero.bill Q n k j R U ≤ 3546*U^8*(R+(p:ℝ))^2/L^18 := by
  have ht := h.pos
  have hv := h.counts.pos
  have hs : √((Q.a 3).den:ℝ) ≤ L^2 := by rw [Real.sqrt_le_iff]; exact ⟨sq_nonneg _,by rw [← pow_mul];exact hd⟩
  have hh := h.harmonic hj'
  have := harmonic_nn j
  have hn' := Zero.cost_nn Q n R
  have hl := h.over hn hk
  unfold Zero.bill
  calc
    _ ≤ U*(441*U^5*(R+(p:ℝ))^2/L^20 * (8*L^2*U*U)) +
        18*U^8*(R+(p:ℝ))^2/L^18 := by
      refine add_le_add ?_ ?_
      · gcongr;exact complete_tiled h hp hn hu
      refine div_le_div₀ (by positivity) ?_ (by positivity)
        ((pow_le_pow_right₀ h.one (by decide : 18 ≤ 20)).trans hj)
      refine mul_le_mul (le_mul_of_one_le_right (by norm_num)
        (one_le_pow₀ h.counts.one)) ?_ (by positivity) (by positivity)
      gcongr;exact le_add_of_nonneg_right (by positivity)
    _ = _ := by field_simp;ring

end
end
end Collisions.Determinant

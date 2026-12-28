module

public import MixedCube.MinorSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # A weighted Cauchy inequality with exact expansion over ordered pairs -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}


variable [DecidableEq κ] {I₄ : Finset κ}

theorem weighted_expansion (key : ι → κ) (hh : ∀ i ∈ s₀, key i ∈ I₄)
    (r : κ → ℝ) (v : ι → ℂ) :
    ∑ z ∈ matching s₀ key, (r (key z.1):ℂ)*doubled v z =
      ((∑ a ∈ I₄, r a*‖∑ i ∈ s₀ with key i = a, v i‖^2:ℝ):ℂ) := by
  have ha (z : ι × ι) (hz : z ∈ matching s₀ key) : key z.1 ∈ I₄ :=
    hh _ (mem_matching.mp hz).1
  rw [← sum_fiberwise_of_maps_to ha,Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  have he : ((matching s₀ key).filter fun z => key z.1 = a) =
      (s₀.filter fun i => key i = a) ×ˢ (s₀.filter fun i => key i = a) := by
    ext z
    simp only [mem_filter,mem_matching,mem_product]
    exact ⟨fun ⟨⟨hx,hy,hxy⟩,he⟩ => ⟨⟨hx,he⟩,hy,hxy.symm.trans he⟩,
      fun ⟨⟨hx,ha⟩,hy,hb⟩ => ⟨⟨hx,hy,ha.trans hb.symm⟩,ha⟩⟩
  rw [he,sum_product,Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => by simp only [doubled,(mem_filter.mp hi).2]

omit [DecidableEq κ] in
theorem weighted_cs (r : κ → ℝ) (hr : ∀ a ∈ I₄, 0 < r a)
    (u v : κ → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) :
    ‖∑ a ∈ I₄, u a*v a‖^2 ≤
      (∑ a ∈ I₄, (r a)⁻¹)*(∑ a ∈ I₄, r a*‖v a‖^2) := by
  let f (a : κ) := (√(r a))⁻¹
  let g (a : κ) := √(r a)*‖v a‖
  refine le_trans ?_ ((sum_mul_sq_le_sq_mul_sq I₄ f g).trans_eq ?_)
  · refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum ?_)) _
    intro a ha
    rw [norm_mul,show f a*g a = ‖v a‖ from inv_mul_cancel_left₀
      (Real.sqrt_pos.mpr (hr a ha)).ne' _]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu a)
  exact congrArg₂ (· * ·) (sum_congr rfl fun a ha => by
    rw [show f a = (√(r a))⁻¹ from rfl,inv_pow,Real.sq_sqrt (hr a ha).le])
    (sum_congr rfl fun a ha => by dsimp only [g];rw [mul_pow,Real.sq_sqrt (hr a ha).le])

theorem square_weighted (key : ι → κ) (r : κ → ℝ) (hr : ∀ i ∈ s₀, 0 < r (key i))
    (ht : ∑ a ∈ s₀.image key, (r a)⁻¹ ≤ M)
    (u : κ → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (v : ι → ℂ) :
    ‖∑ i ∈ s₀, u (key i)*v i‖^2 ≤ M *
      ‖∑ z ∈ matching s₀ key, (r (key z.1):ℂ)*doubled v z‖ := by
  have hh (i) (hi : i ∈ s₀) := mem_image_of_mem key hi
  have hp (a) (ha : a ∈ s₀.image key) : 0 < r a := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hr _ hi
  rw [grouped key hh,weighted_expansion key hh,Complex.norm_real,Real.norm_eq_abs]
  exact (weighted_cs r hp u _ hu).trans (le_trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (sum_nonneg fun a ha => inv_nonneg.mpr (hp a ha).le))
    (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))

end
end
end Collisions.Bilinear

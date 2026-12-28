module

public import MixedCube.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Recovering both coordinate pairs and the Bézout equation -/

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

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}

namespace seen
variable (h₁ : seen w G R d π₁)
include h₁


theorem dne : d ≠ 0 := by obtain ⟨_,hz,rfl,_⟩ := h₁;exact hz.dne
theorem den : π₁.minor ≠ 0 := by obtain ⟨_,hz,_,rfl⟩ := h₁;exact hz.den
theorem factor : π₁.minor = π₁.ell*d := by
  obtain ⟨_,hz,rfl,rfl⟩ := h₁;exact hz.minor_eq.2
theorem gp : 0 < π₁.g := by obtain ⟨_,hz,_,rfl⟩ := h₁;exact hz.fst.gp
theorem lp : 0 < π₁.ell := by obtain ⟨_,hz,_,rfl⟩ := h₁;exact hz.fst.lp
theorem independent : det π₁.first π₁.last ≠ 0 := by
  obtain ⟨_,hz,_,rfl⟩ := h₁;exact hz.independent
theorem divstep : G ≤ (π₁.g:ℝ) := by
  obtain ⟨z,hz,_,rfl⟩ := h₁
  change G ≤ (z.1.g:ℝ)
  rw [← abs_of_pos (Int.cast_pos.mpr hz.fst.gp)]
  exact (mem_part.mp hz.left).2.2.1.1

theorem inverse_X (h : Reads π₁ d Z X v₄) :
    π₁.ell*X.1 = π₁.left.j*v₄.s+π₁.left.r*v₄.v ∧
    π₁.ell*X.2 = π₁.right.j*v₄.s+π₁.right.r*v₄.v := by
  have he := h₁.factor
  have hs := h.s
  have hv := h.vEq
  simp only [Pattern.minor,Pattern.cross,det,Pattern.offsets] at he hs hv
  constructor <;> apply mul_left_cancel₀ h₁.dne
  · linear_combination -X.1*he + π₁.left.j*hs + π₁.left.r*hv
  linear_combination -X.2*he + π₁.right.j*hs + π₁.right.r*hv

theorem inverse_Z (h : Reads π₁ d Z X v₄) :
    Z.1 = π₁.left.j*v₄.t+π₁.left.r*v₄.u ∧
    Z.2 = π₁.right.j*v₄.t+π₁.right.r*v₄.u := by
  have ht := h.t
  have hu := h.u
  constructor <;> apply mul_left_cancel₀ h₁.den <;>
    simp only [Pattern.minor,Pattern.cross,det,Pattern.offsets] at ht hu ⊢
  · linear_combination π₁.left.j*ht + π₁.left.r*hu
  linear_combination π₁.right.j*ht + π₁.right.r*hu

theorem bezout (h : Reads π₁ d Z X v₄) (he : det X Z = w.a*d) :
    v₄.s*v₄.u-v₄.t*v₄.v = w.a := by
  apply mul_left_cancel₀ (mul_ne_zero h₁.dne h₁.den)
  have hc : π₁.cross X*det π₁.offsets Z-π₁.cross Z*det π₁.offsets X =
      det X Z * π₁.minor := by
    simp only [Pattern.cross,Pattern.offsets,Pattern.minor,det]
    ring
  rw [h.s,h.u,h.vEq,h.t,he] at hc
  linear_combination hc

theorem inverse_n (h : Reads π₁ d Z X v₄) :
    v₄.s*π₁.left.p-v₄.t*π₁.ell = π₁.left.r*v₄.n.1 ∧
    v₄.s*π₁.right.p-v₄.t*π₁.ell = π₁.right.r*v₄.n.2 := by
  have ha := h.n
  have hb := h.n'
  simp only [diffAt,h.s,h.t,h₁.factor] at ha hb
  constructor <;> apply mul_left_cancel₀ h₁.dne
  · linear_combination ha
  linear_combination hb

theorem inverse_y (h : Reads π₁ d Z X v₄) :
    π₁.left.p*v₄.y.1 = π₁.left.k*v₄.t+π₁.left.r*v₄.u ∧
    π₁.right.p*v₄.y.2 = π₁.right.k*v₄.t+π₁.right.r*v₄.u := by
  obtain ⟨ha,hb⟩ := row_eval _ _ h.t
  obtain ⟨hl,hr⟩ := h₁.inverse_Z h
  constructor <;> apply mul_left_cancel₀ h₁.den
  · rw [← mul_assoc,← h.y,ha,hl];ring
  rw [← mul_assoc,← h.y',hb,hr];ring

end seen

end
end
end Collisions.Bilinear

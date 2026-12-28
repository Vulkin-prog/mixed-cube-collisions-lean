module

public import MixedCube.FitTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Matching the selected integer frames with the exact region -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column Determinant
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

variable {θ θ₁ θ₂ : Packet} {σ₀ σ₁ : (Bool × Bool) × (Bool × Bool)} {x y : Point}
    {B₁ B₂ : Finset (Point × Point)}

variable {φ φ₁ φ₂ : (ℕ × ℕ) × (ℕ × ℕ)} {f₁ f₂ : ℕ × ℕ}
    {d₁ d₂ d₃ d₄ : ℕ}

variable {M₀ : ℕ} {S₀ T₀ : Point → Point → Prop} {W₀ : Point → Point → ℂ}
  {α β : Point} {a₁ a₂ a₃ a₄ : ℤ}

variable {v₀ : (ZMod M₀)ˣ} {τ : Residue M₀} {E₀ : Finset (Residue M₀)}

variable {Q₁ Q₂ : Quad p₀} {i i₁₀ : Fin 4} {e₁₀ : Equiv.Perm (Fin 4)}

variable {Γ Γ₁ Γ₂ : Finset Gate} {gate₀ : Gate} {F₂₀ : Tube}
  {P₁ P₂ P₃ : Point → Point → Prop} {b₅ b₆ b₇ : ℕ}

namespace Present
variable (h₃ : Present w G R θ)
include h₃


theorem check_iff : checks θ φ x X ↔
    (held θ θ.tags.1 x X ∧ Arithmetic θ.tags.1 (θ.one x X) ∧ divides₂ φ.1 (θ.one x X)) ∧
    (held θ θ.tags.2 x X ∧ Arithmetic θ.tags.2 (θ.two x X) ∧ divides₂ φ.2 (θ.two x X)) := by
  rw [checks,h₃.left.congruence_iff,h₃.right.congruence_iff];rfl

theorem selected_iff (h₀ : Band w G R J) (h₂ : Encloses w θ Γ) :
    z₉ ∈ selected w θ φ ↔ z₉ ∈ region (h₃.tube h₂) (w.L^4802) ∧
      checks θ φ z₉.1 z₉.2 ∧ supportedY w (θ.one z₉.1 z₉.2) ∧ supportedY w (θ.two z₉.1 z₉.2) := by
  rw [selected,mem_filter,h₃.mem_arena,(h₃.room h₀ h₂).mem,h₃.check_iff]
  constructor
  · rintro ⟨h,ha,hb⟩
    exact ⟨⟨h.prim,h.det_eq,(h₂.iff_windows _ _ h.in₁ h.in₂).mpr ⟨h.win₁,h.win₂⟩⟩,
      ⟨⟨h.in₁,h.ar₁,ha⟩,h.in₂,h.ar₂,hb⟩,h.y₁,h.y₂⟩
  rintro ⟨⟨hp,hd,hw⟩,⟨⟨ha,hb,hc⟩,he,hf,hg⟩,hi,hj⟩
  obtain ⟨hx,hy⟩ := (h₂.iff_windows _ _ ha he).mp hw
  exact ⟨⟨hp,hd,ha,he,hb,hf,hx,hy,hi,hj⟩,hc,hg⟩

omit h₃ in
theorem argument_support (hf : Controlled w F) (hn : θ.weight F z₉ ≠ 0) :
    supportedY w (θ.one z₉.1 z₉.2) ∧ supportedY w (θ.two z₉.1 z₉.2) := by
  have hh (v : Values) (h : Packet.eval F v ≠ 0) : supportedY w v := by
    exact ⟨(hf.2 _ (fun he => h (by simp [Packet.eval,he]))).1,
      (hf.2 _ (fun he => h (by simp [Packet.eval,he]))).1⟩
  exact ⟨hh _ (left_ne_zero_of_mul hn),hh _ (fun h => hn (by simp [Packet.weight,h]))⟩

variable [Fact p₀.Prime] (h₇ : Uniform w p₀ F)
include h₇

theorem checked_product (e : Equiv.Perm (Fin 4)) (z : Point × Point) (φ : (ℕ × ℕ) × (ℕ × ℕ)) :
    weightW θ φ z.1 z.2 * ((h₃.quad h₇ e).multiple θ.c).weight z.1 =
      if checks θ φ z.1 z.2 then θ.weight F z else 0 := by
  unfold weightW indicator
  split
  next h =>
    obtain ⟨ha,hb⟩ := h₃.check_iff.mp h
    rw [one_mul];exact h₃.quad_eval h₇ e ha.1 hb.1
  rw [zero_mul]

theorem selected_eq (h₀ : Band w G R J) (h₂ : Encloses w θ Γ) (e : Equiv.Perm (Fin 4))
    (φ : (ℕ × ℕ) × (ℕ × ℕ)) :
    ∑ z ∈ selected w θ φ, θ.weight F z =
      sharpSum (h₃.tube h₂) (w.L^4802) (weightW θ φ) ((h₃.quad h₇ e).multiple θ.c) := by
  rw [sharpSum]
  simp_rw [h₃.checked_product h₇ e]
  rw [← sum_filter]
  refine sum_subset (fun z hz => mem_filter.mpr
    ⟨((h₃.selected_iff h₀ h₂).mp hz).1,((h₃.selected_iff h₀ h₂).mp hz).2.1⟩) ?_
  intro z hz hn
  obtain ⟨ha,hb⟩ := mem_filter.mp hz
  by_contra ht
  exact hn ((h₃.selected_iff h₀ h₂).mpr ⟨ha,hb,argument_support h₇.control ht⟩)

end Present

end
end
end Collisions.Bilinear

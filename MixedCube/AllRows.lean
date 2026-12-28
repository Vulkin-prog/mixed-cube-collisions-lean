module

public import MixedCube.RecoveredMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # An exact finite set of rows with the modulus condition on the outside -/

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


def coarse (w : Stage) := (dyad w.Q ×ˢ dyad w.N ×ˢ dyad w.M ×ˢ w.pool).image pack

def rows (w : Stage) :=
  (((coarse w ×ˢ coarse w).image Row.reduce).filter (Row.Valid w))

@[simp] theorem mem_rows : o ∈ rows w ↔ o.Valid w := by
  refine ⟨fun ho => (mem_filter.mp ho).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  refine mem_image.mpr ⟨o.back,mem_product.mpr ⟨?_,?_⟩,h.reduce_back⟩
  · exact mem_image.mpr ⟨(o.g*o.s,o.n,o.m,o.p),
      mem_product.mpr ⟨h.q,mem_product.mpr ⟨h.n,mem_product.mpr ⟨h.m,h.p⟩⟩⟩,rfl⟩
  exact mem_image.mpr ⟨(o.g*o.t,o.n,o.y,o.l),
    mem_product.mpr ⟨h.q',mem_product.mpr ⟨h.n,mem_product.mpr ⟨h.y,h.l⟩⟩⟩,rfl⟩

def phases (w : Stage) (γ : ℤ → ℂ) (z : ℤ × ℤ × ℤ × ℤ) :=
  let q := z.1*z.2.1
  let t := z.1*z.2.2.1
  if piece w.x w.Q q = piece w.x w.Q t then γ q * conj (γ t) else 0

def firstWeight (w : Stage) (F γ : ℤ → ℂ) (o : Row) :=
  phases w γ o.key * o.value F

theorem phases_le (hγ : ∀ q, ‖γ q‖ ≤ 1) (w : Stage) (z : ℤ × ℤ × ℤ × ℤ) :
    ‖phases w γ z‖ ≤ 1 := by
  unfold phases
  dsimp only
  split
  · rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hγ _)).trans (hγ _)
  simp

theorem value_le (hf : Controlled w F) (o : Row) : ‖o.value F‖ ≤ 1 := by
  rw [Row.value,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf.1 _)).trans (hf.1 _)

theorem weight_le (hf : Controlled w F) (hγ : ∀ q, ‖γ q‖ ≤ 1) (o : Row) :
    ‖firstWeight w F γ o‖ ≤ 1 := by
  rw [firstWeight,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (phases_le hγ _ _)).trans (value_le hf _)

theorem row_signal (hf : o.aligned w) (F γ : ℤ → ℂ) :
    firstWeight w F γ o = doubled (signalA F γ) o.back := by
  unfold Row.aligned at hf
  simp [firstWeight,phases,Row.key,Row.value,hf,doubled,Row.back,signalA];ring

theorem sum_rows (hf : Controlled w F) (γ : ℤ → ℂ) :
    (∑ e ∈ kept w, doubled (signalA F γ) e) = ∑ o ∈ rows w, firstWeight w F γ o := by
  have he (i) (hi : i ∈ kept w) : firstWeight w F γ (Row.reduce i) = doubled (signalA F γ) i := by
    have hh := (mem_kept.mp hi).1
    have ht : (Row.reduce i).aligned w := by
      change piece w.x w.Q (Row.reduce i).back.1.q = piece w.x w.Q (Row.reduce i).back.2.q
      rw [Row.back_reduce hh];exact hh.moduli
    rw [row_signal ht,Row.back_reduce hh]
  refine sum_bij_ne_zero (fun e _ _ => Row.reduce e) (fun _ hi _ => mem_rows.mpr
    (Row.reduce_valid hi)) ?_ ?_ (fun _ hi _ => (he _ hi).symm)
  · intro i hi _ j hj _ hij
    exact (Row.back_reduce (mem_kept.mp hi).1).symm.trans
      ((congrArg Row.back hij).trans (Row.back_reduce (mem_kept.mp hj).1))
  intro o ho hn
  have ht := mem_rows.mp ho
  have hd : o.aligned w := by
    by_contra he
    unfold Row.aligned at he
    simp [firstWeight,phases,Row.key,he] at hn
  have hy : o.y*o.n ≠ w.a := by
    intro hy
    simp [firstWeight,Row.value,hf.off hy] at hn
  exact ⟨o.back,ht.kept hd hy,by rwa [← row_signal hd],ht.reduce_back⟩

end
end
end Collisions.Bilinear

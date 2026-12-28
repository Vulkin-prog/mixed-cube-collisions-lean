module

public import MixedCube.PeriodMask
public import MixedCube.SeparatedCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The exact density of a cube supported on a subgroup -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass Peaks Shifts LocalCube
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {χ : DirichletCharacter ℂ d} {V₀ : ZMod q → ℂ} {χ₀ : Frequency} {s : Band}


variable {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
  {φ : G₁ →+ G₂} {f₁ : G₁ → ℂ} {f₂ : G₂ → ℂ}

theorem moment_vanish (j : ℕ) (hf : ∀ x, f₁ x = 0) : gowersMoment j f₁ = 0 := by
  induction j generalizing f₁ with
  | zero => simp [gowersMoment,hf]
  | succ j ih =>
    rw [gowersMoment]
    exact expect_eq_zero fun h _ => ih (by simp [multiplicativeDerivative,hf])

theorem subgroup_moment (hi : Function.Injective φ)
    (hs : ∀ x, x ∉ Set.range φ → f₂ x = 0) (he : ∀ x, f₂ (φ x) = f₁ x) (j : ℕ) :
    gowersMoment j f₂ = ((Fintype.card G₁:ℂ)/Fintype.card G₂)^(j+1)*gowersMoment j f₁ := by
  induction j generalizing f₁ f₂ with
  | zero =>
    rw [gowersMoment,gowersMoment,mean_subgroup hi f₂ hs]
    simp [he]
  | succ j ih =>
    have hz (y : G₂) (hy : y ∉ Set.range φ) :
        gowersMoment j (multiplicativeDerivative f₂ y) = 0 := by
      apply moment_vanish
      intro x
      by_cases hx : x ∈ Set.range φ
      · obtain ⟨u,rfl⟩ := hx
        have hn : φ u + y ∉ Set.range φ := by
          rintro ⟨z,hz⟩
          exact hy ⟨z-u,by rw [map_sub,hz,add_sub_cancel_left]⟩
        rw [multiplicativeDerivative,hs _ hn,star_zero,mul_zero]
      rw [multiplicativeDerivative,hs _ hx,zero_mul]
    rw [gowersMoment,gowersMoment,mean_subgroup hi _ hz,pow_succ',mul_assoc]
    congr 1
    rw [mul_expect]
    refine expect_congr rfl fun y _ => ih (fun x hx => ?_) (fun x => ?_)
    · rw [multiplicativeDerivative,hs x hx,zero_mul]
    rw [multiplicativeDerivative,← map_add,he,he,multiplicativeDerivative]

end
end
end Collisions.Separate

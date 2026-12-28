module

public import MixedCube.ColumnCodes
public import MixedCube.WeightedSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The third square with reciprocal minor weights -/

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


abbrev Double := Row × Row
abbrev Four := Double × Double
variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}


def signal (F : ℤ → ℂ) (z : Double) := conj (F z.1.y)*F z.2.y
def thirdPairs (w : Stage) (G R : ℝ) := matching (admitted w G R) (code w)
def cost (F : ℤ → ℂ) (z : Four) := Complex.ofReal |(minor z.1:ℝ)| * doubled (signal F) z

theorem mem_third : z₆ ∈ thirdPairs w G R ↔
    z₆.1 ∈ admitted w G R ∧ z₆.2 ∈ admitted w G R ∧ code w z₆.1 = code w z₆.2 :=
  mem_matching

theorem cost_le (hf : Controlled w F) (z : Four) :
    ‖cost F z‖ ≤ |(minor z.1:ℝ)| := by
  have hh (i : Double) : ‖signal F i‖ ≤ 1 := by
    rw [signal,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.1 _)).trans (hf.1 _)
  rw [cost,doubled,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs,
    norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hh _)).trans (hh _))

theorem Band.third_square (h₀ : Band w G R J) (hf : Controlled w F) :
    ‖∑ z ∈ live w G R, doubled (Row.value F) z‖^2 ≤
      w.x^13*w.M^2*w.L*‖∑ z ∈ thirdPairs w G R, cost F z‖ := by
  let u (i : Code) := F i.X.1*conj (F i.X.2)
  have hu (i : Code) : ‖u i‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.1 _)).trans (hf.1 _)
  have hr (z) (hz : z ∈ admitted w G R) : 0 < |((code w z).d:ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (mem_admitted.mp hz).1.dne)
  rw [restrict_sum hf]
  have he (z : Double) : doubled (Row.value F) z = u (code w z)*signal F z := by
    simp only [u,code,Xcol,doubled,Row.value,map_mul,starRingEnd_self_apply,signal]
    ring
  simp_rw [he]
  exact square_weighted (code w) (fun i => |(i.d:ℝ)|) hr (price_codes h₀) u hu (signal F)

end
end
end Collisions.Bilinear

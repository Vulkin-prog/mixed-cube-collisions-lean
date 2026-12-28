module

public import MixedCube.LevCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Splitting the positive lattice region into a thin set and full rectangles -/

namespace Collisions.Levels
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)
open Complements.Central (tau)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g e f : ℕ} {a a₁ a₂ k₁ k₂ o o' : ℤ}

variable {x₀ y₀ : (ZMod q)ˣ} {R₀ S₁ : Finset (ZMod q)ˣ}
variable {f₀ : ι → ℕ} {u₀ : ι → ℝ} {a₀ : ι → ℂ}
variable {b₁ b₂ : ℤ} {I₁ I₂ : Finset ℕ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ}
variable {r₀ : ℤ × ℤ}

def label (F x y : ℝ) (p : ℕ × ℕ) := (tag F x p.1,tag F y p.2)
def far (r : ℤ × ℤ) := 3 ≤ r.1+r.2
def keys (F x y : ℝ) (I J : Finset ℕ) :=
  ((I.image (tag F x)) ×ˢ (J.image (tag F y))).filter far
def patch (F x y : ℝ) (I J : Finset ℕ) (r : ℤ × ℤ) :=
  cell F x I r.1 ×ˢ cell F y J r.2
def thin (F x y : ℝ) (I J : Finset ℕ) :=
  (I ×ˢ J).filter fun p => 0 < x*p.1+y*p.2 ∧ ¬far (label F x y p)

theorem mem_patch :
    p₁ ∈ patch F x y I J r₀ ↔ p₁ ∈ I ×ˢ J ∧ label F x y p₁ = r₀ := by
  simp only [patch,cell,mem_product,mem_filter,label,Prod.ext_iff]
  tauto

theorem label_range (hf : 0 < F) (he : label F x y p₁ = r₀) :
    ((r₀.1:ℝ)+r₀.2)*F ≤ x*p₁.1+y*p₁.2 ∧
      x*p₁.1+y*p₁.2 < (r₀.1+r₀.2+2:ℝ)*F := by
  obtain ⟨hl,hu⟩ := tag_range hf (show tag F x p₁.1 = r₀.1 from congrArg Prod.fst he)
  obtain ⟨hl',hu'⟩ := tag_range hf (show tag F y p₁.2 = r₀.2 from congrArg Prod.snd he)
  constructor <;> linarith

theorem far_range (hf : 0 < F) (hr : far r₀) (hp : p₁ ∈ patch F x y I J r₀) :
    (r₀.1+r₀.2+2:ℝ)*F/2 < x*p₁.1+y*p₁.2 ∧
    x*p₁.1+y*p₁.2 ≤ 2*((r₀.1+r₀.2+2:ℝ)*F/2) := by
  obtain ⟨hu,hv⟩ := label_range hf (mem_patch.mp hp).2
  have he : 3 ≤ (r₀.1:ℝ)+r₀.2 := by exact_mod_cast (show 3 ≤ r₀.1+r₀.2 from hr)
  constructor <;> linarith [mul_le_mul_of_nonneg_right he hf.le]

theorem far_pos (hf : 0 < F) (hr : far r₀) :
    0 < (r₀.1+r₀.2+2:ℝ)*F/2 := by
  have he : 3 ≤ (r₀.1:ℝ)+r₀.2 := by exact_mod_cast (show 3 ≤ r₀.1+r₀.2 from hr)
  have he' : 0 < (r₀.1+r₀.2+2:ℝ) := by linarith
  positivity

theorem thin_range (hf : 0 < F) (hp : p₁ ∈ thin F x y I J) :
    0 < x*p₁.1+y*p₁.2 ∧ x*p₁.1+y*p₁.2 ≤ 5*F := by
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hp
  let r := label F x y p₁
  have he : (r.1:ℝ)+r.2 < 3 := by exact_mod_cast (show r.1+r.2 < 3 from lt_of_not_ge hr)
  have hh := (label_range hf (show label F x y p₁ = r from rfl)).2
  exact ⟨hl,by linarith [mul_lt_mul_of_pos_right he hf]⟩

end
end
end Collisions.Levels

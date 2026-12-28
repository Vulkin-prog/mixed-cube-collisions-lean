module

public import MixedCube.LevCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Partitioning the rows by the signed contributions to a difference -/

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

def tag (T x : ℝ) (i : ℕ) := ⌊x*i/T⌋
def cell (T x : ℝ) (I : Finset ℕ) (r : ℤ) := I.filter fun i => tag T x i = r

theorem Row.cell_row (hi : Row H I) (ht : 0 < F) (x : ℝ) (r : ℤ) :
    Row H (cell F x I r) := by
  refine ⟨fun _ h => hi.pos _ (mem_filter.mp h).1,fun _ h => hi.high _ (mem_filter.mp h).1,?_⟩
  intro i hi' j hj k hk hl
  obtain ⟨h₁,e₁⟩ := mem_filter.mp hi'
  obtain ⟨h₂,e₂⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hi.convex _ h₁ _ h₂ _ hk hl,?_⟩
  have hh (i j : ℕ) (h : x*i ≤ x*j) : tag F x i ≤ tag F x j :=
    Int.floor_mono (div_le_div_of_nonneg_right h ht.le)
  rcases le_total 0 x with hx|hx
  · exact le_antisymm ((hh k j (by gcongr)).trans_eq e₂) (e₁.ge.trans (hh i k (by gcongr)))
  exact le_antisymm ((hh k i (mul_le_mul_of_nonpos_left (by exact_mod_cast hk) hx)).trans_eq e₁)
    (e₂.ge.trans (hh j k (mul_le_mul_of_nonpos_left (by exact_mod_cast hl) hx)))

theorem tag_range (ht : 0 < F) (he : tag F x i = a) :
    (a:ℝ)*F ≤ x*i ∧ x*i < (a+1)*F := by
  rw [← he]
  exact ⟨(le_div_iff₀ ht).mp (Int.floor_le _),(div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)⟩

theorem tag_card (ht : 0 < F) (hy : 1 ≤ Y)
    (hh : ∀ i ∈ I, |x*i| ≤ Y*F) : ((I.image (tag F x)).card:ℝ) ≤ 4*Y := by
  have he (r) (hr : r ∈ I.image (tag F x)) : -(Y+1) ≤ (r:ℝ) ∧ (r:ℝ) ≤ Y := by
    obtain ⟨i,hi,e⟩ := mem_image.mp hr
    have hc := tag_range ht e
    have hv := abs_le.mp (hh i hi)
    constructor <;> apply le_of_mul_le_mul_right _ ht <;> linarith
  have hc : ((I.image (tag F x)).card:ℝ) ≤ 1 + (2*Y+1)/1 := by
    refine packing (fun r => (r:ℝ)) zero_lt_one (by linarith) ?_ ?_
    · intro r hr s hs;linarith [(he _ hr).2,(he _ hs).1]
    intro r _ s _ hn
    rw [← Int.cast_sub]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
  linarith

end
end
end Collisions.Levels

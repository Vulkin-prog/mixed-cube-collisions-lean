module

public import MixedCube.TrGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Supports and sharp endpoints of one variable in a mesh cell -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}

theorem scale_bound (hw : w ∈ bins X h) (hi : n ∈ cell h w) :
    scale w ≤ n ∧ (n:ℝ) ≤ 2*scale w := by
  obtain ⟨hl,hu⟩ := (mem_box (bin_pos hw).le).mp (mem_filter.mp hi).1
  exact ⟨max_le (by exact_mod_cast cell_pos hi) hl.le,
    hu.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))⟩

theorem top_bound (hh : 0 < h) (hw : w ∈ bins X h) (hi : n ∈ cell h w) :
    (n:ℝ) ≤ top h w ∧ top h w ≤ (1+1/(h:ℝ))*n := by
  have hp := bin_pos hw
  have hn := ((mem_box hp.le).mp (mem_filter.mp hi).1).1
  have hh' : 0 < (h:ℝ) := by positivity
  rw [top,← (mem_filter.mp hi).2,bucket]
  have hl := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (h*n/w.1))
  have hu := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity : 0 ≤ (h:ℝ)*n/w.1))
  rw [le_div_iff₀ hh',div_le_iff₀ hh',show (1+1/(h:ℝ))*(n:ℝ)*h = (h:ℝ)*n+n by field_simp]
  constructor <;> linarith

def portion (h : ℕ) (w : ℝ × ℕ) (f : Fn) : Fn :=
  ⟨fun n => if n ∈ cell h w then f n else 0,by simp⟩

theorem portion_at (h : ℕ) (w : ℝ × ℕ) (f : Fn) (n : ℕ) :
    portion h w f n = if n ∈ cell h w then f n else 0 := rfl

theorem portion_nz (hn : portion h w f n ≠ 0) : n ∈ cell h w ∧ f n ≠ 0 := by
  rw [portion_at] at hn
  split at hn <;> simp_all

theorem portion_sum (h : ℕ) (f : Fn) (hn : (n:ℝ) ≤ X) :
    (∑ w ∈ bins X h, portion h w f) n = f n := by
  by_cases hp : n = 0
  · subst n;simp
  obtain ⟨w,hw,hi⟩ := cell_exists h (Nat.pos_of_ne_zero hp) hn
  rw [_root_.sum_apply,sum_eq_single_of_mem w hw,portion_at,ite_eq_left hi]
  exact fun v hv hne => ite_eq_right (fun hj => hne (cell_unique hv hw hj hi))

end
end
end Collisions.Transfer

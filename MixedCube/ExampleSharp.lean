module

public import MixedCube.ExampleEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Sharpness in the density range of Theorem 1.1 -/

namespace Collisions.Sharp
open Finset Real Filter Complements.Rows Graph Pairs Labels
open scoped Classical

@[expose] public section
noncomputable section

variable {x y k L : ℤ} {t : ℕ}

theorem dense (ht : (1:ℝ) ≤ t) :
    Dense ((t:ℝ)^12*(t:ℝ)^12) ((t:ℝ)^12) (1/120) (1/(t:ℝ)) := by
  have hp := zero_lt_one.trans_le ht
  have hh : (t:ℝ)^12*(t:ℝ)^12 = (t:ℝ)^24 := by ring
  unfold Graph.Dense
  rw [hh,← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast_mul hp.le,
    ← Real.rpow_natCast_mul hp.le,mul_max_of_nonneg _ _ (by positivity),
    ← Real.rpow_add hp,← Real.rpow_add hp,one_div (t:ℝ),← Real.rpow_neg_one (t:ℝ)]
  apply max_le <;> apply Real.rpow_le_rpow_of_exponent_le ht <;> norm_num

/-- The example attains density 1/t with no rounding error. It lies on the
X-dependent threshold for ε = 1/120. The count excludes the diagonal. -/
theorem sharpness (ht : 2 ≤ t) :
    let M := (t:ℝ)^12
    let ρ := 1/(t:ℝ)
    let S := Ioc (0:ℤ) (4*t^12)
    Dense (M*M) M (1/120) ρ ∧
    ∃ (g : ℤ → ℝ) (E : Finset Edge), Grid S (t^24) g ∧
      (∀ e ∈ E, 1 ≤ e.1 ∧ (e.1:ℝ) ≤ M ∧ e.2 ∈ S ∧ M < (e.2:ℝ)-e.1 ∧
        (e.2:ℝ)-e.1 ≤ 2*M ∧ Same (((e.2:ℝ)-e.1)*(g e.2-g e.1)) 0) ∧
      (E.card:ℝ) = ρ*M^2 ∧ ((offDiag S g).card:ℝ) + 4*M = 16*ρ^2*M^2 := by
  have hp : 0 < t := by omega
  have hl : (1:ℝ) ≤ t := by exact_mod_cast show 1 ≤ t by omega
  refine ⟨dense hl,label (t^2),graph t,?_,?_,?_,?_⟩
  · intro s _
    refine ⟨(t:ℤ)^22*s,?_⟩
    unfold label
    push_cast
    field_simp
  · intro e he
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := graph_box he
    obtain ⟨z,hz⟩ := edge_label hp he
    exact ⟨h₁,by exact_mod_cast h₂,h₃,by exact_mod_cast h₄,by exact_mod_cast h₅,
      z,by rw [sub_zero];exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)⟩
  · rw [graph_count hp]
    push_cast
    field_simp
  have he := congrArg (Nat.cast (R:=ℝ)) (pair_count hp)
  push_cast at he
  rw [← show right t = Ioc (0:ℤ) (4*t^12) from rfl,he]
  field_simp

end
end
end Collisions.Sharp

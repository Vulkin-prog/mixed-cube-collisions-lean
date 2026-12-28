module

public import MixedCube.PartialRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # The last two missing coordinates form a bilinear sum -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Field K] [Fintype K]

def two (x y : K) : Fin 2 → K :=
  Fin.cons x (Fin.cons y (fun i : Fin 0 => Fin.elim0 i))

omit [Field K] in
theorem expect_two (f : (Fin 2 → K) → ℂ) :
    (𝔼 t, f t) = 𝔼 x, 𝔼 y, f (two x y) := by
  rw [expect_fin_cons f]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_fin_cons]
  exact expect_congr rfl fun y _ => expect_empty_tuple _

theorem two_left (W : Fin 2 → (Fin 2 → K) → ℂ) (hw : Test W)
    (F : K → K → ℂ) :
    ∃ c d : K → ℂ, (∀ x, ‖c x‖ ≤ 1) ∧ (∀ y, ‖d y‖ ≤ 1) ∧
      boxTestCorrelation (fun t => F (t 0) (t 1)) W =
      ((∑ x, ∑ y, c x*d y*F x y) / (Fintype.card K:ℂ)) / (Fintype.card K:ℂ) := by
  let c (x : K) := W 1 (two x 0)
  let d (y : K) := W 0 (two 0 y)
  refine ⟨c,d,fun x => hw.1 _ _,fun y => hw.1 _ _,?_⟩
  have he (x y : K) : W 0 (two x y) = d y :=
    missesBoxCoordinate_head (hw.2 0) x 0 _
  have hf (x y : K) : W 1 (two x y) = c x := by
    have hu : Function.update (two x y) 1 0 = two x 0 := by
      funext i
      fin_cases i <;> simp [two]
    exact (hu ▸ hw.2 1 (two x y) 0).symm
  rw [boxTestCorrelation,expect_two,Fintype.expect_eq_sum_div_card]
  congr 1
  rw [Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [Fin.prod_univ_two,he,hf]
  change F x y * (d y * c x) = _
  ring

end
end
end Collisions.Axes

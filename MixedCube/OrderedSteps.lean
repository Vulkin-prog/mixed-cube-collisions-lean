module

public import MixedCube.ProductEcho
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # Ordering the eight translations with the two surviving rows last -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

def order (A B : Fin 4 → ι) : Fin 8 → ι :=
  Rectangles.join (Rectangles.join (Fin.cons (B 3) (Fin.cons (A 3) (fun i : Fin 0 => Fin.elim0 i))) (fun i : Fin 3 => A i.castSucc))
    (fun i : Fin 3 => B i.castSucc)

theorem order_all {P : ι → Prop} {A B : Fin 4 → ι}
    (hA : ∀ i, P (A i)) (hB : ∀ i, P (B i)) (i) : P (order A B i) := by
  fin_cases i
  · exact hB 0
  · exact hB 1
  · exact hB 2
  · exact hA 0
  · exact hA 1
  · exact hA 2
  · exact hB 3
  exact hA 3

theorem ordered_product (A B : Fin 4 → ι) (G H : Fin 4 → κ) (f : ι → κ → ℂ) :
    (∏ i, f (order A B i) (order G H i)) =
    (∏ i, f (A i) (G i))*(∏ i, f (B i) (H i)) := by
  rw [order,order,prod_halves 5 3,prod_halves 2 3,Fin.prod_univ_two,
    Fin.prod_univ_castSucc (fun i => f (A i) (G i)),
    Fin.prod_univ_castSucc (fun i => f (B i) (H i))]
  simp only [join_front,join_back,show Fin.last 3 = (3:Fin 4) by rfl]
  change _ * (_ * (f (B 3) (H 3)*f (A 3) (G 3))) = _
  ring

end
end
end Collisions.Axes

module

public import MixedCube.PairPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The cost of a region after the two common-divisor tests -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {E : Triple} {P Q : Point → ℝ} {F G : Point → ℂ} {s : Finset Point}


structure Piece (R : ℝ) (n k : ℕ) (s : Finset Point) : Prop where
  inside : s ⊆ square R
  price : ∀ {V : Point → ℂ} {B : ℝ} (E : Triple) (m : ℕ),
    Survey E (divisible (square R) m) V B →
      Survey E (divisible s m) V (overhead n^k * B)

theorem Piece.box (R : ℝ) (n : ℕ) : Piece R n 0 (square R) :=
  ⟨Subset.rfl,fun _ _ h => by simpa using h⟩

theorem Survey.mono (h : Survey E s F B) (ht : B ≤ H) : Survey E s F H :=
  fun _ hp => (h _ hp).trans ht

theorem Piece.extend (h : Piece R n j s) (ht : j ≤ k) : Piece R n k s := by
  refine ⟨h.inside,fun E m hv => (h.price E m hv).mono ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_overhead _) ht) hv.linear.nonneg

theorem Piece.cut (h : Piece R n k s) {A : Point → ℤ}
    (ht : ∀ E, Split E (fun x => (A x:ℝ))) (hb : ∀ x ∈ s, |A x| ≤ (n:ℤ)) (a : ℤ) :
    Piece R n (k+1) (s.filter fun x => A x < a) := by
  refine ⟨(filter_subset _ _).trans h.inside,fun E m hv => ?_⟩
  rw [pow_succ',mul_assoc]
  have he := (h.price E m hv).cut (ht E) (fun x hx => hb x (mem_filter.mp hx).1) a
  convert he using 1
  ext x
  simp [divisible,and_right_comm]

theorem Piece.linear (h : Piece R n k s) (u : Point) (hu : 2*size u*R ≤ n) (a : ℤ) :
    Piece R n (k+1) (s.filter fun x => dot u x < a) :=
  h.cut (A := fun x => dot u x) (fun E => Split.linear E u) (fun _ hx => by
    exact_mod_cast (dot_bound (le_refl _) (size_le.mpr (h.inside hx))).trans hu) a

theorem Piece.clip (h : Piece R n k s) (hn : R ≤ n) (a : ℤ) :
    Piece R n (k+1) (s.filter fun x => x.1 < a) :=
  h.cut (A := Prod.fst) (fun E => by
    convert Split.linear E (1,0) using 1; funext x; simp [lin,dot])
    (fun x hx => by exact_mod_cast (mem_square.mp (h.inside hx)).1.trans hn) a

end
end
end Collisions.Zero

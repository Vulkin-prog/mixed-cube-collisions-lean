module

public import MixedCube.ThresholdWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Classifying each displaced region by integral quadratics -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}


theorem price_tests (hn : R ≤ n) (hb : ∀ b ∈ G, ∀ x ∈ square R, |b.poly D₀ s u x| ≤ (n:ℤ)) :
    Zero.Piece R n (G.card+1) ((square R).filter fun x => check G D₀ s x u) := by
  induction G using Finset.induction_on with
  | empty =>
    have hh := (Zero.Piece.box R n).cut (A := fun x => -x.1)
      (fun E => by
        convert Zero.Split.linear E (-1,0) using 1;funext x; simp [Zero.lin,dot])
      (fun x hx => by rw [abs_neg];exact_mod_cast (mem_square.mp hx).1.trans hn) 0
    simpa [check] using hh
  | @insert b S h ih =>
    have hh := (ih (fun c hc => hb c (mem_insert_of_mem hc))).cut
      (A := b.poly D₀ s u) (b.separates _ _ _)
      (fun x hx => hb b (mem_insert_self ..) x (mem_filter.mp hx).1) 0
    rw [card_insert_of_notMem h]
    convert hh using 1
    ext x
    rw [mem_filter,mem_filter,mem_filter]
    simp only [check,forall_mem_insert]
    by_cases hx : 0 < x.1
    · simp [hx,b.classify hx,and_comm,and_left_comm]
    simp [hx]

structure Height (F : Tube) (n : ℕ) : Prop where
  size : F.outer ≤ n
  holds : ∀ u ∈ Plane.axis F.width, ∀ i : Fin F.levels, ∀ b ∈ F.gates,
    ∀ x ∈ square F.outer, |b.poly F.det0 i u x| ≤ (n:ℤ)

theorem Height.piece (h : Height F n) (hu : u ∈ Plane.axis F.width) (i : Fin F.levels) :
    Zero.Piece F.outer n (F.gates.card+1) (F.sectionAt u i) :=
  price_tests h.size (h.holds u hu i)

variable [Fact p.Prime] [NeZero m]

theorem section_weight (h : Zero.Ready Q H F.outer U m n j) (hh : Height F n)
    (hu : u ∈ Plane.axis F.width) (i : Fin F.levels)
    (hw : ∀ x, primitive x → det x (ω x) = F.det0) (β : Point) :
    Tests (visible (F.sectionAt u i)) (fun x => Zero.signalAt Q m β ω x / x.1)
      (Zero.bill Q n (F.gates.card+2) j F.outer U / F.inner) :=
  h.weighted (hh.piece hu i) F.inner_pos (fun _ hx => (F.section_short i hx).1) hw β

end
end
end Collisions.Determinant

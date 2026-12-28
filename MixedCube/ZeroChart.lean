module

public import MixedCube.QuadraticCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two unrepeated directions and the legal inputs -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Fact p.Prime] {F G : ZMod p → ℂ} {Q : Quad p} {s : Finset Point}
  {t : ℝ × ℝ} {u v w l : Residue p} {A : Form} {a₁ a₂ a₃ : Point}


abbrev line (Q : Quad p) (i : Fin 4) := (Q.a i).row p

structure Chart (Q : Quad p) (H : ℝ) : Prop where
  prime : 5 ≤ p
  nums : ∀ i, size (Q.nums i) ≤ H
  den : ∀ i, (Q.a i).den < p
  small : 2*H*H < p
  distinct : ∀ i j : Fin 4, i < 2 → i < j → det (Q.nums i) (Q.nums j) ≠ 0
  arc : ∀ i : Fin 4, i < 2 → smallArc (Q.f i)

abbrev permitted (Q : Quad p) := Q.admissible univ

def Chart.triple (hq : Chart Q H) : Triple :=
  ⟨Q.nums 0,Q.nums 1,Q.nums 3,hq.distinct _ _ (by decide) (by decide),
    hq.distinct _ _ (by decide) (by decide),hq.distinct _ _ (by decide) (by decide)⟩

theorem Chart.den_ne (hq : Chart Q H) (i : Fin 4) : ((Q.a i).den:ZMod p) ≠ 0 :=
  fun he => (hq.den i).not_ge (Nat.le_of_dvd (Q.a i).positive
    ((ZMod.natCast_eq_zero_iff _ _).mp he))

theorem Chart.indep (hq : Chart Q H) (i j : Fin 4) (hi : i < 2) (hij : i < j) :
    det (line Q i) (line Q j) ≠ 0 :=
  row_red (hq.den_ne i) (hq.den_ne j) (hq.distinct i j hi hij)
    ((det_bound (hq.nums i) (hq.nums j)).trans_lt hq.small)

omit [Fact p.Prime] in
theorem Chart.legal {V : Point → ℂ} (hq : Chart Q H) (hs : s ⊆ square R)
    (hn : 4*H*R ≤ n) (hv : Tests s V B) :
    Tests (s.filter (permitted Q)) V (overhead n^8 * B) := by
  suffices ∀ I : Finset (Fin 4), Tests (s.filter (Q.admissible I)) V
      (overhead n^(2*I.card)*B) from this univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    have he : s.filter (Q.admissible ∅) = s := by ext x; simp [Quad.admissible]
    simpa [he] using hv
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,mul_add,mul_one,add_comm,pow_add,mul_assoc]
    have ht := ih.support (Subset.trans (filter_subset _ _) hs) (hq.nums i) hn p
    convert ht using 1
    ext x
    simp [Quad.admissible,and_assoc,and_left_comm,and_comm]

theorem Chart.weight (hq : Chart Q H) (hx : permitted Q x) :
    Q.weight x = atRows (line Q 0) (line Q 1) (line Q 2) (line Q 3)
      (Q.f 0) (Q.f 1) (Q.f 2) (Q.f 3) (red p x) := by
  have he (i : Fin 4) : Q.weights i (dot (Q.nums i) x) =
      Q.f i (dot (line Q i) (red p x)) :=
    (Q.a i).read_mod (hq.den_ne i) _ (hx i (mem_univ i)).1 (hx i (mem_univ i)).2
  simp [Quad.weight,factor,he,atRows,Fin.prod_univ_succ,mul_assoc]

end
end
end Collisions.Zero

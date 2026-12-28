module

public import MixedCube.SystemMargin
public import KloostermanComplements.CubeRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The fourth moment and the affine cube as systems of positions -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}


def diagonal (p : ℕ) (x : ZMod p) (_ : Fin 4) := x

theorem diagonal_moves (p : ℕ) :
    Moves (diagonal p) (Equiv.addRight (1:ZMod p)) univ := by
  intro a i
  simp [diagonal]

theorem diagonal_bridge (p q : ℕ) [NeZero q] (X : ℝ) :
    Bridge (diagonal p) (diagonal q) X (fun ν => ∑ i, ν i = 0) := by
  constructor
  · intro a _
    exact ⟨a.val,rfl⟩
  · intro ν h b
    change ∏ i, wave (ν i) b = _
    rw [prod_wave,h,wave_zero]
  intro ν h
  exact ⟨univ,by simp,h,⟨_,diagonal_moves _⟩,⟨_,diagonal_moves _⟩⟩

abbrev Cell (p : ℕ) := (Fin 3 → ZMod p) × ZMod p

def cornerAt (p : ℕ) (u : Cell p) (v : Vertex) := u.2 + cubeShift u.1 v

def move (p : ℕ) (a : Fin 3) (b : Bool) : Cell p :=
  (fun i => if a = i then if b then 1 else -1 else 0, if b then 0 else 1)

theorem shift_single (a : Fin 3) (x : ZMod p) (v : Vertex) :
    cubeShift (fun i => if a = i then x else 0) v = if v a then x else 0 := by
  unfold cubeShift
  rw [sum_eq_single a]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  simp

theorem corner_moves (p : ℕ) (a : Fin 3) (b : Bool) :
    Moves (cornerAt p) (Equiv.addRight (move p a b)) (face a b) := by
  intro u v
  simp only [cornerAt,Equiv.coe_addRight,Prod.fst_add,Prod.snd_add,LocalCube.cube_add,
    move,shift_single,mem_face]
  cases b <;> cases hv : v a <;> simp <;> abel

theorem corner_form [NeZero p] (V : Vertex → ZMod p → ℂ) :
    form (cornerAt p) (fun v z => conjugationPower (booleanWeight v) (V v z)) =
      mixedGowersMoment 3 V := by
  rw [form,mixedGowersMoment_eq_expect_cube,← univ_product_univ,expect_product]
  rfl

end
end
end Collisions.Separate

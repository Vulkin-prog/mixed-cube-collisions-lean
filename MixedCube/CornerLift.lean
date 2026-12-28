module

public import MixedCube.Configurations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Lifting the corners from a short interval by equalities of integers -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {w : Cell p} {v₁ v₂ : Vertex} {ν : Vertex → ZMod q}


def axisVertex (a : Fin 3) : Vertex := fun i => decide (a = i)

theorem corner_axis (w : Cell p) (a : Fin 3) :
    cornerAt p w (axisVertex a) = w.2 + w.1 a := by
  simp [cornerAt,axisVertex,cubeShift]

def liftCorner (q : ℕ) (w : Cell p) : Cell q :=
  ((fun i => ((w.2+w.1 i).val:ZMod q) - w.2.val),w.2.val)

def packed (z : ℕ) (v : Vertex) (b : Fin 3 → ℕ) := z + ∑ i, if v i then b i else 0

theorem packed_cast (q z : ℕ) (v : Vertex) (b : Fin 3 → ℕ) :
    (packed z v b:ZMod q) = z + cubeShift (fun i => (b i:ZMod q)) v := by
  simp [packed,cubeShift,Nat.cast_ite]

theorem packed_size (hp : 20*X < p) (hx : 0 ≤ X) {z : ℕ} {b : Fin 3 → ℕ} (v : Vertex)
    (hz : (z:ℝ) ≤ 5*X) (hb : ∀ i, (b i:ℝ) ≤ 5*X) : packed z v b < p := by
  have he : ((packed z v b):ℝ) < p := by
    rw [packed,Nat.cast_add,Nat.cast_sum]
    have hh : ∑ i, ((if v i then b i else 0:ℕ):ℝ) ≤ ∑ _ : Fin 3, 5*X := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact hb i
      simp only [Nat.cast_zero]
      positivity
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    linarith
  exact_mod_cast he

theorem packed_eq [NeZero p] (hp : 20*X < p) (hx : 0 ≤ X)
    (hh : ∀ v, ((cornerAt p w v).val:ℝ) ≤ 5*X) (v : Vertex) :
    packed (cornerAt p w v).val v (fun _ => w.2.val) =
      packed w.2.val v (fun i => (w.2+w.1 i).val) := by
  have hz : (w.2.val:ℝ) ≤ 5*X := by
    simpa [cornerAt,cubeShift] using hh (fun _ => false)
  have he (i : Fin 3) : ((w.2+w.1 i).val:ℝ) ≤ 5*X := by
    rw [← corner_axis]
    exact hh _
  have ht : (packed (cornerAt p w v).val v (fun _ => w.2.val):ZMod p) =
      (packed w.2.val v (fun i => (w.2+w.1 i).val):ZMod p) := by
    simp only [packed_cast,ZMod.natCast_zmod_val,cornerAt]
    rw [show (fun i => w.2+w.1 i) = (fun _ => w.2) + w.1 from rfl,LocalCube.cube_add]
    abel
  exact (ZMod.val_cast_of_lt (packed_size hp hx v (hh v) (fun _ => hz))).symm.trans
    ((congrArg ZMod.val ht).trans (ZMod.val_cast_of_lt (packed_size hp hx v hz he)))

theorem lift_eq [NeZero p] (hp : 20*X < p) (hx : 0 ≤ X)
    (hh : ∀ v, ((cornerAt p w v).val:ℝ) ≤ 5*X) (q : ℕ) :
    cornerAt q (liftCorner q w) = reduced q (cornerAt p) w := by
  funext v
  have he := congrArg (fun z : ℕ => (z:ZMod q)) (packed_eq hp hx hh v)
  simp only [packed_cast] at he
  let c : Fin 3 → ZMod q := fun _ => w.2.val
  have hu : (liftCorner q w).1 + c = fun i => ((w.2+w.1 i).val:ZMod q) :=
    funext fun _ => sub_add_cancel ..
  rw [← hu,LocalCube.cube_add,← add_assoc,add_left_inj] at he
  exact he.symm

end
end
end Collisions.Separate

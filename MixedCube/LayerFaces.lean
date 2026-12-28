module

public import MixedCube.LayerOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Four repetitions by splitting a layer between two opposite faces -/

namespace Collisions.Layers
open Finset Real Complements Model
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {ι α : Type*} {m R u v n q p j d : ℕ} {a D B M : ℝ} {S : Finset ι}
    {T : Finset α} {g : α → ℝ} {f : ι → α → ℝ}
    {k : ι → ℕ} {A : Finset (Finset ι)} {w : ι → ℕ → ℝ}

variable {G : Type*} [AddCommGroup G] {ξ : ι → G}


abbrev Vertex := Fin 3 → Bool

def face (a : Fin 3) (b : Bool) := univ.filter (fun v : Vertex => v a = b)

theorem mem_face {a : Fin 3} {b : Bool} {v : Vertex} : v ∈ face a b ↔ v a = b :=
  by simp [face]

theorem face_size (a : Fin 3) (b : Bool) : #(face a b) = 4 := by
  revert a b
  decide

def Balanced (ν : Vertex → G) := ∀ a b, ∑ v ∈ face a b, ν v = 0

variable {ν : Vertex → G} {r : Vertex → ℕ}

theorem Balanced.first (hs : Balanced ν) (hk : ∀ i, addOrderOf (ν i) = r i)
    (hp : p.Prime) (hj : 0 < j) {v : Vertex} (hv : v ∈ layer r (p^j)) (a : Fin 3) :
    2 ≤ #(layer r (p^j) ∩ face a (v a)) := by
  have he : v ∈ face a (v a) := mem_face.mpr rfl
  obtain ⟨b,hb,h,ht⟩ := second (hs a (v a)) hk hp hj he (mem_layer.mp hv)
  exact one_lt_card.mpr ⟨v,mem_inter.mpr ⟨hv,he⟩,b,mem_inter.mpr ⟨mem_layer.mpr ht,hb⟩,h⟩

theorem Balanced.four (hs : Balanced ν) (hk : ∀ i, addOrderOf (ν i) = r i) :
    Repeated 4 r := by
  rintro p hp j hj ⟨v,hv⟩
  have ht := hs.first hk hp hj hv
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (ht 0)
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hxy
  have hd : Disjoint (layer r (p^j) ∩ face a (x a)) (layer r (p^j) ∩ face a (y a)) :=
    disjoint_left.mpr fun _ h h' => ha ((mem_face.mp (mem_inter.mp h).2).symm.trans
      (mem_face.mp (mem_inter.mp h').2))
  have hl := add_le_add (hs.first hk hp hj (mem_inter.mp hx).1 a)
    (hs.first hk hp hj (mem_inter.mp hy).1 a)
  rw [← card_union_of_disjoint hd] at hl
  exact hl.trans (card_le_card (union_subset inter_subset_left inter_subset_left))

end
end
end Collisions.Layers

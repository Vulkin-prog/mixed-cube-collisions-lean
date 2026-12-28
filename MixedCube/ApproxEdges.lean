module

public import MixedCube.EdgeFraction
public import MixedCube.GcdAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Reduced edge labels and product values on the selected subgraph -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

def denomLimit (R T : ℝ) := T^6*R^5
def errorLimit (R T : ℝ) := T^10*R^6

/-- All the arithmetic information passed to the two-edge count.
The product constraint is modulo one. The final inequality uses real lifts. -/
structure Mark (M N A B b : ℝ) (f g : ℤ → ℝ) (e : Edge) (u x : ℚ) : Prop where
  product : modOne ((diff e:ℚ)*x) u
  den : (x.den:ℝ) ≤ A
  budget : (x.den:ℝ)*(1+N*|b-u|) ≤ B
  lift : |g e.2-f e.1-x-(b-u)/diff e| ≤ 4/(M*N)

def value (Q : Edge → ℕ) (b : ℝ) (k : Edge) := rounded k.2 (Q k) b

def fraction (Q : Edge → ℕ) (f g : ℤ → ℝ) (E : Finset Edge) (e : Edge) :=
  rounded (key E e).2 (Q (key E e)) (g e.2-f e.1)

structure OpenData (M N R T b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge) (Q : Edge → ℕ) :
    Prop where
  scale : Scale M N R T
  geo : Geometry M E
  test : TestEdges N b f g E
  mass : M^2/R ≤ E.card
  pair : ∀ k, (row M R T E k).Nonempty →
    ∃ a : ℤ, Bundle M N R T b (slope f k.1 k.2) k.2 (label f g k.1)
      (row M R T E k) (Q k) a

variable {M N R T b Δ : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m a c : ℤ} {q d : ℕ} {e k : Edge} {f g : ℤ → ℝ}

theorem open_data (h : Scale M N R T) (geo : Geometry M E)
    (test : TestEdges N b f g E) (mass : M^2/R ≤ E.card) :
    ∃ Q, OpenData M N R T b f g E Q := by
  have hh (k : Edge) (hk : (row M R T E k).Nonempty) :
      ∃ (q : ℕ) (a : ℤ), Bundle M N R T b (slope f k.1 k.2) k.2
        (label f g k.1) (row M R T E k) q a := by
    obtain ⟨i,hi⟩ := hk
    exact bundle_exists h geo test hi
  choose! Q hQ using hh
  exact ⟨Q,h,geo,test,mass,hQ⟩

variable {Q : Edge → ℕ}

namespace OpenData
variable (h : OpenData M N R T b f g E Q)
include h

theorem total : M^2/(2*R) ≤ (chosen M R T E).card := chosen_count h.scale h.geo h.mass

theorem marked (he : e ∈ chosen M R T E) :
    Mark M N (denomLimit R T) (T^9*R^6) b f g e
      (value Q b (key E e)) (fraction Q f g E e) := by
  have hi : diff e ∈ row M R T E (key E e) := diff_mem he rfl
  obtain ⟨a,hb⟩ := h.pair _ ⟨_,hi⟩
  have hc : label f g (key E e).1 (diff e) = g e.2-f e.1 := by simp [key,label,diff]
  have hs := hb.residue_error (diff e) (shift_bound h.geo h.test hb)
  have hl := hb.real_lift hi
  have hp := hb.common_value hi
  rw [hc] at hs hl hp
  refine ⟨hp,(hb.den _).trans hb.grid_bound,?_,?_⟩
  · rw [value,rounded_cast]
    exact hs
  · rw [fraction,value,rounded_cast,rounded_cast]
    exact hl

theorem amount (he : e ∈ chosen M R T E) :
    let u := value Q b (key E e)
    (u.den:ℝ) ≤ T^6*R^5 ∧ (u.den:ℝ)*(1+N*|b-u|) ≤ T^9*R^6 := by
  have h1 := h.marked he
  have hd := rat_dvd h1.product
  have hh : ((value Q b (key E e)).den:ℝ) ≤ (fraction Q f g E e).den :=
    Nat.cast_le.mpr (Nat.le_of_dvd (Rat.den_pos _) hd)
  have hn := h.scale.np
  exact ⟨hh.trans h1.den,(mul_le_mul_of_nonneg_right hh (by positivity)).trans h1.budget⟩

end OpenData

end
end
end Collisions.Graph

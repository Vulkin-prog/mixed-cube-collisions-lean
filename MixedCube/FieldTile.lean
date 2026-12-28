module

public import MixedCube.TwistedFour
public import MixedCube.CenteredRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A disjoint cover by complete squares -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}


def radius (p : ℕ) : ℝ := ((p/2:ℕ):ℝ)

def origin (p : ℕ) (y : Point) := (p:ℤ) • y

def tile (p : ℕ) (y : Point) := (square (radius p)).image (fun x => origin p y + x)

def blockKey (p : ℕ) (u : ℤ) := (u+(p/2:ℕ))/(p:ℤ)

def key (p : ℕ) (x : Point) : Point := (blockKey p x.1,blockKey p x.2)

variable [Fact p.Prime]

theorem key_eq (hp : 3 ≤ p) : blockKey p a = b ↔ |((a-b*p:ℤ):ℝ)| ≤ radius p := by
  have hn := (Fact.out : p.Prime).pos
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [blockKey,Int.ediv_eq_iff_of_pos (by positivity),radius,← Int.cast_abs,
    ← Int.cast_natCast (R := ℝ) (p/2),Int.cast_le,abs_le]
  omega

theorem mem_tile (hp : 3 ≤ p) : x ∈ tile p y ↔ key p x = y := by
  have he : x ∈ tile p y ↔ x-origin p y ∈ square (radius p) := by
    simp only [tile,mem_image]
    exact ⟨by rintro ⟨z,hz,rfl⟩;simpa using hz,
      fun h => ⟨_,h,add_sub_cancel _ _⟩⟩
  rw [he,mem_square,key,Prod.mk.injEq,key_eq hp,key_eq hp]
  simp [origin,mul_comm]

omit [Fact p.Prime] in
theorem radius_lower (hp : 3 ≤ p) : 1 ≤ radius p := by
  unfold radius
  exact_mod_cast (show 1 ≤ p/2 by omega)

omit [Fact p.Prime] in
theorem radius_upper (p : ℕ) : radius p ≤ p := Nat.cast_le.mpr (Nat.div_le_self _ _)

theorem key_small (hp : 3 ≤ p) (hx : x ∈ square R) : key p x ∈ square (R/p+1) := by
  have H (a : ℤ) (ha : |(a:ℝ)| ≤ R) : |(blockKey p a:ℝ)| ≤ R/p+1 := by
    have hg := ((key_eq hp (a := a) (b := blockKey p a)).mp rfl).trans (radius_upper _)
    have hh : (0:ℝ) < p := by positivity
    push_cast at hg
    rw [show R/p+1 = (R+p)/p by field_simp, le_div_iff₀ hh]
    have hx : |(blockKey p a:ℝ)| * p = |(blockKey p a:ℝ)*p| := by rw [abs_mul,abs_of_pos hh]
    rw [hx,abs_le]
    rw [abs_le] at hg ha
    constructor <;> nlinarith
  exact mem_square.mpr ⟨H _ (mem_square.mp hx).1,H _ (mem_square.mp hx).2⟩

theorem tile_sum (hp : 3 ≤ p) (hs : S ⊆ square R) (F : Point → ℂ) :
    ∑ y ∈ square (R/p+1), ∑ x ∈ tile p y ∩ S, F x = ∑ x ∈ S, F x := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => key_small hp (hs hx)) F]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  ext x
  simp [mem_tile hp,and_comm]

end
end
end Collisions.Zero

module

public import MixedCube.FieldTile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Additive completion on each complete square -/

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


def ticket (p : ℕ) := (fee p (radius p))^2*(p:ℝ)^2

omit [Fact p.Prime] in
theorem ticket_nn (p : ℕ) : 0 ≤ ticket p := by unfold ticket; positivity

theorem tile_tests (hp : 3 ≤ p) (hi : Independent u v w l) (f g h k : ZMod p → ℂ) (y : Point) :
    Tests (tile p y) (fun x => atRows u v w l f g h k (red p x)) (ticket p * mass f g h k) := by
  have ht := tests_box (radius_lower hp) (mul_nonneg (sq_nonneg (p:ℝ)) (mass_nn f g h k))
    (F := atRows u v w l f g h k) (fun z => by
      simpa only [ZMod.card] using character_sum hi f g h k ZMod.stdAddChar z)
  intro t
  rw [tile,sum_image (fun _ _ _ _ h => add_left_cancel h),ticket,mul_assoc]
  have hw (x : Point) : wave t (origin p y+x) = wave t (origin p y) * wave t x := by
    rw [wave,wave,wave,← additive_add]
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    congr 1;ring
  have hr (x : Point) : red p (origin p y+x) = red p x := by
    rw [origin,red_add,red_zsmul];simp
  simp_rw [hw,hr,mul_assoc,← mul_sum]
  rw [norm_mul,wave_norm,one_mul]
  exact ht _

omit [Fact p.Prime] in
theorem tile_inside (hy : y ∈ square (R/p+1)) (h : 0 < p) :
    tile p y ⊆ square (R+2*p) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have hb (a b : ℤ) (ha : |(a:ℝ)| ≤ R/p+1) (hb : |(b:ℝ)| ≤ radius p) :
      |((p:ℝ)*a+b)| ≤ R+2*p := by
    have hh := (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (p:ℝ)))
    rw [mul_add,mul_div_cancel₀ _ (by positivity : (p:ℝ) ≠ 0)] at hh
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < p)]
    linarith [hb,radius_upper p]
  rw [mem_square] at hz hy
  simpa [mem_square,origin] using And.intro (hb _ _ hy.1 hz.1) (hb _ _ hy.2 hz.2)

theorem truncate {V : Point → ℂ} (ht : Tests s V B) (hs : s ⊆ square n) (R : ℝ) :
    Tests (s ∩ square R) V (overhead n^4 * B) := by
  have hh (x : Point) (hx : x ∈ s) : |x.1| ≤ n ∧ |x.2| ≤ n := by
    exact_mod_cast mem_square.mp (hs hx)
  let r := ⌊R⌋+1
  have ha := ht.narrow (M := n) (u := (1,0)) (fun x hx => by simpa [dot] using (hh x hx).1) r
  have hb := ha.narrow (M := n) (u := (-1,0))
    (fun x hx => by simpa [dot] using (hh x (mem_filter.mp hx).1).1) r
  have hc := hb.narrow (M := n) (u := (0,1))
    (fun x hx => by simpa [dot] using (hh x (mem_filter.mp (mem_filter.mp hx).1).1).2) r
  have hd := hc.narrow (M := n) (u := (0,-1))
    (fun x hx => by simpa [dot] using
      (hh x (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).2) r
  rw [show overhead n ^ 4 * B = overhead n * (overhead n * (overhead n * (overhead n * B))) by ring]
  convert hd using 1
  ext x
  simp [dot,square,Plane.axis,r]
  grind
  rfl

theorem chunk (hp : 3 ≤ p) (hi : Independent u v w l) (f g h k : ZMod p → ℂ)
    (hy : y ∈ square (R/p+1)) (hn : R+2*p ≤ n) :
    Tests (tile p y ∩ square R) (fun x => atRows u v w l f g h k (red p x))
      (overhead n^4 * (ticket p * mass f g h k)) :=
  truncate (tile_tests hp hi f g h k y) (fun _ hx => size_le.mp
    ((size_le.mpr (tile_inside hy (by omega) hx)).trans hn)) R

end
end
end Collisions.Zero

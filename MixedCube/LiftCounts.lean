module

public import MixedCube.FibreConclusion
public import MixedCube.RealLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting quadratic residues together with their integral lifts -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {S : Finset ℤ} {q : ℕ} {a t : ℤ} {W : ℝ} {f : ℤ → ℤ}

def residue (q : ℕ) (x : ℤ) := x%(q:ℤ)

theorem residue_dvd {x y : ℤ} (he : residue q x = residue q y) : (q:ℤ) ∣ x-y :=
  Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)

theorem same_poly {x y : ℤ} (he : (q:ℤ) ∣ x-y) (a t : ℤ) :
    (q:ℤ) ∣ a*x*(x-t)-a*y*(y-t) := by
  rw [show a*x*(x-t)-a*y*(y-t) = a*(x-y)*(x+y-t) by ring]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he _) _

theorem classes (hq : 0 < q) (ha : IsCoprime (q:ℤ) a)
    (hw : 0 ≤ W) (hz : ∀ i ∈ S, (q:ℤ) ∣ a*i*(i-t)-f i)
    (hb : ∀ i ∈ S, ∀ j ∈ S, (f i:ℝ)-f j ≤ W) :
    ((S.image (residue q)).card:ℝ) ≤ q.divisors.card*(2*Real.sqrt q+8*W) := by
  have he (r) (hr : r ∈ S.image (residue q)) : ∃ i ∈ S, residue q i = r := mem_image.mp hr
  choose! g hg hl using he
  refine Fibre.lifted (t := t) hq ha hw (fun r => f (g r)) ?_ ?_ ?_
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have hh : 0 < (q:ℤ) := by exact_mod_cast hq
    exact_mod_cast (show residue q i-residue q j ≤ (q:ℤ) from
      (sub_le_self _ (Int.emod_nonneg j hh.ne')).trans (Int.emod_lt_of_pos i hh).le)
  · exact fun x hx y hy => hb _ (hg x hx) _ (hg y hy)
  · intro r hr
    have hh : (q:ℤ) ∣ g r-r := by
      nth_rw 2 [← hl r hr]
      exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
        (by simp [residue]))
    have he := dvd_sub (hz _ (hg r hr)) (same_poly hh a t)
    convert he using 1
    ring

theorem lift_count (hq : 0 < q)
    (hz : ∀ i ∈ S, (q:ℤ) ∣ a*i*(i-t)-f i)
    (hb : ∀ i ∈ S, ∀ j ∈ S, (f i:ℝ)-f j ≤ 1000*q)
    (he : ∀ i ∈ S, ∀ j ∈ S, residue q i = residue q j) :
    ((S.image f).card:ℝ) ≤ 1001 := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hw : (1001:ℝ) = 1+1000*q/q := by field_simp;ring
  rw [hw]
  refine packing (fun x : ℤ => (x:ℝ)) hp (by positivity) ?_ ?_
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hb _ hi _ hj
  · intro x hx y hy hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    refine Fibre.int_gap hn ?_
    have hh := dvd_sub (same_poly (residue_dvd (he i hi j hj)) a t)
      (dvd_sub (hz i hi) (hz j hj))
    convert hh using 1
    ring

end
end
end Collisions.Graph

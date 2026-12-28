module

public import MixedCube.PrimitiveAxis
public import MixedCube.ZeroFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The exact spacing and support of the periodic coordinate -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e : ℕ} {u v w l α β γ : Point} {D₀ : ℤ}


theorem slice_certificate (hv : primitive v) (hd : (q:ℤ) ∣ det u v)
    (hx : (q:ℤ) ∣ dot v x) : (q:ℤ) ∣ dot u x := by
  obtain ⟨l,r,he⟩ := hv
  obtain ⟨j,hj⟩ := hd
  obtain ⟨k,hk⟩ := hx
  refine ⟨(l*u.1+r*u.2)*k + (r*x.1-l*x.2)*j,?_⟩
  unfold det at hj
  unfold dot at hk ⊢
  linear_combination -(u.1*x.1+u.2*x.2)*he + (l*u.1+r*u.2)*hk + (r*x.1-l*x.2)*hj

variable [NeZero d]

def spacing (d : ℕ) (u v : Point) := d.gcd (det u v).natAbs

theorem spacing_pos (u v : Point) : 0 < spacing d u v :=
  Nat.gcd_pos_of_pos_left _ (NeZero.pos _)

theorem spacing_le (u v : Point) : spacing d u v ≤ d :=
  Nat.le_of_dvd (NeZero.pos _) (Nat.gcd_dvd_left _ _)

omit [NeZero d] in
theorem hit_spacing (hv : primitive v) (hx : ((dot v x:ℤ):ZMod d) = 0) :
    (spacing d u v:ℤ) ∣ dot u x :=
  slice_certificate hv (Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..))
    (dvd_trans (by exact_mod_cast Nat.gcd_dvd_left d (det u v).natAbs :
      (spacing d u v:ℤ) ∣ (d:ℤ)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx))

theorem modular_ambiguity {s : Finset (ZMod d)} (a : ℤ)
    (he : ∀ i ∈ s, ∀ j ∈ s, (a:ZMod d)*(i-j) = 0) : s.card ≤ d.gcd a.natAbs := by
  let r := d.gcd a.natAbs
  have hd : r ∣ d := Nat.gcd_dvd_left _ _
  have hs : LocalCube.annihilator (a:ZMod d) ⊆ LocalCube.multiples d (d/r) := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    have ht : ((a*(i.val:ℤ):ℤ):ZMod d) = 0 := by simpa using hh
    have hv := (divisor_drop (NeZero.pos d)).mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht)
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [Int.natAbs_natCast] using Int.natCast_dvd.mp hv⟩
  have hp := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hd) (Nat.pos_of_dvd_of_pos hd (NeZero.pos _))
  have hl := Nat.cast_le (α := ℝ) |>.mp (Local.translate_bound _ he)
  exact hl.trans ((card_le_card hs).trans ((LocalCube.multiples_bound
    (Nat.div_dvd_of_dvd hd)).trans_eq (Nat.div_eq_of_eq_mul_left hp (Nat.mul_div_cancel' hd).symm)))

end
end
end Collisions.Zero

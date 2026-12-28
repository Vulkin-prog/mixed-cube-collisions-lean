module

public import MixedCube.OscillatingSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A full residue system of admissible frequencies in each fibre -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}

variable {f : ℝ} {a₁ a₂ : ℝ} {i : Fin F.levels}

variable [NeZero m] {R₀ : Finset (Residue m)} {I₀ : Finset ℤ}
  {j₀ : ZMod m} {τ : Residue m} {v₀ : (ZMod m)ˣ}

variable [NeZero n] {a₀ : ℤ}


def spectrum (o : ℕ) [NeZero o] := univ.image (representative (p := o))

theorem mem_spectrum : h ∈ spectrum n ↔ representative (h:ZMod n) = h := by
  refine ⟨fun hh => ?_,fun hh => mem_image.mpr ⟨_,mem_univ _,hh⟩⟩
  obtain ⟨y,_,rfl⟩ := mem_image.mp hh
  rw [Zero.rep_cast]

theorem spectrum_card (o : ℕ) [NeZero o] : (spectrum o).card ≤ o :=
  card_image_le.trans (by simp [ZMod.card])

theorem limited (hh : h ∈ spectrum n) : 2*|h| ≤ (n:ℤ) := by
  simpa only [(mem_spectrum.mp hh)] using Zero.rep_size (h:ZMod n)

def residueLift (m : ℕ) [NeZero m] (a : ℤ) (i : ZMod n) :=
  representative ((-a + m*(i.val:ℤ):ℤ):ZMod (m*n))

theorem lift_cast (a : ℤ) (i : ZMod n) :
    (residueLift m a i:ZMod (m*n)) = ((-a + m*(i.val:ℤ):ℤ):ZMod (m*n)) :=
  Zero.rep_cast _

theorem lift_active (m : ℕ) [NeZero m] (a : ℤ) (i : ZMod n) :
    activate m (residueLift m a i) a := by
  have he := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (lift_cast (m := m) a i)
  have ht := dvd_trans (show (m:ℤ) ∣ (↑(m*n):ℤ) by push_cast;exact dvd_mul_right ..) he
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
  simp only [Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_self,zero_mul,add_zero,sub_eq_zero] at ht
  rw [activate,← ht,neg_add_cancel]

theorem lift_inj (a : ℤ) : Function.Injective (residueLift (n := n) m a) := by
  intro i j he
  have hh := (lift_cast (m := m) a i).symm.trans ((congrArg (fun z : ℤ => (z:ZMod (m*n))) he).trans
    (lift_cast (m := m) a j))
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Nat.cast_mul,add_sub_add_left_eq_sub,← mul_sub,
    mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne m : (m:ℤ) ≠ 0)] at hh
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mpr hh

theorem lift_surj (a : ℤ) (hh : h ∈ spectrum (m*n)) (he : activate m h a) :
    ∃ i : ZMod n, residueLift m a i = h := by
  obtain ⟨z,hz⟩ : (m:ℤ) ∣ h+a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_add];exact he)
  let i := (z:ZMod n)
  have he' : ((i.val:ℤ):ZMod n) = (z:ZMod n) := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hc := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he'
  have ht : ((-a+m*(i.val:ℤ):ℤ):ZMod (m*n)) = (h:ZMod (m*n)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Nat.cast_mul]
    rw [show h - (-a + m*(i.val:ℤ)) = m*(z-(i.val:ℤ)) by linarith]
    exact mul_dvd_mul_left _ hc
  exact ⟨i,by rw [residueLift,ht,mem_spectrum.mp hh]⟩

theorem spectrum_sum (m n : ℕ) [NeZero m] [NeZero n] (a : ℤ) (V : ℤ → ℂ) :
    (∑ h ∈ spectrum (m*n) with activate m h a, V h) =
      ∑ i : ZMod n, V (residueLift m a i) := by
  symm
  refine sum_nbij (residueLift m a) (fun i _ => mem_filter.mpr
    ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,lift_active _ _ _⟩) (lift_inj a).injOn ?_ (fun _ _ => rfl)
  intro h hh
  obtain ⟨hs,ha⟩ := mem_filter.mp hh
  obtain ⟨i,hi⟩ := lift_surj a hs ha
  exact ⟨i,mem_univ _,hi⟩

end
end
end Collisions.Determinant

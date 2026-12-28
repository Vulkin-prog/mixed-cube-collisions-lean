module

public import MixedCube.NormalizedKernel
public import MixedCube.JointDensity
public import FreeNumerator.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The number of unit multiples that can activate one frequency -/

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


def activate (m : ℕ) (h : ℤ) (a : ZMod m) : Prop := (h:ZMod m)+a = 0

def images (h : ℤ) (a : ZMod m) := univ.filter (fun v : (ZMod m)ˣ => activate m h (v.val*a))

def index (a : ZMod m) := m.gcd a.val

theorem index_pos (a : ZMod m) : 0 < index a := Nat.gcd_pos_of_pos_left _ (NeZero.pos _)

theorem index_dvd (hv : v₀ ∈ images h j₀) : index j₀ ∣ h.natAbs := by
  have he : (((h+v₀.val.val*(j₀.val:ℤ)):ℤ):ZMod m) = 0 := by
    simpa using (show (h:ZMod m)+v₀.val*j₀ = 0 from (mem_filter.mp hv).2)
  have hc : (index j₀:ℤ) ∣ (m:ℤ) := by exact_mod_cast Nat.gcd_dvd_left m j₀.val
  have hd : (index j₀:ℤ) ∣ (j₀.val:ℤ) := by exact_mod_cast Nat.gcd_dvd_right m j₀.val
  exact Int.natCast_dvd.mp ((dvd_add_left (dvd_mul_of_dvd_right hd (v₀.val.val:ℤ))).mp
    (hc.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)))

theorem images_bound (h : ℤ) (a : ZMod m) : (images h a).card ≤ index a := by
  let f (z : (ZMod m)ˣ) := z.val
  rw [← card_image_of_injective (images h a) (show Function.Injective f from Units.val_injective)]
  have he : index a = m.gcd ((a.val:ℤ).natAbs) := by rw [Int.natAbs_natCast];rfl
  rw [he]
  refine Zero.modular_ambiguity _ ?_
  intro i hi j hj
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
  have hz' : (h:ZMod m)+z.val*a=0 := (mem_filter.mp hz).2
  have ht' : (h:ZMod m)+t.val*a=0 := (mem_filter.mp ht).2
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val,f,sub_mul,mul_comm a]
  exact sub_eq_zero.mpr (add_left_cancel (hz'.trans ht'.symm))

theorem images_point (h : ℤ) (a : ZMod m) :
    (images h a).card * |(h:ℝ)|⁻¹ ≤ (index a:ℝ)*unitMass (index a) h.natAbs := by
  by_cases hh : index a ∣ h.natAbs
  · rw [unitMass,ite_eq_left hh]
    simpa using mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (images_bound h a) : ((images h a).card:ℝ) ≤ index a)
      (by positivity : 0 ≤ |(h:ℝ)|⁻¹)
  have he : images h a = ∅ := eq_empty_of_forall_notMem fun _ h => hh (index_dvd h)
  simp [he,unitMass,hh]

end
end
end Collisions.Determinant

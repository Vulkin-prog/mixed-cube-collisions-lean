module

public import MixedCube.SpectralCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The full smoothed determinant sum and linear congruences -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks Axes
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

variable {W₀ : Point → Point → ℂ} {χ : Point → ℂ}

variable {p₁ : ℕ} [Fact p₁.Prime]

variable [Fact p.Prime]


theorem smoothed (rule : ModeRule L T) (ht : 0 ≤ T) (hc : Clearance F Q L p₁ m)
    (hr : stable R₀) (hz : Zero.Ready (Q.multiple c) H F.outer U m n j)
    (hh : Height F n) (hw : Supported R₀ F W₀) (hb : Fourier m W₀ B) :
    ‖∑ x ∈ visible (square F.outer), fibre F x m W₀ * (Q.multiple c).weight x‖ ≤
      B*smoothCost F (Q.multiple c) R₀ p₁ n j L T U := by
  rw [← hw.sum]
  exact hb _ _ (one_tone rule ht hc hr hz hh)

/-- A signed divisor of the period may be used. -/
theorem Fourier.dvd (hd : t ∣ (m:ℤ)) (α β : Point) :
    Fourier m (fun x w => if t ∣ dot α x + dot β w then 1 else 0) 1 := by
  obtain ⟨s,hs⟩ := hd
  have hn : s ≠ 0 := by
    rintro rfl
    simp [NeZero.ne m] at hs
  have hz (z : ℤ) : (((s*z:ℤ):ZMod m) = 0) ↔ t ∣ z := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,hs,mul_comm t,mul_dvd_mul_iff_left hn]
  let V (i : ZMod m) := tone m ((i.val*s:ℤ) • α) ((i.val*s:ℤ) • β)
  have he (x w : Point) (i : ZMod m) : V i x w =
      Spectrum.wave ((s*(dot α x+dot β w):ℤ):ZMod m) i := by
    unfold V tone first Spectrum.wave
    rw [← AddChar.map_add_eq_mul]
    congr 1
    have hu (a b : Point) (s : ℤ) : dot (s • a) b = s * dot a b := by simp [dot];ring
    simp only [hu,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val];ring
  have he' : (fun x w => if t ∣ dot α x + dot β w then (1:ℂ) else 0) = 𝔼 i, V i := by
    funext x w
    simp only [expect_apply,he,Spectrum.wave_mean,hz]
  rw [he']
  exact Fourier.average fun _ => Fourier.basic _ _ _

theorem Fourier.prod {s : Finset ι} {W : ι → Point → Point → ℂ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Fourier m (W i) (b i)) : Fourier m (∏ i ∈ s, W i) (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact Fourier.const _ (z := 1) (by simp)
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end
end
end Collisions.Determinant

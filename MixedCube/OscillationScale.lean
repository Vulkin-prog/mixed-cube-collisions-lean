module

public import MixedCube.ScaleReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Converting the auxiliary-prime bound into the density saving -/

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

variable {p₁ : ℕ} [Fact p₁.Prime]


omit [NeZero m] in
theorem Reserve.high_mass (hs : Reserve L Y U) (hm : (m:ℝ) ≤ L^98) :
    harmonicMass (cap m L) ≤ U := by
  have hp := hs.pos
  refine hs.harmonic ((Nat.floor_le (by positivity)).trans ?_)
  rw [hs.scale,← pow_mul]
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le 25)).trans
    ((pow_add L 98 25).symm.le.trans (pow_le_pow_right₀ hs.one (by decide)))

omit [NeZero m] in
theorem Reserve.high_fee (hs : Reserve L Y U) (hm : (m:ℝ) ≤ L^98) :
    allowance m L ≤ 2*U^2 := by
  have hh : (m:ℝ) ≤ Y^20 := hm.trans (by
    rw [hs.scale,← pow_mul];exact pow_le_pow_right₀ hs.one (by decide))
  rw [allowance,sq,← mul_assoc]
  have hu := hs.counts.pos
  have hv := harmonic_nn (cap m L)
  gcongr
  · exact hs.counts.tau _ hh
  · exact hs.high_mass hm

omit [Fact p₁.Prime] in
theorem prime_saved (hl : 1 ≤ L) (hp : L^2304 ≤ (p₁:ℝ)) :
    gain p₁ ≤ 1/L^9 ∧ L^1152 ≤ √(p₁:ℝ) := by
  have h := zero_lt_one.trans_le hl
  constructor
  · rw [gain,rpow_neg (Nat.cast_nonneg _),← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact (le_of_eq (by rw [← Real.rpow_natCast_mul h.le,
      show ((2304:ℕ):ℝ)*(1/256:ℝ) = ((9:ℕ):ℝ) by norm_num,Real.rpow_natCast] :
        L^9 = (L^2304)^(1/256:ℝ))).trans (Real.rpow_le_rpow (by positivity) hp (by norm_num))
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by rw [← pow_mul];exact hp)

omit [NeZero m] [Fact p₁.Prime] in
theorem high_uniform (hs : Reserve L Y U) (hf : Smooth F L)
    (hm : (m:ℝ) ≤ L^98) (hp : L^2304 ≤ (p₁:ℝ)) (R₀ : Finset (Residue m)) :
    highCost F R₀ p₁ L U ≤
      2*U^3*(F.outer^2*Column.density R₀/L^9 + Y^2/L^16) := by
  obtain ⟨hg,hr⟩ := prime_saved hs.one hp
  have hl := hs.pos
  have hu := hs.counts.pos
  have ha := harmonic_nn (cap m L)
  have hc : 0 ≤ Column.density R₀ := by unfold Column.density;positivity
  have hv : 0 ≤ allowance m L := by unfold allowance;positivity
  rw [highCost,mul_add,mul_add (2*U^3)]
  refine add_le_add ?_ ?_
  · have hi : gain p₁*(Column.density R₀ * allowance m L) ≤
        (1/L^9)*(Column.density R₀ * (2*U^2)) := by gcongr;exact hs.high_fee hm
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ U*F.outer^2)).trans_eq (by ring)
  calc
    _ ≤ U*(L^4802)^2*(2*L^98*U/L^1152) := by
      have := F.outer_pos
      gcongr
      · exact hf.box
      · exact hs.high_mass hm
    _ = 2*U^2*(Y^2/L^16)/L^1034 := by rw [hs.scale];field_simp
    _ ≤ 2*U^2*(Y^2/L^16) := div_le_self (by positivity) (one_le_pow₀ hs.one)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs.counts.one (by decide : 2 ≤ 3)) (by norm_num)) (by positivity)

end
end
end Collisions.Determinant

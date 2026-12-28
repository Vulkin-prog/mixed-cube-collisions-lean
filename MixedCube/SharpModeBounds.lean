module

public import MixedCube.SharpInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Checking all uniform hypotheses on the two mode estimates -/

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

variable [Fact p.Prime]


namespace Feasible

variable (hs : Reserve L Y U) (hf : Feasible F Q L Y M U m c)
include hs

theorem limit {n : ℕ} (hn : (n:ℝ) ≤ L^98) : (n:ℝ) ≤ Y^20 :=
  hn.trans (by rw [hs.scale,← pow_mul];exact pow_le_pow_right₀ hs.one (by decide))

include hf

omit [NeZero m] in
theorem ready : Zero.Ready (Q.multiple c) (L^6) F.outer U m (horizon Y) (cutoff L) := by
  have ht := hs.pos
  have hu := zero_lt_one.trans_le hs.counts.scale
  have hh := hf.smooth.box.trans hf.bound.side
  have hi := hs.horizon_bounds.1
  have hx : 4 ≤ Y^6 := (show 4 ≤ Y by linarith [hs.ylarge]).trans
    (le_self_pow₀ hs.counts.scale (by decide))
  refine ⟨hf.chart hs,F.outer_pos.le,?_,?_,?_,?_,?_,?_⟩
  · exact Nat.cast_pos.mp ((pow_pos ht _).trans_le hs.cutoff_bounds.1)
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    refine (mul_le_mul hs.cutoff_bounds.2 hf.period (by positivity) (by positivity)).trans ?_
    rw [← pow_add];exact (pow_le_pow_right₀ hs.one (by decide)).trans hf.prime
  · refine (add_le_add hh (mul_le_mul_of_nonneg_left hf.upper (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    have he : 3 ≤ Y^7 := (show 3 ≤ Y by linarith [hs.ylarge]).trans
      (le_self_pow₀ hs.counts.scale (by decide))
    exact (le_of_eq (by ring : Y^2+2*Y^2 = 3*Y^2)).trans
      (((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring : Y^7*Y^2 = Y^9)).trans hi)
  · have hl : L^6 ≤ Y := by rw [hs.scale];exact pow_le_pow_right₀ hs.one (by decide)
    exact (mul_le_mul (mul_le_mul hx hl (by positivity) (by positivity)) hh F.outer_pos.le
      (by positivity)).trans ((le_of_eq (by ring : Y^6*Y*Y^2 = Y^9)).trans hi)
  · exact hs.counts.tau _ (limit hs ((hf.rows.den 2).trans (pow_le_pow_right₀ hs.one (by decide))))
  exact fun q hq => hs.counts.tau _ ((Nat.cast_le.mpr hq).trans (limit hs hf.period))

omit [NeZero m] in
theorem flat : flatCost F (Q.multiple c) (horizon Y) (cutoff L) U ≤ U^12*(Y^2/L^16) :=
  flat_uniform hs hf.aspect (hf.upper.trans (pow_le_pow_right₀ hs.counts.scale (by decide)))
    hs.horizon_bounds.2 hf.rows.small (hf.rows.den 3) hf.few hs.cutoff_bounds.1
    (limit hs (hs.cutoff_bounds.2.trans (pow_le_pow_right₀ hs.one (by decide))))

omit [NeZero m] in
theorem edge : edgeCost F U (L^4802) (U*L^4782) ≤ U^3*(Y^2/L^16) := by
  have ht := hs.pos
  have hv := hs.counts.pos
  have hh : (F.gates.card:ℝ) ≤ 1024 := by exact_mod_cast (show F.gates.card ≤ 1024 by have := hf.few;omega)
  calc
    _ = (F.gates.card*54:ℝ)*U^2*(Y^2/L^16) := by unfold edgeCost;rw [hs.scale];field_simp;ring
    _ ≤ U*U^2*(Y^2/L^16) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [hs.ample]) (sq_nonneg _)) (by positivity)
    _ = _ := by ring

end Feasible

end
end
end Collisions.Determinant

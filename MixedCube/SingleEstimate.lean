module

public import MixedCube.ModeRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # One retained frequency with full dependence on its density -/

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


omit [NeZero m] [Fact p₁.Prime] in
theorem phase_bound (hc : Clearance F Q L p₁ m) (hh : h ∈ retained m L) :
    |((h * F.det0:ℤ):ℝ)| ≤ m*L^34*F.inner^2 := by
  have hp := hc.smooth.pos
  rw [Int.cast_mul,abs_mul]
  refine (mul_le_mul (mem_retained.mp hh).2 hc.smooth.boundary (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc (m:ℝ),← pow_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.smooth.one (by decide)) (Nat.cast_nonneg _))
    (sq_nonneg _)

omit [Fact p₁.Prime] in
theorem Clearance.scaled (hc : Clearance F Q L p₁ m) (hh : h ∈ retained m L)
    (E : Finset (Residue m)) (α β : Point) (c : ℕ) :
    Scaled (modeData E F.det0 h α β Q c) L F.inner F.outer (L^55) (L^4) :=
  ⟨hc.smooth.radius,F.nested,hc.modulus,by positivity,le_rfl,le_rfl,phase_bound hc hh⟩

def modeSum (F : Tube) (Q : Quad p) (E : Finset (Residue m))
    (α β : Point) (c : ℕ) (s h : ℤ) :=
  ∑ x ∈ visible (square F.outer), restricted E F x α β s h * (Q.multiple c).weight x

omit [Fact p₁.Prime] in
theorem mode_eq (E : Finset (Residue m)) (F : Tube) (Q : Quad p)
    (α β : Point) (c : ℕ) (s : ℤ) (hh : h ≠ 0) :
    modeSum F Q E α β c s h =
      price m h * total (modeData E F.det0 h α β Q c) (envelope F (freq m h) s) F.outer := by
  rw [modeSum,total,mul_sum]
  exact sum_congr rfl fun _ hx => mode_fit (mem_visible.mp hx).2 hh _ _ _ _ _ _ _

theorem single_bound (rule : ModeRule L T) (hc : Clearance F Q L p₁ m)
    (hs : |(s:ℝ)| ≤ F.width) (hh : h ∈ retained m L)
    (E : Finset (Residue m)) (α β : Point) (c : ℕ) :
    ‖modeSum F Q E α β c s h‖ ≤ price m h *
      (T*aim p₁ F.outer (sliceMass E h (red m β))) := by
  rw [mode_eq E F Q α β c s (mem_retained.mp hh).1,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (price_nn _ _),← mode_mass E F.det0 h α β Q c]
  exact mul_le_mul_of_nonneg_left
    (rule hc.band (hc.scaled hh _ _ _ _) (hc.valid hh _ _ _ _)
      (hc.smooth.annular (freq_low hh) hs)) (price_nn _ _)

end
end
end Collisions.Determinant

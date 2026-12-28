module

public import MixedCube.SharpModeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The two distinct savings for a sharp determinant region -/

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


def savings (Y L M : ℝ) (c : ℕ) (E : Finset (Residue m)) :=
  Y^2/L^16 + (L*M/(c:ℝ))^2 * Column.density E / L^9

omit [NeZero m] in
theorem savings_nonneg (hl : 0 ≤ L) (Y M : ℝ) (c : ℕ) (E : Finset (Residue m)) :
    0 ≤ savings Y L M c E := by unfold savings Column.density;positivity

theorem collect_fees (hu : 5 ≤ U) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (_hc : 0 ≤ C) (h : C ≤ U^2*B) :
    U^3*A + U^100*(U*A + (U^12*A + 2*U^3*(C+A))) ≤ U^113*(A+B) := by
  have hh : 1 ≤ U := by linarith
  have ht := zero_lt_one.trans_le hh
  calc
    _ ≤ U^3*A + U^100*(U*A + (U^12*A + 2*U^3*(U^2*B+A))) := by gcongr
    _ = U^3*A+U^101*A+U^112*A+2*U^105*B+2*U^103*A := by ring
    _ ≤ U^112*A+U^112*A+U^112*A+2*U^112*B+2*U^112*A := by
      gcongr <;> decide
    _ ≤ 5*U^112*(A+B) := by linarith [show 0 ≤ U^112*B by positivity]
    _ ≤ _ := by
      rw [show (113:ℕ) = 112+1 by rfl,pow_succ' U 112]
      gcongr

theorem determinant_saving (hs : Reserve L Y U) (hf : Feasible F Q L Y M U m c)
    (hr : stable R₀) (hw : Supported R₀ F W₀) (hb : Fourier m W₀ (U^100))
    (hu : ∀ x w, ‖W₀ x w‖ ≤ 1) :
    ‖sharpSum F (L^4802) W₀ (Q.multiple c)‖ ≤ U^113*savings Y L M c R₀ := by
  obtain ⟨q,hq,hl,hp,hn⟩ := hs.select hf.bound.nonzero hf.bound.height
  have : Fact q.Prime := ⟨hq⟩
  have ht := hs.pos
  have hv := hs.counts.pos
  have hc : Clearance F Q L q m :=
    ⟨hf.smooth,hl,(pow_le_pow_right₀ hs.one (by decide)).trans hp,hn,hf.period,
      hf.rows.rows,hf.rows.ne⟩
  refine (determinant_bound hs.modes hv.le hc hr (hf.ready hs) (hf.height hs) hw hb
    hf.bound hs.counts hu).trans ?_
  have hd : 0 ≤ Column.density R₀ := by unfold Column.density;positivity
  have ha := high_uniform hs hf.smooth hf.period hp R₀
  refine (add_le_add (hf.edge hs) (mul_le_mul_of_nonneg_left (add_le_add
    (tail_uniform hs hf.smooth) (add_le_add (hf.flat hs) ha)) (by positivity))).trans ?_
  rw [savings]
  refine collect_fees (by linarith [hs.ample]) (by positivity) (by positivity) (by positivity) ?_
  have ho := F.outer_pos
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ho.le hf.aspect.area 2) hd) (by positivity : 0 ≤ L^9)).trans_eq (by ring)

end
end
end Collisions.Determinant

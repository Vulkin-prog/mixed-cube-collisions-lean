module

public import MixedCube.LiftedMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Checking the hypotheses for all retained nonzero modes -/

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


def ModeRule (L T : ℝ) :=
  ∀ {p m : ℕ} [Fact p.Prime] [NeZero m] {G : Data m 4}
    {B R H U : ℝ} {Ψ : Point → ℂ},
    PrimeBand L p → Scaled G L B R H U → Valid G p U → Annular B R H Ψ →
      ‖total G Ψ R‖ ≤ T * aim p R (mass G)

theorem eventually_rule (he : 0 < ε) : ∀ᶠ L : ℝ in atTop, ModeRule L (L^ε) :=
  lemma_10_1 he

structure Clearance (F : Tube) (Q : Quad p) (L : ℝ) (p₁ m : ℕ) : Prop where
  smooth : Smooth F L
  band : PrimeBand L p₁
  big : L^124 ≤ (p₁:ℝ)
  volume : (F.det0:ZMod p₁) ≠ 0
  modulus : (m:ℝ) ≤ L^98
  rows : ∀ i, size (Q.nums i) ≤ L^4
  ne : ∀ i, Q.nums i ≠ 0

theorem freq_low (hh : h ∈ retained m L) : |freq m h| ≤ L^25 := by
  rw [freq,abs_div,Nat.abs_cast,div_le_iff₀ (by exact_mod_cast NeZero.pos m : 0 < (m:ℝ)),mul_comm]
  exact (mem_retained.mp hh).2

omit [NeZero m] [Fact p₁.Prime] in
theorem Clearance.below (h : Clearance F Q L p₁ m) : (m:ℝ)*L^25 < p₁ := by
  have hp := h.smooth.pos
  have hl := h.smooth.large
  have ht := mul_le_mul_of_nonneg_right h.modulus (pow_nonneg hp.le 25)
  rw [← pow_add] at ht
  exact ht.trans_lt ((pow_lt_pow_right₀ (by linarith : 1 < L)
    (by decide : 98+25 < 124)).trans_le h.big)

theorem Clearance.valid (hc : Clearance F Q L p₁ m) (hh : h ∈ retained m L)
    (E : Finset (Residue m)) (α β : Point) (c : ℕ) :
    Valid (modeData E F.det0 h α β Q c) p₁ (L^4) := by
  have hl := hc.smooth.one
  have hm := NeZero.pos m
  have hp : (m:ℝ) < p₁ := (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_pow₀ (n := 25) hl)).trans_lt hc.below
  have hh' := mem_retained.mp hh
  have hn := small_red (p := p₁) (hh'.2.trans_lt hc.below) hh'.1
  refine ⟨?_,?_,hc.rows,hc.ne,?_⟩
  · intro he
    exact (Nat.cast_lt.mp hp).not_ge (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff _ _).mp he))
  · simpa only [modeData,Int.cast_mul] using mul_ne_zero hn hc.volume
  exact (pow_le_pow_right₀ hl (by decide : 4 ≤ 25)).trans_lt
    ((le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hl) _)
      (by exact_mod_cast hm : 1 ≤ (m:ℝ))).trans_lt hc.below)

end
end
end Collisions.Determinant

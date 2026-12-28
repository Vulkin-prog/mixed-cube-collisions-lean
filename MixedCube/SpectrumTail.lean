module

public import MixedCube.ShiftDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A common truncation independent of the primitive point -/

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


def core (m : ℕ) (L : ℝ) := insert (0:ℤ) (retained m L)

theorem core_iff (m : ℕ) [NeZero m] (hl : 1 ≤ L) :
    h ∈ core m L ↔ |freq m h| ≤ L^25 := by
  rw [core,mem_insert,mem_retained,or_and_left,iff_true_intro (em (h = 0)), true_and,
    freq,abs_div,Nat.abs_cast,div_le_iff₀ (by exact_mod_cast NeZero.pos m : 0 < (m:ℝ)),mul_comm]
  refine ⟨fun h => h.elim ?_ id,Or.inr⟩
  intro he
  rw [he,Int.cast_zero,abs_zero]
  exact mul_nonneg (pow_nonneg (zero_le_one.trans hl) _) (Nat.cast_nonneg _)

theorem common_part (hF : Smooth F L) (hx : F.Short x) (hn : x.1 = (n:ℤ)) :
    core m L ⊆ spectrum (m*n) := by
  intro i hi
  have he := hF.low hx ((core_iff m hF.one).mp hi)
  have hc : (0:ℝ) < m := by exact_mod_cast NeZero.pos _
  rw [freq,abs_div,Nat.abs_cast,div_lt_div_iff₀ hc (by norm_num : (0:ℝ)<2),
    hn,Int.cast_natCast] at he
  rw [mem_spectrum]
  refine Zero.rep_of_short ?_
  rw [mul_comm,Nat.cast_mul,mul_comm (m:ℤ)]
  exact_mod_cast he

theorem mode_range (hn : x.1 = (n:ℤ)) (hh : h ∈ spectrum (m*n)) :
    |freq m h| ≤ (x.1:ℝ)/2 := by
  have hc : (0:ℝ) < m := by exact_mod_cast NeZero.pos _
  rw [freq,abs_div,Nat.abs_cast,div_le_div_iff₀ hc (by norm_num : (0:ℝ)<2),
    hn,Int.cast_natCast,mul_comm,mul_comm (n:ℝ)]
  exact_mod_cast limited hh

theorem clip_tail (hF : Smooth F L) (hx : F.Short x) (hn : x.1 = (n:ℤ))
    (hm : (m:ℝ) ≤ L^98) (α β : Point) :
    ‖∑ h ∈ spectrum (m*n) \ core m L,
      𝔼 v : F.Sample, singleMode F x m α β (displacement v) h‖ ≤ 1/L^1100 := by
  have hp := hF.pos
  have hh (i : ℤ) (hi : i ∈ spectrum (m*n) \ core m L) :=
    hF.tail_mode hx (lt_of_not_ge (mt (core_iff m hF.one).mpr (mem_sdiff.mp hi).2))
      (mode_range hn (mem_sdiff.mp hi).1) α β
  refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hu : (n:ℝ) ≤ L^4802 := by
    have := (le_abs_self _).trans ((size_fst _).trans (hx.2.trans hF.box))
    rw [hn,Int.cast_natCast] at this
    exact this
  have ht := Nat.cast_le (α := ℝ) |>.mpr
    ((card_le_card (sdiff_subset : spectrum (m*n) \ core m L ⊆ spectrum (m*n))).trans (spectrum_card _))
  rw [Nat.cast_mul] at ht
  refine (mul_le_mul_of_nonneg_right (ht.trans (mul_le_mul hm hu (Nat.cast_nonneg _)
    (by positivity))) (by positivity)).trans_eq ?_
  rw [← pow_add,show (6000:ℕ) = 98+4802+1100 from rfl,pow_add L (98+4802)]
  field_simp

end
end
end Collisions.Determinant

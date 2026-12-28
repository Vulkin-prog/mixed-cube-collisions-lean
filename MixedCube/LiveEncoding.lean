module

public import MixedCube.PatternScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Encoding the surviving configurations in the count from Lemma 7.2 -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}


def encode (w : Stage) (z : Row × Row) : Second.Summand :=
  ⟨⟨z.1.s.toNat,minor z,z.1.l,z.1.arm w,z.2.arm w⟩,(z.1.t,z.1.v w),z.1.g⟩

theorem Row.Valid.recover (h₁ : o₁.Valid w) (h₂ : o₂.Valid w)
    (hk : o₁.key = o₂.key) (ha : o₁.arm w = o₂.arm w) : o₁ = o₂ := by
  obtain ⟨hg,hs,ht,hl⟩ := key_eq hk
  have hp := congrArg Arm.p ha
  have hr := congrArg Arm.r ha
  have hj := congrArg Arm.j ha
  have hu := congrArg Arm.k ha
  simp only [arm] at hp hr hj hu
  refine Row.ext hg hs ht hl hp hr ?_ ?_ ?_
  · have hh := h₁.line
    rw [hs,ht,hl,hp,hr,h₂.line] at hh
    exact mul_left_cancel₀ h₂.rn hh.symm
  · have hh := h₁.j_eq
    rw [hl,hj,hs,hr,same_v hk,← h₂.j_eq] at hh
    exact mul_left_cancel₀ h₂.lp.ne' hh
  have hh := h₁.k_eq
  rw [hp,hu,ht,hr,same_u hk,← h₂.k_eq] at hh
  exact mul_left_cancel₀ h₂.pp.ne' hh

theorem encode_inj (w : Stage) (G R : ℝ) :
    Set.InjOn (encode w) (↑(live w G R)) := by
  intro i hi j hj he
  have hu := live_iff.mp hi
  have hv := live_iff.mp hj
  have hg := congrArg Second.Summand.g he
  have ht := congrArg (fun z : Second.Summand => z.z.1) he
  have hh := congrArg Second.Summand.data he
  have hs := congrArg Second.Base.s hh
  have hl := congrArg Second.Base.ell hh
  have ha := congrArg Second.Base.left hh
  have hb := congrArg Second.Base.right hh
  simp only [encode] at hg ht hs hl ha hb
  have hs' : i.1.s = j.1.s := by have := hu.fst.sp;have := hv.fst.sp;omega
  have hk : i.1.key = j.1.key := Prod.ext hg (Prod.ext hs' (Prod.ext ht hl))
  exact Prod.ext (hu.fst.recover hv.fst hk ha)
    (hu.snd.recover hv.snd (hu.key.symm.trans (hk.trans hv.key)) hb)

namespace Live
variable (h₁ : Live w G R z₃)
include h₁

theorem s_cast : ((encode w z₃).data.s:ℤ) = z₃.1.s := Int.toNat_of_nonneg h₁.fst.sp.le
theorem s_real : ((encode w z₃).data.s:ℝ) = z₃.1.s := by rw [← h₁.s_cast,Int.cast_natCast]

theorem mod_unit : (encode w z₃).data.modulus.Coprime (encode w z₃).data.s := by
  have hr : IsCoprime z₃.2.r z₃.1.s := h₁.s_eq ▸ h₁.snd.sr.symm
  have hp : IsCoprime z₃.2.p z₃.1.s := h₁.s_eq ▸ h₁.snd.ps
  have hc := Int.isCoprime_iff_nat_coprime.mp
    ((h₁.fst.sr.symm.mul_left hr).mul_left ((h₁.fst.sl.symm.mul_left h₁.fst.ps).mul_left hp))
  rw [Int.natAbs_mul,Int.natAbs_mul z₃.1.r,← h₁.s_cast,Int.natAbs_natCast] at hc
  refine Nat.Coprime.of_dvd_left (Nat.mul_dvd_mul ?_ (dvd_refl _)) hc
  exact Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)

theorem mod_lower :
    w.L^3 ≤ ((encode w z₃).data.three.natAbs:ℝ) := by
  have hl := w.lp
  simp only [Second.Base.three,encode,Row.arm]
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_mul,Int.cast_mul,abs_mul,abs_mul]
  have h := mul_le_mul (mul_le_mul (Stage.pool_large h₁.fst.l).le
    (Stage.pool_large h₁.fst.p).le hl.le (abs_nonneg _))
    (Stage.pool_large h₁.snd.p).le hl.le (by positivity)
  exact (le_of_eq (by ring : w.L^3 = w.L*w.L*w.L)).trans h

end Live

end
end
end Collisions.Bilinear

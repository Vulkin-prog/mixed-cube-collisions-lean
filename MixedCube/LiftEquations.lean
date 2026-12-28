module

public import MixedCube.CanonicalBezout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Exact lifting to both full moduli and the first-column size condition -/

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


def lifting (l p u v j n : ℤ) := v*p-u*l+j*n

theorem lift_fst (hs : s ≠ 0) (hl : l ≠ 0)
    (hu : s*u-t*v = a) (hn : s*p-t*l = r*n) (hm : l*m = j*s+r*v) :
    g*l ∣ lifting l p u v j n ↔ g*s ∣ m*n-a := by
  rw [← mul_dvd_mul_iff_left hs]
  have he : s*lifting l p u v j n = l*(m*n-a) := by
    unfold lifting
    linear_combination v*hn - n*hm - l*hu
  rw [he,show s*(g*l) = l*(g*s) by ring,mul_dvd_mul_iff_left hl]

theorem lift_snd (ht : t ≠ 0) (hp : p ≠ 0)
    (hu : s*u-t*v = a) (hn : s*p-t*l = r*n) (hm : p*m = k*t+r*u) :
    g*p ∣ lifting l p u v k n ↔ g*t ∣ m*n-a := by
  rw [← mul_dvd_mul_iff_left ht]
  have he : t*lifting l p u v k n = p*(m*n-a) := by
    unfold lifting
    linear_combination u*hn - n*hm - p*hu
  rw [he,show t*(g*p) = p*(g*t) by ring,mul_dvd_mul_iff_left hp]

namespace Row.Valid
variable (h₁ : Valid w o)
include h₁

theorem line : o.s*o.p-o.t*o.l = o.r*o.n := h₁.rel

theorem lift_one : o.g*o.l ∣ lifting o.l o.p (o.u w) (o.v w) (o.j w) o.n :=
  (lift_fst h₁.sp.ne' h₁.lp.ne' h₁.bezout h₁.line h₁.j_eq).mpr h₁.fst

theorem lift_two : o.g*o.p ∣ lifting o.l o.p (o.u w) (o.v w) (o.k w) o.n :=
  (lift_snd h₁.tp.ne' h₁.pp.ne' h₁.bezout h₁.line h₁.k_eq).mpr h₁.snd

theorem entry_eq : o.s*o.b w = o.t*o.l*o.m+w.a*o.r := by
  unfold Row.b
  linear_combination o.r*h₁.bezout - o.t*h₁.j_eq

theorem exit_eq : o.b w+(o.k w-o.j w)*o.t = o.p*o.y := by
  unfold Row.b
  rw [h₁.k_eq]
  ring

theorem exclude_eq : o.s*(o.p*o.m-o.b w) = o.r*(o.m*o.n-w.a) := by
  linear_combination o.m*h₁.line - h₁.entry_eq

theorem exclude : o.p*o.m ≠ o.b w := by
  have hn := mul_ne_zero h₁.rn (sub_ne_zero.mpr h₁.off)
  rw [← h₁.exclude_eq] at hn
  exact sub_ne_zero.mp (right_ne_zero_of_mul hn)

theorem ratio_div : o.r ∣ o.p*o.m-o.b w :=
  h₁.sr.symm.dvd_of_dvd_mul_left ⟨_,h₁.exclude_eq⟩

theorem band : Row.band w (o.b w) := h₁.span _ h₁.entry_eq

theorem bp : 0 < o.b w :=
  Int.cast_pos.mp ((div_pos (mul_pos w.lp w.mp) (by norm_num : (0:ℝ) < 4)).trans_le h₁.band.1)

theorem htest (h : o.m.gcd w.a ≤ m₀) (hc : (c ∣ w.a)) (hb : c ∣ o.b w) :
    c ∣ o.m ∧ c.natAbs ≤ m₀ := by
  have hx : c ∣ o.t*o.l*o.m := by
    have := dvd_sub (dvd_mul_of_dvd_right hb o.s) (dvd_mul_of_dvd_left hc o.r)
    rwa [h₁.entry_eq,add_sub_cancel_right] at this
  have ha := ((h₁.ta.mul_left h₁.la).symm.of_isCoprime_of_dvd_left hc).dvd_of_dvd_mul_left hx
  exact ⟨ha,(Nat.le_of_dvd (Int.gcd_pos_of_ne_zero_left _ h₁.mp.ne')
    (Int.dvd_gcd (by simpa using ha) (by simpa using hc))).trans h⟩

end Row.Valid

end
end
end Collisions.Bilinear

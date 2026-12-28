module

public import MixedCube.PartnerCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A nonzero prime difference at the vanishing first minor -/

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


def firstMinor (o v : Row) := v.r*o.m-o.r*v.m
def secondMinor (o v : Row) := v.r*o.p*o.y-o.r*v.p*v.y

def obstruct (o v : Row) :=
  v.p = o.p ∨ v.p ∣ o.r ∨ secondMinor o v = 0

theorem obstruction (_ho : o₁.Valid w) (hv : o₂.Valid w) (he : obstruct o₁ o₂) :
    o₂.p ∣ o₁.p*o₁.r*o₁.y := by
  rcases he with he|he|he
  · rw [he];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he _) _
  have hh : o₂.p ∣ o₂.r*(o₁.p*o₁.y) := by
    rw [← mul_assoc,sub_eq_zero.mp he]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have ha := hv.pr.dvd_of_dvd_mul_left hh
  rw [mul_comm o₁.p,mul_assoc]
  exact dvd_mul_of_dvd_right ha _

theorem obstruction_ways (ho : o.Valid w) (hi : ∀ i ∈ O, i.Valid w)
    (he : ∀ i ∈ O, obstruct o i) : Ways O Row.p (2*w.x) := by
  have hn := mul_ne_zero (mul_ne_zero ho.pp.ne' ho.rn) ho.yp.ne'
  refine signed_ways w.budget _ hn ?_ (fun i hm => obstruction ho (hi i hm) (he i hm))
  rw [Int.cast_mul,Int.cast_mul,abs_mul,abs_mul]
  have := w.yp
  refine (mul_le_mul (mul_le_mul (Stage.pool_global ho.p) ho.r_short
    (abs_nonneg _) (sq_nonneg _)) (w.dyad_le w.m_high ho.y)
      (abs_nonneg _) (by positivity)).trans ?_
  rw [← pow_add,← pow_add];exact w.ymono (by decide)

theorem minor_div (ho : o₁.Valid w) (hv : o₂.Valid w) (hk : o₂.key = o₁.key)
    (he : firstMinor o₁ o₂ = 0) : o₁.r ∣ (o₁.height:ℤ)*(o₂.p-o₁.p) := by
  have ha : o₁.r ∣ o₂.r*o₁.m := ⟨_,sub_eq_zero.mp he⟩
  have hb : o₁.r ∣ (o₁.height:ℤ)*o₂.r := by
    rw [Row.height,Int.gcd_eq_gcd_ab,add_mul,mul_right_comm,mul_comm o₁.m]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  apply ho.sr.symm.dvd_of_dvd_mul_left
  obtain ⟨_,hs,ht,hl⟩ := key_eq hk
  have hd := hv.rel
  rw [Row.diff,hs,ht,hl] at hd
  have hx := ho.rel
  rw [Row.diff] at hx
  rw [mul_left_comm,mul_sub,show o₁.s*o₂.p-o₁.s*o₁.p =
    o₂.r*o₂.n-o₁.r*o₁.n by linarith,mul_sub,← mul_assoc,← mul_assoc]
  exact dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)

theorem vanishing_ways (ho : o.Valid w) (hi : ∀ i ∈ O, i.Valid w)
    (hk : ∀ i ∈ O, i.key = o.key) (he : ∀ i ∈ O, firstMinor o i = 0)
    (hp : ∀ i ∈ O, i.p ≠ o.p) (hr : R ≤ |(o.r:ℝ)|) (hr' : 0 < R) :
    Ways O Row.p (384*w.L*o.height/R) := by
  let d := (o.height:ℤ)
  have hd : 0 < d := Int.natCast_pos.mpr ho.hpos
  have hh : d ∣ o.r := Int.gcd_dvd_right ..
  have hz : o.r/d ≠ 0 := by
    intro hz
    have := Int.ediv_mul_cancel hh
    rw [hz,zero_mul] at this
    exact ho.rn this.symm
  have hl := w.lp
  refine (ways_offset Row.p o.p (by positivity : 0 ≤ 128*w.L) hz ?_ hp ?_).mono ?_
  · intro i hm
    exact (abs_sub ..).trans (by linarith [Stage.pool_le ho.p,Stage.pool_le (hi i hm).p])
  · intro i hm
    apply (mul_dvd_mul_iff_left hd.ne').mp
    rw [mul_comm d,Int.ediv_mul_cancel hh]
    exact minor_div ho (hi i hm) (hk i hm) (he i hm)
  have ha : |(o.r:ℝ)| = |((o.r/d:ℤ):ℝ)| * o.height := by
    simpa [d,abs_mul] using (congrArg (fun z : ℤ => |(z:ℝ)|) (Int.ediv_mul_cancel hh)).symm
  rw [ha] at hr
  field_simp
  linarith

end
end
end Collisions.Bilinear

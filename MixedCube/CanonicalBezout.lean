module

public import MixedCube.PartnerAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The common Bézout solution with the first coefficient in the prescribed interval -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a c d p q r s t g l m n z e h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}


def chooseU (a s t : ℤ) := (s.gcdA t*a-1)%t + 1
def chooseV (a s t : ℤ) := (s*chooseU a s t-a)/t

theorem choose_bounds (ht : 0 < t) (s a : ℤ) :
    1 ≤ chooseU a s t ∧ chooseU a s t ≤ t := by
  unfold chooseU
  have := Int.emod_nonneg (s.gcdA t*a-1) ht.ne'
  have := Int.emod_lt_of_pos (s.gcdA t*a-1) ht
  omega

theorem choose_bezout (hc : IsCoprime s t) (a : ℤ) :
    s*chooseU a s t-t*chooseV a s t = a := by
  have hd : t ∣ s*chooseU a s t-a := by
    refine ⟨-(s.gcdB t*a+s*((s.gcdA t*a-1)/t)),?_⟩
    have hh := Int.gcd_eq_gcd_ab s t
    rw [Int.isCoprime_iff_gcd_eq_one.mp hc,Nat.cast_one] at hh
    rw [chooseU,Int.emod_def]
    linear_combination -a*hh
  rw [chooseV,Int.mul_ediv_cancel' hd];ring

theorem choose_unique {u v : ℤ} (hc : IsCoprime s t) (hl : 1 ≤ u) (ht : u ≤ t)
    (he : s*u-t*v = a) : chooseU a s t = u ∧ chooseV a s t = v := by
  have hh := choose_bezout hc a
  obtain ⟨ha,hb⟩ := choose_bounds (hl.trans ht) s a
  have hd : t ∣ s*(chooseU a s t-u) := ⟨chooseV a s t-v,by linarith⟩
  have hu : chooseU a s t-u = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (hc.symm.dvd_of_dvd_mul_left hd) (by omega)
  rw [sub_eq_zero.mp hu] at hh
  exact ⟨sub_eq_zero.mp hu,mul_left_cancel₀ (show t ≠ 0 by omega) (by linarith)⟩

namespace Row

def u (w : Stage) (o : Row) := chooseU w.a o.s o.t
def v (w : Stage) (o : Row) := chooseV w.a o.s o.t
def j (w : Stage) (o : Row) := (o.l*o.m-o.r*o.v w)/o.s
def k (w : Stage) (o : Row) := (o.p*o.y-o.r*o.u w)/o.t
def b (w : Stage) (o : Row) := o.j w*o.t+o.r*o.u w
def arm (w : Stage) (o : Row) : Arm := ⟨o.p,o.r,o.j w,o.k w⟩

theorem same_u (hk : o₁.key = o₂.key) (w : Stage) :
    o₁.u w = o₂.u w := by
  obtain ⟨_,hs,ht,_⟩ := key_eq hk
  rw [u,u,hs,ht]

theorem same_v (hk : o₁.key = o₂.key) (w : Stage) :
    o₁.v w = o₂.v w := by
  obtain ⟨_,hs,ht,_⟩ := key_eq hk
  rw [v,v,hs,ht]

namespace Valid
variable (h₁ : Valid w o)
include h₁

theorem u_bounds : 1 ≤ o.u w ∧ o.u w ≤ o.t := choose_bounds h₁.tp _ _
theorem bezout : o.s*o.u w-o.t*o.v w = w.a := choose_bezout h₁.st _

theorem j_eq : o.l*o.m = o.j w*o.s+o.r*o.v w := by
  have he : o.s ∣ (o.l*o.m-o.r*o.v w)*o.n := by
    have hd : o.s ∣ o.l*(o.m*o.n-w.a) := dvd_mul_of_dvd_right (dvd_of_mul_left_dvd h₁.fst) _
    refine (dvd_add hd (dvd_mul_right o.s (o.u w*o.l-o.v w*o.p))).trans ?_
    have hr := h₁.rel
    rw [diff] at hr
    apply dvd_of_eq
    linear_combination o.l*h₁.bezout - o.v w*hr
  rw [j,Int.ediv_mul_cancel (h₁.qn.of_mul_left_right.dvd_of_dvd_mul_right he)]
  ring

theorem k_eq : o.p*o.y = o.k w*o.t+o.r*o.u w := by
  have he : o.t ∣ (o.p*o.y-o.r*o.u w)*o.n := by
    have hd : o.t ∣ o.p*(o.y*o.n-w.a) := dvd_mul_of_dvd_right (dvd_of_mul_left_dvd h₁.snd) _
    refine (dvd_add hd (dvd_mul_right o.t (o.u w*o.l-o.v w*o.p))).trans ?_
    have hr := h₁.rel
    rw [diff] at hr
    apply dvd_of_eq
    linear_combination o.p*h₁.bezout - o.u w*hr
  rw [k,Int.ediv_mul_cancel (h₁.tn.of_mul_left_right.dvd_of_dvd_mul_right he)]
  ring

end Valid
end Row

end
end
end Collisions.Bilinear

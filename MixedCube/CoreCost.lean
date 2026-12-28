module

public import MixedCube.BlockBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The complete means for arbitrary short arguments -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.detect_line (hq : q ∈ I) (hd : d ∈ I) :
    Line (q.lcm d) (detect a ((q,d),u,v)) :=
  (Line.times (h.cp' hq) u).inter (Line.times (h.cp' hd) v)

theorem Dyad.core_point (hP : P 1 = k) (hq : q ∈ I) (hd : d ∈ I) :
    ‖core P a ((q,d),u,v)‖ ≤ ‖P (detect a ((q,d),u,v))‖ + k/Q^2 * (q.gcd d:ℝ) := by
  let F := detect a ((q,d),u,v)
  have h₁ := h.pos hq
  have h₂ := h.pos hd
  have : NeZero (q*d) := ⟨by positivity⟩
  have he : ‖centre P (q*d) F‖ ≤ ‖P F‖ + k / (q.lcm d:ℝ) := by
    by_cases hh : ∀ i, F i = 0
    · rw [show F = 0 from funext hh,map_zero,map_zero,norm_zero]
      positivity
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    have hl : q.lcm d ∣ q*d := Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
    rw [show F = rawTest (q.lcm d) i from h.detect_line hq hd i hi,centre_raw hl,hP]
    exact (norm_sub_le ..).trans_eq (by rw [norm_div,Complex.norm_natCast,Complex.norm_natCast])
  refine he.trans (add_le_add le_rfl ?_)
  have hp := h.qp
  have hl := Nat.lcm_pos h₁ h₂
  have hg : (q.gcd d:ℝ)*(q.lcm d:ℝ) = (q:ℝ)*d := by exact_mod_cast Nat.gcd_mul_lcm q d
  have hh : Q^2 ≤ (q:ℝ)*d := by rw [sq];gcongr <;> first | exact (h.ql hq).le | exact (h.ql hd).le
  rw [← mul_div_right_comm,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,hg]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem Dyad.total_gcd : ∑ z ∈ I ×ˢ I, (Nat.gcd z.1 z.2:ℝ) ≤ 4*Z*Q^2 := by
  have hp := h.qp
  have hz := h.zp
  rw [sum_product]
  refine (sum_le_sum (g:=fun _ => Z*(2*Q)) fun _ hq =>
    (box_gcd hp.le (h.pos hq) h.sub).trans
      (mul_le_mul_of_nonneg_right (h.tq _ hq) (by positivity))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.card (by positivity)).trans_eq (by ring)

theorem Dyad.core_pair (hE : E.Nonempty) (ht : OnBlocks a N Z E b₀ k)
    (hu : u ∈ box N) (hv : v ∈ box N) :
    ∑ z ∈ I ×ˢ I, ‖core (blocks E b₀ k) a (z,u,v)‖ ≤ 5*k*Z^2 := by
  have hp := h.qp
  refine (sum_le_sum (fun z hz => h.core_point (u:=u) (v:=v) (blocks_mass hE b₀ k)
    (mem_product.mp hz).1 (mem_product.mp hz).2)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  refine (add_le_add (h.detect_blocks hE ht hu hv)
    (mul_le_mul_of_nonneg_left h.total_gcd (by positivity))).trans ?_
  have hz := pow_le_pow_right₀ h.one (show 1 ≤ 2 by decide)
  rw [pow_one] at hz
  field_simp
  nlinarith

end
end
end Collisions.Marked

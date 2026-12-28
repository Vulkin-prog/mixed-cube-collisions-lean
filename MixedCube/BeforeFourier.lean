module

public import MixedCube.SquaredForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The finite dispersion reduction before Fourier inversion -/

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
open Progressions (Thin large_squares)
open Progressions (pair pair_apply common)
variable {Λ : ℕ → ℂ}

theorem guard_sum (hz : 1 ≤ Z) (hw : 0 < W) (hm : 0 ≤ M) (hk : (k:ℝ) ≤ 3*M)
    (hq : Z^4*W^2*Q ≤ M) (he : A ≤ M*N^2/W) :
    A + Z^2*(60*k*Z^3*N^2/W) + Z^2*(48*Z^4*W*Q*N^2) + Z^2*(k*(36 * Z^7 * N^2 / W))
      ≤ 400*Z^9*M*N^2/W := by
  have hp := zero_lt_one.trans_le hz
  have h₁ := mul_le_mul_of_nonneg_right
    (one_le_pow₀ hz (n:=9)) (show 0 ≤ M*N^2/W by positivity)
  have hh (j : ℕ) (hj : j ≤ 9) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz hj)
    (show 0 ≤ M*N^2/W by positivity)
  have hh' (j : ℕ) := mul_le_mul_of_nonneg_right hk (show 0 ≤ Z^j*N^2/W by positivity)
  have hc : Z^2*(48*Z^4*W*Q*N^2) ≤ 48*Z^2*M*N^2/W := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg N)]
  simp only [div_eq_mul_inv] at *
  linarith only [he,h₁,hh 5 (by decide),hh 2 (by decide),hh' 5,hh' 9,hc,
    show 0 ≤ Z^9*M*N^2*W⁻¹ by positivity]

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.initial (hm : 0 ≤ M) (hf : Point M Z F) (hg : Point N Z G)
    (hE : E.Nonempty) (ht : OnBlocks a N Z E b₀ k) (hp : ∀ i ∈ E, Plateau M (b₀ i) k)
    (hk : (k:ℝ) ≤ 3*M) (hq : Z^4*W ≤ Q) (hQ : Z^4*W^2*Q ≤ M)
    (hφ : ∀ Λ : ℕ → ℂ, (∀ q, ‖Λ q‖ ≤ 1) →
      ‖focused (blocks E b₀ k) a I N W (stripe Λ G)‖ ≤ M*N^2/W) :
    total (pair M N F G) a W I ^ 2 ≤ 800*Z^11*(M*N)^2/W := by
  obtain ⟨Λ,hΛ,he⟩ := linearise M N F G a W I
  rw [he]
  refine (first_square hm hf _).trans ((mul_le_mul_of_nonneg_left (average_plateau hE hp _)
    (by positivity)).trans ?_)
  rw [h.form_test]
  have hc := h.compare hE ht (fun _ => stripe_bound (I:=I) hΛ hg) (sq_nonneg Z) hq
  have h₁ := hc.trans (guard_sum h.one h.wp hm hk hQ (hφ Λ hΛ))
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring)

end
end
end Collisions.Marked

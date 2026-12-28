module

public import MixedCube.ConductorCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The saving from high conductors at every sufficiently small modulus scale -/

namespace Collisions.Progressions
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

open FreeNumerator.Conduct (twistI chare chare_nn in_window window one_dyad)
open FreeNumerator (cover cover_mem cover_pos)

structure Room (K W D M N : ℝ) : Prop where
  pos : 0 < K
  low : K ≤ W
  left : K^2 ≤ M
  right : K^2 ≤ N
  volume : (K*D)^2 ≤ M*N

theorem Room.product (h : Room K W D M N) (hr : R ∈ cover W D) :
    (M/R+R)*(N/R+R) ≤ 9 * (M*N) / K^2 := by
  have hp := h.pos
  have hm := (sq_nonneg K).trans h.left
  have hn := (sq_nonneg K).trans h.right
  have hR := cover_pos hr
  obtain ⟨hl,hu⟩ := (mem_filter.mp hr).2
  have hl' : K^2 ≤ 4*R^2 := by nlinarith [h.low]
  have hr' : R^2*K^2 ≤ M*N := by
    rw [← mul_pow,mul_comm R]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hu.le hp.le) 2).trans h.volume
  rw [show (M/R+R)*(N/R+R) = M*N/R^2 + M + N + R^2 by field_simp;ring,
    le_div_iff₀ (by positivity),add_mul,add_mul,add_mul,div_mul_eq_mul_div]
  have he : M*N*K^2/R^2 ≤ 4*(M*N) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hl' (mul_nonneg hm hn)]
  nlinarith only [he,hr',mul_le_mul_of_nonneg_left h.left hn,
    mul_le_mul_of_nonneg_left h.right hm,mul_nonneg hm hn]

theorem charge_dyad (hx : Logs X Z) (hq : 0 < Q) (hu : Q ≤ X)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (h : Room K W D M N) (hr : R ∈ cover W D) (ha : 0 ≤ A)
    (hF : l2 (box M) F ^ 2 ≤ M*A) (hG : l2 (box N) G ^ 2 ≤ N*A) :
    ∑ q ∈ box Q, charge (pair M N F G) (box R) q ≤ 3*Z^6*A*M*N / K := by
  have hz := hx.pos
  have hp := h.pos
  have ht := cover_pos hr
  refine le_of_sq_le_sq ((charge_square hx hq hu ..).trans ?_) (by positivity)
  have he := mul_le_mul (one_length hx hq.le hu hm ht hF)
    (one_length hx hq.le hu hn ht hG) (sum_nonneg fun _ _ => chare_nn ..)
      (by positivity)
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  calc
    _ = (Z^6*A)^2*M*N*((M/R+R)*(N/R+R)) := by field_simp
    _ ≤ (Z^6*A)^2*M*N*(9*(M*N)/K^2) := mul_le_mul_of_nonneg_left (h.product hr) (by positivity)
    _ = _ := by field_simp;ring

theorem sieve (hx : Logs X Z) (hq : 0 < Q) (hu : Q ≤ X)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (h : Room K W D M N) (hd : 1 ≤ D) (hdx : D ≤ 2*X)
    (ha : 0 ≤ A) (hF : l2 (box M) F ^ 2 ≤ M*A) (hG : l2 (box N) G ^ 2 ≤ N*A) :
    ∑ q ∈ box Q, charge (pair M N F G) (window W D) q ≤ 3*Z^7*A*M*N / K := by
  have hz := hx.pos
  have hp := h.pos
  refine (sum_le_sum (fun q _ => cover_charge _ _ _ q)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun _ hr => charge_dyad hx hq hu hm hn h hr ha hF hG)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hx.cover_size W hd hdx) (by positivity)).trans_eq (by ring)

end
end
end Collisions.Progressions

module

public import MixedCube.Dyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Pairs of moduli with a large common divisor -/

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

abbrev Matrix := ℕ → ℕ → ℝ

def paired (I : Finset ℕ) (N W : ℝ) (f g : Matrix) :=
  ∑ q ∈ I, ∑ u ∈ box N, ∑ d ∈ big W q I, ∑ v ∈ box N, f u q * g v d

variable {f₀ g₀ h₀ : Matrix}

theorem paired_flip (I : Finset ℕ) (N W : ℝ) (f g : Matrix) :
    paired I N W f g = paired I N W g f := by
  have he (f g : Matrix) : paired I N W f g =
      ∑ q ∈ I, ∑ d ∈ I, if W < (q.gcd d:ℝ) then
        (∑ u ∈ box N, f u q)*(∑ v ∈ box N, g v d) else 0 := by
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    unfold big
    rw [← sum_filter]
    simp only [sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he,he,sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun q _ => by rw [Nat.gcd_comm,mul_comm]

theorem paired_add (I : Finset ℕ) (N W : ℝ) (f g h : Matrix) :
    paired I N W f (g+h) = paired I N W f g + paired I N W f h := by
  simp only [paired,Pi.add_apply,mul_add,sum_add_distrib]

theorem paired_bound (hf : ∀ i j, 0 ≤ f₀ i j) (ha : ∑ q ∈ I, ∑ u ∈ box N, f₀ u q ≤ A)
    (hb : 0 ≤ B)
    (hg : ∀ q ∈ I, ∀ u ∈ box N, f₀ u q ≠ 0 →
      ∑ d ∈ big W q I, ∑ v ∈ box N, g₀ v d ≤ B) :
    paired I N W f₀ g₀ ≤ A * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
  simp only [paired,← mul_sum,sum_mul]
  refine sum_le_sum fun q hq => sum_le_sum fun u hu => ?_
  by_cases h : f₀ u q = 0
  · rw [h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hg q hq u hu h) (hf ..)

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.large_sum (hm : At a m N Z) :
    paired I N W (ind a m + proj a W m) (ind a m + proj a W m) ≤
      36 * Z^7 * N^2 / W := by
  have hn := h.np
  have hw := h.wp
  have hz := h.zp
  have hi := h.hit_all hm
  have hp := h.low_all m
  have hii : paired I N W (ind a m) (ind a m) ≤ (2*Z*N) * (2*Z^2*N/W) :=
    paired_bound (fun _ _ => ind_nonneg) hi (by positivity) fun _ hq _ _ => h.hit_big hm hq
  have hip : paired I N W (ind a m) (proj a W m) ≤ (2*Z*N) * (4*Z^4*N/W) :=
    paired_bound (fun _ _ => ind_nonneg) hi (by positivity) fun _ hq _ _ _ => h.low_big hq m
  have hpp : paired I N W (proj a W m) (proj a W m) ≤ (4*Z^3*N) * (4*Z^4*N/W) :=
    paired_bound (fun _ _ => proj_nonneg) hp (by positivity) fun _ hq _ _ _ => h.low_big hq m
  rw [paired_add,paired_flip,paired_add,paired_flip _ _ _ (_+_),paired_add,
    paired_flip _ _ _ (proj a W m) (ind a m)]
  refine (add_le_add (add_le_add hii hip) (add_le_add hip hpp)).trans ?_
  have h₁ := pow_le_pow_right₀ h.one (show 0 ≤ 4 by decide)
  have h₂ := pow_le_pow_right₀ h.one (show 2 ≤ 4 by decide)
  field_simp
  nlinarith only [h₁,h₂]

end
end
end Collisions.Marked

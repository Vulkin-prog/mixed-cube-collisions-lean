module

public import MixedCube.SingleLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Cost of the short kernel against sums on single progressions -/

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
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n h g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}

def pull (P : Test) (u : ℕ) : Test where
  toFun F := P (fun m => F (u*m))
  map_add' F G := map_add P (fun m => F (u*m)) (fun m => G (u*m))
  map_smul' z F := map_smul P z (fun m => F (u*m))

def shift (u : ℕ) (F : ℕ → ℂ) := fun m => F (u*m)

theorem pull_apply (F : ℕ → ℂ) : pull P u F = P (shift u F) := rfl

variable [NeZero q]

theorem low_real (hc : c.Coprime q) (W : ℝ) (n : ℕ) :
    conj (low W q c n) = low W q c n := by
  have he (d : ℕ) : conj (cut q d c n) = cut q d c n := by
    unfold cut rawTest
    split_ifs <;> simp
  simp only [low_eq hc,map_mul,map_inv₀,map_sum,map_natCast,Bilinear.mu,map_intCast,he]

theorem delta_real (hc : c.Coprime q) (W : ℝ) (n : ℕ) :
    conj (chiDelta W q c n) = chiDelta W q c n := by
  have h := low_real hc W n
  unfold low at h
  rw [map_sub,(Line.raw q c).real] at h
  exact sub_right_inj.mp h

def Budget (q : ℕ) (P : Test) (B : ℝ) :=
  ∀ d, d ∣ q → ∀ F, Line d F → ‖P F‖ ≤ B

theorem Budget.low (ht : Budget q P B) (hc : c.Coprime q) (hw : 0 ≤ W) (u : ℕ) :
    ‖P (shift u (Marked.low W q c))‖ ≤ tau q^4 * W * B / q := by
  have hB := (norm_nonneg _).trans (ht q (dvd_refl q) _ (Line.raw q c))
  have hz : 0 < tau q := zero_lt_one.trans_le (tau_one _)
  rw [show tau q^4 * W * B = tau q^3 * (W * (tau q * B)) by ring, ← pull_apply]
  refine low_test hc (by positivity) ?_
  intro d hd hw'
  have hd' := Nat.dvd_of_mem_divisors hd
  refine mul_le_mul hw' ?_ (norm_nonneg _) hw
  change ‖P (fun m => cut q d c (u*m))‖ ≤ _
  rw [cut_expansion hd]
  split
  · rw [map_sum]
    refine le_trans (norm_sum_le ..) ((sum_le_sum (g:=fun _ => B) fun e he => ?_).trans_eq ?_)
    · rw [map_smul,smul_eq_mul,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Bilinear.mu_le _)).trans
        (ht _ (Nat.lcm_dvd hd' (Nat.dvd_of_mem_divisors he)) _
          ((Line.times (hc.of_dvd_right hd') u).inter (Line.raw e 0)))
    rw [sum_const,nsmul_eq_mul]
    rfl
  rw [map_zero,norm_zero]
  positivity

omit [NeZero q] in
theorem Budget.weight (ht : Budget (q*d) P B) (hf : Line q F) :
    Budget d (weighted P F) B := by
  intro e he G hg
  exact ht _ (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_trans he (dvd_mul_left _ _))) _ (hf.inter hg)

omit [NeZero q] in
theorem Budget.flip (ht : Budget (q*d) P B) : Budget (d*q) P B :=
  mul_comm q d ▸ ht

theorem Budget.low_weight (ht : Budget (q*d) P B) (hc : c.Coprime q) (hw : 0 ≤ W) (u : ℕ) :
    Budget d (weighted P (shift u (Marked.low W q c))) (tau q^4 * W * B / q) := by
  intro e he G hg
  rw [weighted_apply]
  have hh : Budget (e*q) P B := fun j hj => ht.flip j (dvd_trans hj (Nat.mul_dvd_mul he (dvd_refl q)))
  simpa only [weighted_apply,mul_comm (G _)] using (hh.weight hg).low hc hw u

end
end
end Collisions.Marked

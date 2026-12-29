module

public import MixedCube.TrPrimes
public import PrimeVariance.PrimitivePrefix
public import FreeNumerator.TwistSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Nonprincipal sums at imprimitive levels, with a square root of the conductor -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}
open FreeNumerator (sum_pos_bound sieve_identity mu_bound split_factors sum_upto_mul upto_pos)
open FreeNumerator.Conduct (lift_sum twistI)

theorem character_prefix [NeZero q] (hn : χ ≠ 1) (hy : 0 ≤ y) :
    ‖∑ n ∈ upto y, χ n‖ ≤ tau q*(√(χ.conductor:ℝ)*(1+Real.log χ.conductor)) := by
  let ψ := χ.primitiveCharacter
  have hp := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have : NeZero χ.conductor := ⟨hp.ne'⟩
  have he : ∑ n ∈ upto y, χ n = ∑ n ∈ upto y with n.Coprime q, ψ n := by
    have hh := lift_sum χ.conductor_dvd_level χ.primitiveCharacter (fun _ => 1) (upto y)
    rw [χ.changeLevel_primitiveCharacter,twistI] at hh
    simpa only [one_mul] using hh
  rw [he,sieve_identity (NeZero.pos q)]
  refine (norm_sum_le ..).trans (sum_pos_bound ?_)
  intro d hd
  rw [sum_upto_mul hy (Nat.pos_of_mem_divisors hd),norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mu_bound _)).trans ?_
  simp only [Nat.cast_mul,map_mul,← mul_sum,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans
    (PrimeVariance.Vaughan.norm_sum_le_of_isPrimitive χ.primitiveCharacter_isPrimitive
      (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hn) _)

theorem low_prefix (hx : Ambient X ε) (hq : 0 < q) (hq' : (q:ℝ) ≤ X)
    (hn : χ ≠ 1) (hw : (χ.conductor:ℝ) ≤ W) (hy : 0 ≤ y) :
    ‖∑ n ∈ upto y, χ n‖ ≤ X^ε*(√W*X^ε) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hp := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have h₁ : (χ.conductor:ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hq χ.conductor_dvd_level)).trans hq'
  have ht := hx.tau_bound (hq'.trans (le_self_pow₀ hx.one (by decide)))
  have hh : 1+Real.log χ.conductor ≤ X^ε :=
    (add_le_add le_rfl (Real.log_le_log (by positivity)
      (h₁.trans (show X ≤ 2*X by linarith [hx.xp])))).trans hx.logs.l
  have he : 0 ≤ Real.log χ.conductor := Real.log_nonneg (by exact_mod_cast hp)
  have := hx.xp
  exact (character_prefix hn hy).trans
    (mul_le_mul ht (mul_le_mul (Real.sqrt_le_sqrt hw) hh (by positivity) (by positivity))
      (by positivity) (by positivity))

end
end
end Collisions.Transfer

module

public import MixedCube.TrAbel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Identities for the weighted and unweighted prime discrepancies -/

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

def primeCount (I : Finset ℕ) := (I.filter Nat.Prime).card

def piError (y : ℝ) (q c : ℕ) : ℂ :=
  ↑((primeCount (slice (upto y) q c):ℝ) - primeCount (upto y)/q.totient)

def bias (q c n : ℕ) : ℂ :=
  (if n ≡ c [MOD q] then 1 else 0) - (q.totient:ℂ)⁻¹

def single (q c n : ℕ) : ℂ := if n.Prime then bias q c n else 0

def logSingle (q c n : ℕ) : ℂ := ↑(Real.log n)*single q c n

theorem weighted_bias (I : Finset ℕ) (u : ℕ → ℂ) (q c : ℕ) :
    ∑ n ∈ I, u n*single q c n =
      (∑ n ∈ slice I q c with n.Prime, u n) - (∑ n ∈ I with n.Prime, u n) / q.totient := by
  simp only [single,bias,slice,mul_ite_zero,mul_sub,mul_one,sum_filter,div_eq_mul_inv,
    sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

theorem sum_logSingle (y : ℝ) (q c : ℕ) :
    ∑ n ∈ upto y, logSingle q c n = thetaError y q c := by
  rw [thetaError,theta,theta,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_sum,Complex.ofReal_sum]
  exact weighted_bias _ (fun n => (Real.log n:ℂ)) q c

theorem sum_single (y : ℝ) (q c : ℕ) :
    ∑ n ∈ upto y, single q c n = piError y q c := by
  simpa only [piError,primeCount,one_mul,sum_const,nsmul_eq_mul,mul_one,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_natCast] using weighted_bias (upto y) (fun _ => 1) q c

theorem remove_log (n q c : ℕ) : logSingle q c n * (invLog n:ℂ) = single q c n := by
  by_cases hn : n.Prime
  · rw [logSingle,mul_right_comm,← Complex.ofReal_mul,invLog_prime hn,Complex.ofReal_one,one_mul]
  simp [logSingle,single,hn]

end
end
end Collisions.Transfer

module

public import MixedCube.TrLocalIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The actual average over residue classes of fixed gcd -/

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
variable {v₃ : ι → ℂ} {b₁ : ι → ℕ} {u₁ : ι → ℕ → ℂ} {ψ₀ : ℕ → ℂ}
open ArithmeticFunction (moebius)
open Terms (Valid)
variable {E₀ : Terms ι} {G : ℕ → Terms ι}

/-- D_q(n;d c) in the paper. -/
def gcdDelta (q d c n : ℕ) : ℝ :=
  (if n ≡ d*c [MOD q] then 1 else 0) -
    (if n.gcd q = d then 1 else 0) / (q/d).totient

theorem gcdDelta_support (hn : ¬d ∣ n) (q c : ℕ) : gcdDelta (d*q) d c n = 0 := by
  have he : ¬n ≡ d*c [MOD d*q] :=
    fun h => hn ((h.dvd_iff (dvd_mul_right ..)).mpr (dvd_mul_right ..))
  have hg : n.gcd (d*q) ≠ d := fun h =>
    hn (by conv_lhs => rw [← h]
           exact Nat.gcd_dvd_left ..)
  simp [gcdDelta,he,hg]

theorem gcdDelta_mul (hd : 0 < d) (q c m : ℕ) :
    (gcdDelta (d*q) d c (d*m):ℂ) = delta q c m := by
  have hm : d*m ≡ d*c [MOD d*q] ↔ m ≡ c [MOD q] :=
    ⟨Nat.ModEq.mul_left_cancel' hd.ne',Nat.ModEq.mul_left' d⟩
  have hg : (d*m).gcd (d*q) = d ↔ m.Coprime q := by
    rw [Nat.gcd_mul_left,Nat.coprime_iff_gcd_eq_one]
    exact ⟨fun h => (Nat.mul_right_inj hd.ne').mp (h.trans (mul_one d).symm),
      fun h => by rw [h,mul_one]⟩
  simp only [gcdDelta,hm,hg,Nat.mul_div_cancel_left _ hd,delta,ZMod.natCast_eq_natCast_iff,
    Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,apply_ite Complex.ofReal,
    Complex.ofReal_zero,Complex.ofReal_one]
  split_ifs <;> simp

def divPrefix (j d : ℕ) (y : ℝ) (q c : ℕ) :=
  ∑ n ∈ upto y, (divisor j n:ℂ) * gcdDelta (d*q) d c n

theorem div_reduce (hd : 0 < d) (hy : 0 ≤ y) (j q c : ℕ) :
    divPrefix j d y q c = ∑ n ∈ upto (y/d), shifted j d n * delta q c n := by
  unfold divPrefix
  rw [← sum_filter_of_ne (p:=fun n => d ∣ n) (by
    intro n _ hn
    by_contra h
    exact hn (by rw [gcdDelta_support h,Complex.ofReal_zero,mul_zero])),
    sum_upto_mul hy hd]
  exact sum_congr rfl fun n _ => by rw [gcdDelta_mul hd];rfl

end
end
end Collisions.Transfer

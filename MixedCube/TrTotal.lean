module

public import MixedCube.TrLargeOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing over all the admissible residues for a specified gcd -/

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
    {q r c d a b i j k l m n p e o : ℕ} {a₁ a₂ : ℤ}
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

def divError (j q d c : ℕ) (s t : ℝ) :=
  |∑ n ∈ cells s t, divisor j n * gcdDelta q d c n|

def gcdTotal (j : ℕ) (X U : ℝ) (q d : ℕ) :=
  ∑ c ∈ Classes (q/d) U, intervalSup X (divError j q d c)

def divisorTotal (j : ℕ) (X η ρ : ℝ) :=
  ∑ q ∈ upto (level X η), ∑ d ∈ q.divisors, gcdTotal j X (X^ρ) q d

theorem divisor_prefix (j q d c : ℕ) (ht : s ≤ t) :
    divError j (d*q) d c s t = ‖divPrefix j d t q c - divPrefix j d s q c‖ := by
  rw [divError,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,cells_diff ht,divPrefix]

theorem gcd_cost (hx : 0 ≤ X) (hu : 1 ≤ U) (hd : 0 < d)
    (ht : ∀ q ∈ upto Y, tau q ≤ W) (hw : 0 ≤ W)
    (h₀ : Control X Y U B (divPrefix j d)) :
    ∑ q ∈ upto Y, gcdTotal j X U (d*q) d ≤ 3*W*U^3*(2*B) := by
  obtain ⟨E,hn,hs,hh⟩ := h₀
  refine le_trans (b:=∑ q ∈ upto Y, 3*W*U^3*(2*E q)) (sum_le_sum ?_) ?_
  · intro q hq
    have hn' := hn q hq
    have he (c : ℕ) (hc : c ∈ Classes q U) :
        intervalSup X (divError j (d*q) d c) ≤ 2*E q := by
      refine intervalSup_le hx ?_
      intro s t h₁ h₂ h₃
      rw [divisor_prefix _ _ _ _ h₂,two_mul]
      exact (norm_sub_le ..).trans (add_le_add (hh q hq c hc t (h₁.trans h₂) h₃)
        (hh q hq c hc s h₁ (h₂.trans h₃)))
    have hu' := zero_le_one.trans hu
    rw [gcdTotal,Nat.mul_div_cancel_left _ hd]
    exact (sum_pos_bound he).trans (mul_le_mul_of_nonneg_right ((classes_card hu).trans
      (by gcongr;exact ht q hq)) (by positivity))
  rw [← mul_sum,← mul_sum]
  have hu' := zero_le_one.trans hu
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem divisor_order (hx : 0 < X) (j : ℕ) (η ρ : ℝ) :
    divisorTotal j X η ρ =
      ∑ d ∈ upto (level X η), ∑ q ∈ upto (level X η/d), gcdTotal j X (X^ρ) (d*q) d :=
  split_factors (by unfold level;positivity) _

end
end
end Collisions.Transfer

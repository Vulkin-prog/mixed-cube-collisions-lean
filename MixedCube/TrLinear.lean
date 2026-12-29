module

public import MixedCube.TrProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Finite weighted combinations of maximal arithmetic estimates -/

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

theorem response_mix (hl : 0 ≤ y) (hy : y ≤ X)
    (he : ∀ n : ℕ, (n:ℝ) ≤ X → f n = ∑ i ∈ S, v₁ i * a₀ i n) (W : ℝ) (q c : ℕ) :
    response f W y q c = ∑ i ∈ S, (v₁ i:ℂ)*response (a₀ i) W y q c := by
  simp only [response_eq,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [he n (((mem_upto hl).mp hn).2.trans hy),Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun i _ => by rw [Complex.ofReal_mul,mul_assoc]

theorem Control.mix (he : ∀ n : ℕ, (n:ℝ) ≤ X → f n = ∑ i ∈ S, v₁ i * a₀ i n)
    (hf : ∀ i ∈ S, Control X Y U B (response (a₀ i) W))
    (hv : (∑ i ∈ S, |v₁ i|)*B ≤ C) :
    Control X Y U C (response f W) := by
  unfold Control at hf
  choose! E hE hs ht using hf
  refine ⟨fun q => ∑ i ∈ S, |v₁ i| * E i q,
    fun q hq => sum_nonneg fun i hi => mul_nonneg (abs_nonneg _) (hE i hi q hq),?_,?_⟩
  · rw [sum_comm]
    refine le_trans ?_ hv
    rw [sum_mul]
    exact sum_le_sum fun i hi => by
      rw [← mul_sum];exact mul_le_mul_of_nonneg_left (hs i hi) (abs_nonneg _)
  intro q hq c hc y hl hy
  rw [response_mix hl hy he]
  refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ht i hi q hq c hc y hl hy) (abs_nonneg _)

theorem mix_conv (he : ∀ n : ℕ, (n:ℝ) ≤ X → f n = ∑ i ∈ S, v₁ i * a₀ i n)
    (g : Fn) (hn : (n:ℝ) ≤ X) :
    (g*f) n = ∑ i ∈ S, v₁ i * (g*a₀ i) n := by
  simp only [ArithmeticFunction.mul_apply,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hl := Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
  rw [he _ ((Nat.cast_le.mpr hl).trans hn),mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end
end Collisions.Transfer

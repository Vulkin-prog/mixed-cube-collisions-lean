module

public import MixedCube.TrLocalCopy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Möbius coefficients for the local expansion, before collecting equal shifts -/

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

structure Terms (ι : Type*) where
  indices : Finset ι
  offset : ι → ℕ
  coeff : ι → ℂ

namespace Terms

variable {E : Terms ι} {G : ℕ → Terms ι}

structure Valid (j d : ℕ) (E : Terms ι) : Prop where
  size : (E.indices.card:ℝ) ≤ tau d ^ (2*(j-1))
  factors : ∀ i ∈ E.indices, E.offset i ∣ d^(j-1)
  weight : ∀ i ∈ E.indices, ‖E.coeff i‖ ≤ 1
  eval : ∀ m : ℕ, 0 < m →
    shifted j d m = ∑ i ∈ E.indices, E.coeff i * copyDiv j (E.offset i) m

def base : Terms Unit := ⟨{()},fun _ => 1,fun _ => 1⟩

theorem first (hd : 0 < d) : Valid 1 d base := by
  refine ⟨by simp [base],fun _ _ => one_dvd _,by simp [base],?_⟩
  intro m hm
  simp [base,shifted,copyDiv,divisor,ones_at hm,ones_at (Nat.mul_pos hd hm)]

abbrev Next (ι : Type*) := Σ _ : ℕ, ℕ × ι

def step (G : ℕ → Terms ι) (d : ℕ) : Terms (Next ι) where
  indices := d.divisors.sigma fun b => b.divisors ×ˢ (G b).indices
  offset := fun z => z.2.1 * (G z.1).offset z.2.2
  coeff := fun z => (moebius z.2.1:ℂ) * (G z.1).coeff z.2.2

theorem step_weight (h : ∀ b : ℕ, 0 < b → Valid j b (G b)) (d : ℕ) :
    ∀ z ∈ (step G d).indices, ‖(step G d).coeff z‖ ≤ 1 := by
  rintro ⟨b,t,i⟩ hz
  obtain ⟨hb,hi⟩ := mem_sigma.mp hz
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (mu_bound t)).trans
    ((h b (Nat.pos_of_mem_divisors hb)).weight i (mem_product.mp hi).2))

theorem step_factors (hj : 0 < j) (h : ∀ b : ℕ, 0 < b → Valid j b (G b)) (d : ℕ) :
    ∀ z ∈ (step G d).indices, (step G d).offset z ∣ d^(j+1-1) := by
  rintro ⟨b,t,i⟩ hz
  obtain ⟨hb,hi⟩ := mem_sigma.mp hz
  obtain ⟨ht,hi'⟩ := mem_product.mp hi
  have hc := (h b (Nat.pos_of_mem_divisors hb)).factors i hi'
  have he := Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors ht) hc
  change t * (G b).offset i ∣ _
  rw [← pow_succ',Nat.sub_add_cancel hj] at he
  exact he.trans (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_divisors hb) j)

end Terms

end
end
end Collisions.Transfer

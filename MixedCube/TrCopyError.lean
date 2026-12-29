module

public import MixedCube.TrGcdClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # From the local identity to a uniform sum of shifted tests -/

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

def scaled (j d b : ℕ) (y : ℝ) (q c : ℕ) :=
  ∑ n ∈ upto (y/d/b), (divisor j n:ℂ)*delta q c (b*n)

theorem copy_error (hy : 0 ≤ y) (hb : 0 < b) (j d q c : ℕ) :
    ∑ n ∈ upto (y/d), copyDiv j b n * delta q c n = scaled j d b y q c := by
  simp only [copyDiv,ite_mul,zero_mul,← sum_filter]
  rw [sum_upto_mul (by positivity) hb]
  exact sum_congr rfl fun n _ => by rw [Nat.mul_div_cancel_left _ hb]

theorem Terms.Valid.pos (h₀ : Valid j d E₀) (hd : 0 < d) {i : ι} (hi : i ∈ E₀.indices) :
    0 < E₀.offset i := Nat.pos_of_dvd_of_pos (h₀.factors i hi) (pow_pos hd _)

theorem Terms.Valid.error (h₀ : Valid j d E₀) (hd : 0 < d) (hy : 0 ≤ y) (q c : ℕ) :
    divPrefix j d y q c = ∑ i ∈ E₀.indices, E₀.coeff i * scaled j d (E₀.offset i) y q c := by
  rw [div_reduce hd hy]
  have hh (n : ℕ) (hn : n ∈ upto (y/d)) := congrArg (· * delta q c n) (h₀.eval n (upto_pos hn))
  rw [sum_congr rfl hh]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by
    rw [← copy_error hy (h₀.pos hd hi),mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc ..

theorem scaled_cost (hd : 0 < d) (h₀ : Valid j d E₀)
    (hh : ∀ b : ℕ, 0 < b → Control X Y U B (scaled j d b))
    (hb : 0 ≤ B) :
    Control X Y U (tau d^(2*(j-1))*B) (divPrefix j d) := by
  unfold Control at hh
  choose! A hn hs he using hh
  refine ⟨fun q => ∑ i ∈ E₀.indices, A (E₀.offset i) q,
    fun q hq => sum_nonneg fun i hi => hn _ (h₀.pos hd hi) _ hq,?_,?_⟩
  · rw [sum_comm]
    exact (sum_pos_bound fun i hi => hs _ (h₀.pos hd hi)).trans
      (mul_le_mul_of_nonneg_right h₀.size hb)
  intro q hq c hc y hl hu
  rw [h₀.error hd hl]
  refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h₀.weight _ hi)).trans
    (he _ (h₀.pos hd hi) q hq c hc y hl hu)

end
end
end Collisions.Transfer

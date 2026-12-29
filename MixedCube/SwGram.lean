module

public import MixedCube.SwScreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # An exact expansion of the nonnegative majorant -/

namespace Collisions.Switch
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g h e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
variable {A₀ : ℕ × ℕ → ℂ} {χ₀ : ℕ → ℕ → ℂ}

def row (I : Finset ℕ) (b w r c k : ℕ) (o a t : ℤ) (p : ℕ × ℕ) :=
  ∑ i ∈ I, rational t w i * gateTone b w r p.1 p.2 c k o a i

def piece (I : Finset ℕ) (S : Finset (ℕ × ℕ)) (A : ℕ × ℕ → ℂ) (b w r : ℕ)
    (o a t : ℤ) (c k : ℕ) :=
  ∑ p ∈ S, A p * row I b w r c k o a t p

def gram (C : ℝ) (I : Finset ℕ) (b w r B n : ℕ) (o a t : ℤ) (p q : ℕ × ℕ) :=
  screen C w r B n (fun c k => row I b w r c k o a t p *
    conj (row I b w r c k o a t q))

def square (C : ℝ) (w r B n : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ c ∈ arena C w r, weight (c/C) * ∑ k ∈ range (c*B), lamp (c*B) (n*B) k * ‖f c k‖^2

theorem square_nonneg (C : ℝ) (w r B n : ℕ) (f : ℕ → ℕ → ℂ) : 0 ≤ square C w r B n f :=
  sum_nonneg fun _ _ => mul_nonneg (weight_nn _) (sum_nonneg fun _ _ =>
    mul_nonneg (lamp_nn ..) (sq_nonneg _))

theorem square_eq (C : ℝ) (w r B n : ℕ) (f : ℕ → ℕ → ℂ) :
    (square C w r B n f:ℂ) = screen C w r B n (fun c k => f c k*conj (f c k)) := by
  simp only [square,screen,light,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.mul_conj']

theorem gram_expansion (C : ℝ) (I : Finset ℕ) (S : Finset (ℕ × ℕ)) (A : ℕ × ℕ → ℂ)
    (b w r B n : ℕ) (o a t : ℤ) :
    (square C w r B n (piece I S A b w r o a t):ℂ) =
    ∑ p ∈ S, ∑ q ∈ S, A p * conj (A q) * gram C I b w r B n o a t p q := by
  rw [square_eq]
  have he (c k : ℕ) :
      piece I S A b w r o a t c k * conj (piece I S A b w r o a t c k) =
        ∑ p ∈ S, ∑ q ∈ S, A p * conj (A q) *
          (row I b w r c k o a t p * conj (row I b w r c k o a t q)) := by
    simp only [piece,map_sum,map_mul,sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  simp_rw [he]
  simp only [screen_sum,screen_mul,gram]

namespace Joint
variable (j₁ : Joint e₁ e₂ l₁ l₂)

def pairBill (C : ℝ) (w r B n : ℕ) (a t : ℤ) (μ : ℕ) (z : ℕ × ℕ) :=
  duet w t (-t) z * sweep C (j₁.level w) (r*j₁.z) B n (j₁.width r w) μ (j₁.gap a z)

theorem gram_eq (hp : 0 < C) (hw : 0 < w) (hr : 0 < r)
    (I : Finset ℕ) (b B n : ℕ) (o a t : ℤ) :
    gram C I b w r B n o a t (e₁,l₁) (e₂,l₂) =
      ∑ μ ∈ j₁.classes b w r o, ∑ z ∈ I ×ˢ I, j₁.pairBill C w r B n a t μ z := by
  have he (c k : ℕ) :
      row I b w r c k o a t (e₁,l₁) * conj (row I b w r c k o a t (e₂,l₂)) =
      ∑ z ∈ I ×ˢ I, duet w t (-t) z * (gateTone b w r e₁ l₁ c k o a z.1 *
        conj (gateTone b w r e₂ l₂ c k o a z.2)) := by
    simp only [row,map_sum,map_mul,sum_mul_sum,sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hh := congrFun (Levels.rational_conj t w) j
    simp only [duet,hh]
    ring
  rw [gram]
  simp_rw [he]
  simp only [screen_sum,screen_mul,j₁.screen_eq hp hw hr,pairBill,mul_sum]
  exact sum_comm

end Joint

end
end
end Collisions.Switch

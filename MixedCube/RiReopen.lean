module

public import MixedCube.RiBatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Opening the convolution in the second product only -/

namespace Collisions.Rise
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
    {q r c d v u w p i j k l m n b g e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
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
variable {E₀ L₁ : Finset ℕ}
variable {S₄ : ℕ → Finset (ℕ × ℕ)} {A₄ : ℕ → ℕ × ℕ → ℂ}
variable {J₄ : ℕ → ℕ → ℕ → Finset ℕ}
open Marked (invN invN_mul invN_coe spin spin_norm spin_crt spin_replace phase_motion)
open Progressions (Thin)
variable {σ₀ τ₀ a₀' η₀ : ℤ} {b₀' y₁ y₂ y₃ c₂ c₃ t₄ e₃ q₀ q₁ q₂ : ℕ}
variable {F₀ G₀ U₀ V₀ : ℕ → ℂ} {K₀ L₂ R₁ Y₁ N₂ : ℝ}
open Levels (ppm ppm_pos pulse Regime)
open Progressions (Near)
open Switch (Badge lanes mem_lanes lane_pos spin_ch)
variable {n₀' q₃ : ℕ} {u₄ : ℕ → ℂ}
variable {p₃ : Badge}
open Progressions (mult joined fibers fibers_card joined_le)
open Switch (partOf extracted_le retained)
variable {P₁ P₂ : ℕ → ℕ → Finset ℕ} {u₅ v₅ : ℕ → ℕ → ℂ}

def join (K L : ℝ) (G V : ℕ → ℂ) := joined (box K) (box L) G V

theorem product_mem (hk : 0 ≤ K) (hl : 0 ≤ L) (hi : k ∈ box K) (hj : l ∈ box L) :
    k*l ∈ upto (4*(K*L)) := by
  obtain ⟨hp,hu⟩ := Switch.boxed hk hi
  obtain ⟨hv,hw⟩ := Switch.boxed hl hj
  refine (FreeNumerator.mem_upto (by positivity)).mpr ⟨Nat.mul_pos hp hv,?_⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul hu hw (by positivity) (by positivity)).trans_eq (by ring)

theorem open_join (hk : 0 ≤ K) (hl : 0 ≤ L) (G V f : ℕ → ℂ) :
    ∑ m ∈ upto (4*(K*L)), join K L G V m * f m =
      ∑ k ∈ box K, ∑ l ∈ box L, G k * V l * f (k*l) := by
  rw [← sum_product']
  have hs (z : ℕ × ℕ) (hz : z ∈ box K ×ˢ box L) : mult z ∈ upto (4*(K*L)) :=
    product_mem hk hl (mem_product.mp hz).1 (mem_product.mp hz).2
  rw [← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun m _ => ?_
  rw [join,joined,sum_mul]
  exact sum_congr rfl fun z hz => by rw [show z.1*z.2 = m from (mem_filter.mp hz).2]

theorem kept_sum (hk : 0 ≤ K) (hl : 0 ≤ L) (G V : ℕ → ℂ) (U : ℝ) (n d : ℕ) :
    ∑ m ∈ kept (K*L) U n d, join K L G V m =
      ∑ k ∈ box K, ∑ l ∈ box L,
        if n ≡ k*l [MOD d] ∧ retained U n k l then G k * V l else 0 := by
  unfold kept
  rw [sum_filter]
  simpa only [mul_ite_zero,mul_one] using!
    open_join hk hl G V (fun m => if n ≡ m [MOD d] ∧ survives U n m then 1 else 0)

theorem batch_kept (hk : 0 ≤ K) (hl : 0 ≤ L) (N D U : ℝ) (E₀ I : Finset ℕ) (a : ℤ)
    (F G V : ℕ → ℂ) :
    batch N D E₀ F (join K L G V) (kept (K*L) U) (Switch.turn I a) =
      ∑ x ∈ Switch.sources N K L D U E₀, Switch.input I a F G V x := by
  simp only [batch,kept_sum hk hl,Switch.sources,sum_filter,sum_product,Switch.input]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  unfold lanes
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => sum_congr rfl fun n _ => ?_
  simp only [mem_filter]
  simp only [hq,true_and,ite_and]
  split_ifs with hh hc <;> simp only [mul_sum,sum_mul,sum_const_zero]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

end
end
end Collisions.Rise

module

public import MixedCube.RiEvaluation
public import MixedCube.RiMainSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Support of the product sequence in two adjacent dyadic intervals -/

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
open FreeNumerator (recPhase recPhase_std ng AP)
open FreeNumerator.Kl (coeff coeff_nonneg)
open Progressions (rawTest)
open FreeNumerator.Conduct (chiDelta)
variable {v₁ v₂ v₃ : ℕ × ℕ}
variable {A₅ B₅ C₅ : ℕ → ℕ → ℂ} {π₁ π₂ : ℕ → ℕ → ℕ → ℂ}

def wide (P : ℝ) := box P ∪ box (2*P)

theorem wide_sum (P : ℝ) {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ n ∈ wide P, f n = (∑ n ∈ box P, f n) + ∑ n ∈ box (2*P), f n := by
  apply sum_union
  exact disjoint_left.mpr fun _ h h' => (mem_Ioc.mp h').1.not_ge (mem_Ioc.mp h).2

theorem mem_wide (hp : 0 ≤ P) : n ∈ wide P ↔ P < n ∧ (n:ℝ) ≤ 4*P := by
  simp only [wide,mem_union,mem_box hp,mem_box (show 0 ≤ 2*P by positivity)]
  constructor
  · rintro (h|h) <;> constructor <;> linarith
  intro h
  rcases le_or_gt (n:ℝ) (2*P) with hl | hl
  · exact Or.inl ⟨h.1,hl⟩
  exact Or.inr ⟨hl,by linarith⟩

theorem wide_sub (hp : 0 ≤ P) : wide P ⊆ upto (4*P) := by
  intro n hn
  obtain ⟨hl,hu⟩ := (mem_wide hp).mp hn
  exact (FreeNumerator.mem_upto (by positivity)).mpr ⟨by exact_mod_cast hp.trans_lt hl,hu⟩

theorem wide_card (hp : 0 ≤ P) : ((wide P).card:ℝ) ≤ 4*P :=
  (Nat.cast_le.mpr <| card_le_card <| wide_sub hp).trans (Progressions.upto_card (by positivity))

theorem join_support (hk : 0 ≤ K) (hl : 0 ≤ L) (hn : join K L G₀ V₀ n ≠ 0) : n ∈ wide (K*L) := by
  obtain ⟨z,hz,-⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  have hh : z.1*z.2 = n := he
  rw [← hh,mem_wide (mul_nonneg hk hl)]
  refine ⟨?_,((FreeNumerator.mem_upto (by positivity)).mp (product_mem hk hl hi hj)).2⟩
  have ha := ((mem_box hk).mp hi).1
  have hb := ((mem_box hl).mp hj).1
  rw [Nat.cast_mul]
  exact mul_lt_mul' ha.le hb hl (hk.trans_lt ha)

theorem join_conj (K L : ℝ) (G V : ℕ → ℂ) (n : ℕ) :
    conj (join K L G V n) = join K L (fun k => conj (G k)) (fun l => conj (V l)) n := by
  simp only [join,joined,map_sum,map_mul]

end
end
end Collisions.Rise

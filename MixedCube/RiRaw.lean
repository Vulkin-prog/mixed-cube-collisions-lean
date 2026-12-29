module

public import MixedCube.RiQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Collapse of the unrestricted progression test inside the quadratic form -/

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

theorem lane_up (hd : 0 ≤ D) (hq : q ∈ lanes D e) : 0 < q*e := by
  have ht := hd.trans_lt ((mem_lanes hd).mp hq).1
  rw [← Nat.cast_mul] at ht
  exact_mod_cast ht

theorem inner_raw (hd : 0 ≤ D) (P : ℝ) (α : ℕ → ℂ) (E₀ I : Finset ℕ) (a : ℤ)
    (hB : Depends B₅) :
    inner D E₀ I a (column P α rawTest) B₅ =
      ∑ n ∈ wide P, ∑ e ∈ E₀, ∑ q ∈ lanes D e with n.Coprime (q*e),
        α n * conj (B₅ (q*e) n) * oscillation I a n q := by
  unfold inner column
  simp only [sum_mul]
  rw [shift_lane]
  refine sum_congr rfl fun n _ => sum_congr rfl fun e _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun q hq => ?_
  let g (b : ℕ) := α n * conj (B₅ (q*e) b) * oscillation I a b q
  have hh (b : ℕ) (hb : (n:ZMod (q*e)) = b) : g b = g n := by
    unfold g
    rw [osc_dep (lane_pos hd hq) e hb,hB hb]
  refine Eq.trans ?_ (raw_sum (lane_up hd hq) n g hh)
  exact sum_congr rfl fun b _ => by unfold g;ring

theorem raw_progression (hk : 0 ≤ K) (hl : 0 ≤ L) (n d : ℕ) (G V : ℕ → ℂ) :
    conj (column (K*L) (join K L G V) rawTest d n) =
      ∑ m ∈ progression (K*L) n d, join K L (fun k => conj (G k)) (fun l => conj (V l)) m := by
  have hh : column (K*L) (join K L G V) rawTest d n =
      ∑ m ∈ upto (4*(K*L)), join K L G V m * rawTest d n m := by
    refine sum_subset (wide_sub (mul_nonneg hk hl)) fun m _ hm => ?_
    rw [not_not.mp (mt (join_support (G₀:=G) (V₀:=V) hk hl) hm),zero_mul]
  rw [hh,progression,sum_filter,map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [raw_symmetric,rawTest]
  simp only [ZMod.natCast_eq_natCast_iff,mul_ite_zero,mul_one]
  split <;> first | exact join_conj .. | exact map_zero _

end
end
end Collisions.Rise

module

public import MixedCube.SwGoIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A common sharp interval for every auxiliary lift -/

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

def lanes (D : ℝ) (e : ℕ) :=
  (upto (4*D)).filter fun (q:ℕ) => D < (q:ℝ)*e ∧ (q:ℝ)*e ≤ 4*D

theorem mem_lanes (hd : 0 ≤ D) :
    q ∈ lanes D e ↔ D < (q:ℝ)*e ∧ (q:ℝ)*e ≤ 4*D := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have hh : 0 < q*e := by exact_mod_cast hd.trans_lt h.1
  exact (FreeNumerator.mem_upto (by positivity)).mpr ⟨Nat.pos_of_mul_pos_right hh,
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hh))).trans
      (by simpa using h.2 : ((q*e:ℕ):ℝ) ≤ 4*D)⟩

theorem lane_pos (hd : 0 ≤ D) (hq : q ∈ lanes D e) : 0 < q :=
  ((FreeNumerator.mem_upto (by positivity : 0 ≤ 4*D)).mp (mem_filter.mp hq).1).1

def openingL (L D : ℝ) (b : ℕ) (σ : ℤ) (r c k : ℕ) :=
  (box L).filter fun l => D*r < (jump b c k l σ:ℝ) ∧ (jump b c k l σ:ℝ) ≤ 4*D*r

theorem Differs.openingL (h : Differs b c k l q r e σ₀)
    (hs : σ₀ ∈ polarity) (hr : 0 < r) (hd : 0 ≤ D) (hl : l ∈ box L) :
    l ∈ Switch.openingL L D b σ₀ r c k ↔ q ∈ lanes D e := by
  rw [Switch.openingL,mem_filter,and_iff_right hl,(jump_iff hs).mp h,mem_lanes hd]
  push_cast
  rw [show (r:ℝ)*e*q = (q:ℝ)*e*r by ring,mul_lt_mul_iff_left₀ (by positivity : 0 < (r:ℝ)),
    mul_le_mul_iff_left₀ (by positivity : 0 < (r:ℝ))]

theorem openingL_row (hl : 0 ≤ L) (hu : 2*L ≤ X) (D : ℝ) (b : ℕ) (σ : ℤ) (r c k : ℕ) :
    Row X (openingL L D b σ r c k) := by
  refine ⟨fun i hi => (boxed hl (mem_filter.mp hi).1).1,
    fun i hi => (boxed hl (mem_filter.mp hi).1).2.trans hu,?_⟩
  intro i hi j hj m hm hn
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hi
  obtain ⟨h₄,h₅,h₆⟩ := mem_filter.mp hj
  have h₇ := Nat.cast_le (α:=ℝ) |>.mpr hm
  have h₈ := Nat.cast_le (α:=ℝ) |>.mpr hn
  refine mem_filter.mpr ⟨(mem_box hl).mpr ⟨((mem_box hl).mp h₁).1.trans_le h₇,
    h₈.trans ((mem_box hl).mp h₄).2⟩,?_⟩
  unfold jump at *
  push_cast at *
  rcases le_total 0 ((σ:ℝ)*k) with hs|hs
  · have := mul_le_mul_of_nonneg_left h₇ hs
    have := mul_le_mul_of_nonneg_left h₈ hs
    constructor <;> linarith
  have := mul_le_mul_of_nonpos_left h₇ hs
  have := mul_le_mul_of_nonpos_left h₈ hs
  constructor <;> linarith

end
end
end Collisions.Switch

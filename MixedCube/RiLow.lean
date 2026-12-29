module

public import MixedCube.RiProjected
public import MixedCube.TestLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A fixed finite list of low-conductor progression tests -/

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

def tests (W : ℝ) := ((upto W) ×ˢ (upto W)).filter fun z => z.2 ∣ z.1

def level (v : ℕ × ℕ) := v.1/v.2

def coefficient (v : ℕ × ℕ) := Bilinear.mu v.2 * ((level v).totient:ℂ)

def kernel (d n m : ℕ) (v : ℕ × ℕ) :=
  if n.Coprime d ∧ m.Coprime d ∧ v.1 ∣ d then
    (d.totient:ℂ)⁻¹ * rawTest (level v) n m else 0

def low (W : ℝ) (d n m : ℕ) := if n.Coprime d then Marked.low W d n m else 0

theorem test_mem (hw : 0 ≤ W) : v₁ ∈ tests W ↔ v₁.1 ∈ upto W ∧ v₁.2 ∈ v₁.1.divisors := by
  simp only [tests,mem_filter,mem_product]
  refine ⟨fun h => ⟨h.1.1,Nat.mem_divisors.mpr
    ⟨h.2,((FreeNumerator.mem_upto hw).mp h.1.1).1.ne'⟩⟩,fun h => ?_⟩
  have hh := (Nat.mem_divisors.mp h.2).1
  obtain ⟨hp,hu⟩ := (FreeNumerator.mem_upto hw).mp h.1
  exact ⟨⟨h.1,(FreeNumerator.mem_upto hw).mpr ⟨Nat.pos_of_mem_divisors h.2,
    (Nat.cast_le.mpr <| Nat.le_of_dvd hp hh).trans hu⟩⟩,hh⟩

theorem tests_card (hw : 0 ≤ W) : ((tests W).card:ℝ) ≤ W^2 := by
  refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
  rw [card_product,Nat.cast_mul,sq]
  exact mul_self_le_mul_self (by positivity) (Progressions.upto_card hw)

theorem coeff_le (hw : 0 ≤ W) (hv : v₁ ∈ tests W) : ‖coefficient v₁‖ ≤ W := by
  rw [coefficient,norm_mul,Complex.norm_natCast]
  refine (mul_le_of_le_one_left (by positivity) (Bilinear.mu_le _)).trans ?_
  exact (Nat.cast_le.mpr ((Nat.totient_le _).trans (Nat.div_le_self ..))).trans
    (((FreeNumerator.mem_upto hw).mp ((test_mem hw).mp hv).1).2)

theorem low_expand (hd : 0 < d) (hw : 0 ≤ W) (n m : ℕ) :
    low W d n m = ∑ v ∈ tests W, coefficient v * kernel d n m v := by
  have : NeZero d := ⟨hd.ne'⟩
  by_cases hn : n.Coprime d
  case neg => simp [low,kernel,hn]
  have he : d.divisors.filter (fun f : ℕ => (f:ℝ) ≤ W) =
      (upto W).filter fun f => f ∣ d := by
    ext f
    simp only [mem_filter,Nat.mem_divisors,FreeNumerator.mem_upto hw,hd.ne',ne_eq,not_false_eq_true,
      and_true]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hd,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [low,ite_eq_left hn,Marked.low_eq hn,he,tests,sum_filter,sum_filter,sum_product,mul_sum]
  refine sum_congr rfl fun f hf => ?_
  have hi : f.divisors = (upto W).filter (· ∣ f) := by
    ext i
    have hh := test_mem (v₁:=(f,i)) hw
    simpa [tests,hf] using hh.symm
  rw [hi,sum_filter]
  by_cases ht : f ∣ d
  · rw [ite_eq_left ht,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [kernel,coefficient,level,Marked.cut]
    split_ifs <;> first | tauto | ring
  simp [kernel,ht]

end
end
end Collisions.Rise

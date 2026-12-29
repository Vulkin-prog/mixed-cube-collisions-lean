module

public import MixedCube.RiBB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Evaluation on the unique reduced representative -/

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

theorem unit_transfer (h : (n:ZMod d) = b) : n.Coprime d ↔ b.Coprime d := by
  rw [← ZMod.isUnit_iff_coprime,← ZMod.isUnit_iff_coprime,h]

theorem raw_sum (hd : 0 < d) (n : ℕ) (g : ℕ → ℂ)
    (hg : ∀ b : ℕ, (n:ZMod d) = b → g b = g n) :
    ∑ b ∈ units d, rawTest d b n * g b = if n.Coprime d then g n else 0 := by
  rw [units,sum_filter,sum_eq_single_of_mem (n%d) (mem_range.mpr (Nat.mod_lt n hd))]
  · have hh := (ZMod.natCast_mod n d).symm
    rw [rawTest,ite_eq_left hh,one_mul,hg _ hh]
    simp only [← unit_transfer hh]
  intro b hb hne
  have hh : (n:ZMod d) ≠ b := fun he => hne
    ((ZMod.natCast_eq_natCast_iff' n b d).mp he |>.trans (Nat.mod_eq_of_lt <| mem_range.mp hb)).symm
  simp [rawTest,hh]

def Depends (F : ℕ → ℕ → ℂ) :=
  ∀ {d n b : ℕ}, (n:ZMod d) = b → F d b = F d n

theorem raw_dep (m : ℕ) : Depends (fun d b => rawTest d b m) := by
  intro d n b hn
  simp only [rawTest,hn]

theorem low_dep (W : ℝ) (m : ℕ) : Depends (fun d b => low W d b m) := by
  intro d n b hn
  simp only [low,Marked.low,chiDelta,FreeNumerator.Conduct.zeta,rawTest,hn,unit_transfer hn]

theorem osc_dep (hq : 0 < q) (e : ℕ) (hn : (n:ZMod (q*e)) = b) (I : Finset ℕ) (a : ℤ) :
    oscillation I a b q = oscillation I a n q := by
  have hh := ((ZMod.natCast_eq_natCast_iff ..).mp hn).of_dvd (dvd_mul_right q e)
  exact sum_congr rfl fun _ _ => spin_replace hq ((ZMod.natCast_eq_natCast_iff ..).mpr hh.symm) _

theorem osc_neg (I : Finset ℕ) (a : ℤ) (n q : ℕ) :
    oscillation I (-a) n q = conj (oscillation I a n q) := by
  simp only [oscillation,spin,neg_mul,e_neg,map_sum]

end
end
end Collisions.Rise

module

public import MixedCube.SwGoTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Order the switched variables before applying Cauchy -/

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
variable {p₃ p₄ : Badge}
variable {x₁ x₂ : Source} {z₃ z₄ : Destination}

theorem ordered (N K L D R : ℝ) (E₀ : Finset ℕ) (p : Badge) (f : Destination → ℂ) :
    ∑ z ∈ destinations N K L D R E₀ p, f z =
    ∑ r ∈ upto R, ∑ x ∈ sheet (N/p.baseD) (K/p.i) p.baseD r,
      ∑ y ∈ p.eligible E₀ L r, if p.outside x.1 x.2 ∧
        y.2 ∈ openingL (L/p.j) D p.b p.dir r x.1 x.2 ∧ Gate p.b p.baseD r y.1 y.2 x.1 x.2 (p.dir*p.y)
        then f (r,x,y) else 0 := by
  simp only [destinations,sum_filter,sum_product,sheet,cells,Badge.eligible]
  refine sum_congr rfl fun r hr => ?_
  refine sum_congr rfl fun c hc => ?_
  split
  next h =>
    refine sum_congr rfl fun k hk => sum_congr rfl fun e he => sum_congr rfl fun l hl => ?_
    have ht : (c,k) ∈ sheet (N/p.baseD) (K/p.i) p.baseD r :=
      (mem_sheet _).mpr ⟨⟨hc,h⟩,hk⟩
    have hh : Arrives N K L D R E₀ p r c k e l ↔ p.inside e r l ∧
        p.outside c k ∧ l ∈ openingL (L/p.j) D p.b p.dir r c k ∧ Gate p.b p.baseD r e l c k (p.dir*p.y) :=
      ⟨fun h₀ => ⟨(mem_filter.mp h₀.col).2,h₀.out,h₀.cut,h₀.gate⟩,fun h₀ =>
        ⟨hr,ht,h₀.2.1,mem_filter.mpr ⟨mem_product.mpr ⟨he,hl⟩,h₀.1⟩,h₀.2.2.1,h₀.2.2.2⟩⟩
    simp only [hh,ite_and]
  next h =>
    exact sum_eq_zero fun k _ => sum_eq_zero fun e _ => sum_eq_zero fun l _ =>
      ite_eq_right (fun ht => h ((mem_sheet _).mp ht.loc).1.2)

end
end
end Collisions.Switch

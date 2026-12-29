module

public import MixedCube.TrBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Localization of every incomplete product to the endpoints -/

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

structure Mesh (X H ρ : ℝ) (k h : ℕ) : Prop where
  xp : 0 < X
  hp : 0 < h
  width : 0 ≤ H
  first : 2^k * X^(1-ρ) ≤ H
  last : ((1+1/(h:ℝ))^k - 1)*X ≤ H

variable [Fintype ι]

theorem Mesh.near (h₀ : Mesh X H ρ k h) (hi : Fintype.card ι ≤ k)
    (ht : t₀ ∈ grid ι X h) (hn : tile h t₀ a₀ n ≠ 0) (hy : y ≤ X) (hu : (n:ℝ) ≤ y)
    (hw : ¬Whole X ρ y h t₀) : (n:ℝ) ≤ H ∨ y-(n:ℝ) ≤ H := by
  obtain ⟨⟨hl,hh⟩,-,hb⟩ := tile_support h₀.hp ht hn
  have he := hu.trans hy
  by_cases hv : X^(1-ρ) ≤ volume t₀
  · have hh := lt_of_not_ge (fun h => hw ⟨hv,hl.trans he,h⟩)
    have h₁ : 1 ≤ 1+1/(h:ℝ) := le_add_of_nonneg_right (by positivity)
    have h₂ := pow_le_pow_right₀ h₁ hi
    have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) n)
    have h₄ := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (one_le_pow₀ h₁ (n:=k)))
    exact Or.inr (by linarith [h₀.last])
  left
  have hx := h₀.xp
  exact hh.trans ((mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
    (le_of_not_ge hv) (prod_nonneg fun _ _ => zero_le_one.trans (one_scale _))
    (by positivity)).trans h₀.first)

def scrap (X ρ y : ℝ) (h : ℕ) (a : ι → Fn) (n : ℕ) :=
  ∑ t ∈ grid ι X h with ¬Whole X ρ y h t, tile h t a n

theorem scrap_near (h₀ : Mesh X H ρ k h) (hi : Fintype.card ι ≤ k) (hy : y ≤ X)
    (hn : (n:ℝ) ≤ y) (hu : scrap X ρ y h a₀ n ≠ 0) :
    (n:ℝ) ≤ H ∨ y-(n:ℝ) ≤ H := by
  obtain ⟨t,ht,he⟩ := exists_ne_zero_of_sum_ne_zero hu
  exact h₀.near hi (mem_filter.mp ht).1 he hy hn (mem_filter.mp ht).2

theorem scrap_bound (hx : Ambient X ε) (hi : Fintype.card ι ≤ k) (ha : ∀ i, Plain X (a₀ i))
    (hn : (n:ℝ) ≤ X) (ρ y : ℝ) (h : ℕ) :
    |scrap X ρ y h a₀ n| ≤ (X^ε)^(2*k) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (mesh_majorant (fun i => (ha i).bound) hn h).trans ((le_abs_self _).trans ?_)
  exact (divisor_bound hx hn _).trans (pow_le_pow_right₀ hx.logs.one (Nat.mul_le_mul_left _ hi))

end
end
end Collisions.Transfer

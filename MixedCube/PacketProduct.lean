module

public import MixedCube.PacketControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The changing rows and columns form a filtered product -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}
open Progressions (Thin large_squares)
open Progressions (pair pair_apply common)
variable {Λ : ℕ → ℂ}
open FreeNumerator (e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e phase_add phase_sub phase_neg
  phase_norm phase_nat_mul)
variable {s₁ s₂ : ℤ} {T₁ T₂ : Finset ℤ} {n₀ j₀ j₁ k₀ l₀ a₀ t₀' : ℕ}
variable {b₁ b₂ c₁ c₂ d₀ e₀ g₀ v₀ p₀ q₀ u₀ r₀ : ℕ} {a₁ a₂ η₁ η₂ : ℤ}
variable {τ : Tag} {row col row' col' : ℕ × ℕ}
variable {Λ₀ : ℕ × ℕ → ℂ}
variable {Rows Cols : Finset (ℕ × ℕ)} {α₀ β₀ : ℕ × ℕ → ℂ}

def columns (a : ℤ) (I : Finset ℕ) (N W : ℝ) (τ : Tag) :=
  (packet a I N W τ).image Prod.snd

def rows (a : ℤ) (I : Finset ℕ) (N W : ℝ) (τ : Tag) :=
  (packet a I N W τ).image Prod.fst

def weights (Λ : ℕ → ℂ) (Λ₀ : ℕ × ℕ → ℂ) (p : ℕ × ℕ) := Λ₀ p * (Λ p.1 * conj (Λ p.2))

def signal (a : ℤ) (τ : Tag) (G : ℕ → ℂ) (p : ℕ × ℕ) (s : ℤ) :=
  G p.1 * conj (G p.2) * twist a τ p s

def packetColumn (a : ℤ) (τ : Tag) (G : ℕ → ℂ) (X : Finset (ℕ × ℕ)) (T : Finset ℤ)
    (α : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :=
  ∑ r ∈ X, if coupled τ r p then α r * ∑ s ∈ T, signal a τ G p s * swirl a τ r p s else 0

theorem signal_bound (hg : Point N Z G) (hp : Column τ N W col) (s : ℤ) :
    ‖signal a τ G col s‖ ≤ Z^2 := by
  obtain ⟨hl,hr⟩ := mem_product.mp hp.clean.1
  rw [signal,norm_mul,twist,spin_norm,mul_one,norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul (hg _ hl) (hg _ hr) (norm_nonneg _) ((norm_nonneg _).trans (hg _ hl))

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.rows (hx : row ∈ Marked.rows a I N W τ) : Row τ I row := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact h.row_info hz

theorem Dyad.cols (hy : col ∈ columns a I N W τ) : Column τ N W col := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact h.column_info hz

theorem Dyad.product (ht : Modest W τ) :
    packet a I N W τ =
      ((Marked.rows a I N W τ) ×ˢ (columns a I N W τ)).filter (fun z => coupled τ z.1 z.2) := by
  ext ⟨x,y⟩
  rw [mem_filter,mem_product]
  constructor
  · intro hz
    exact ⟨⟨mem_image_of_mem Prod.fst hz,mem_image_of_mem Prod.snd hz⟩,
      (h.join ht (h.row_info hz) (h.column_info hz)).mp hz⟩
  rintro ⟨⟨hx,hy⟩,hc⟩
  exact (h.join ht (h.rows hx) (h.cols hy)).mpr hc

theorem Dyad.factor (ht : Modest W τ) :
    bill a I N W τ T₁ Λ₀ (stripe Λ G) =
      ∑ y ∈ columns a I N W τ, packetColumn a τ G (Marked.rows a I N W τ) T₁ (weights Λ Λ₀) y := by
  rw [bill,h.product ht,sum_filter,sum_product,sum_comm]
  refine sum_congr rfl fun y hy => sum_congr rfl fun x hx => ?_
  have he := (h.rows hx).code (h.cols hy)
  by_cases hh : coupled τ x y
  · simp only [leading,he,ite_eq_left hh,signal,stripe,weights,mul_sum]
    exact sum_congr rfl fun s _ => by ring
  simp only [ite_eq_right hh]

omit h in
theorem Dyad.row_bound (hΛ : ∀ q, ‖Λ q‖ ≤ 1) (hl : ∀ z ∈ focus a I N W, ‖Λ₀ z.1‖ ≤ 1)
    (hx : row ∈ Marked.rows a I N W τ) : ‖weights Λ Λ₀ row‖ ≤ 1 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  rw [weights,norm_mul,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (by positivity) (hl z (mem_filter.mp hz).1)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hΛ _)).trans (hΛ _))

end
end
end Collisions.Marked

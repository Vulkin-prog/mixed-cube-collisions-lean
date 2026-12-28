module

public import MixedCube.PrimeColours
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The inner sum for a cross-coprime family -/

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

abbrev Atom := (ℕ × ℕ) × ℤ
variable {x₀ y₀ x₁ y₁ : Atom} {Atoms : Finset Atom} {f₀ : Atom → ℂ}

def line (a : ℤ) (τ : Tag) (Atoms : Finset Atom) (f : Atom → ℂ) (row : ℕ × ℕ) :=
  ∑ x ∈ Atoms, if coupled τ row x.1 then f x * swirl a τ row x.1 x.2 else 0

def crossed (a : ℤ) (τ : Tag) (Rows : Finset (ℕ × ℕ)) (Atoms : Finset Atom)
    (α : ℕ × ℕ → ℂ) (f : Atom → ℂ) := ∑ x ∈ Rows, α x * line a τ Atoms f x

structure Valid (τ : Tag) (N W : ℝ) (n : ℕ) (Atoms : Finset Atom) : Prop where
  col : ∀ i ∈ Atoms, Column τ N W i.1
  freq : ∀ i ∈ Atoms, i.2 ∈ band n
  cross : ∀ i ∈ Atoms, ∀ j ∈ Atoms, (τ.b i.1).Coprime (τ.c j.1)

theorem exchange (a : ℤ) (τ : Tag) (G : ℕ → ℂ) (X Y : Finset (ℕ × ℕ)) (T : Finset ℤ)
    (α β : ℕ × ℕ → ℂ) :
    ∑ y ∈ Y, β y * packetColumn a τ G X T α y =
      crossed a τ X (Y ×ˢ T) α (fun i => β i.1 * signal a τ G i.1 i.2) := by
  simp only [packetColumn,crossed,line,sum_product,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hh : coupled τ x y
  · simp only [ite_eq_left hh,mul_sum]
    exact sum_congr rfl fun s _ => by ring
  simp [hh]

theorem tau_sub (hp : 0 < k) (hd : d ∣ k) : tau d ≤ tau k := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro e he
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors he).trans hd,hp.ne'⟩

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.taus (hp : Column τ N W col) : tau (τ.b col)*tau (τ.c col) ≤ Z^2 := by
  obtain ⟨hu,hv⟩ := mem_product.mp hp.clean.1
  have he := (tau_sub (in_box hu) (dvd_of_mul_left_eq _ hp.first)).trans (h.tn _ hu)
  have he' := (tau_sub (in_box hv) (dvd_of_mul_left_eq _ hp.second)).trans (h.tn _ hv)
  rw [sq]
  exact mul_le_mul he he' (Nat.cast_nonneg _) h.zp.le

theorem Dyad.bill_bound (ht : Modest W τ) (hs : T₁ ⊆ band n)
    (hg : Point N Z G) (hΛ : ∀ q, ‖Λ q‖ ≤ 1) (hl : ∀ z ∈ focus a I N W, ‖Λ₀ z.1‖ ≤ 1)
    (hb : ∀ (Rows : Finset (ℕ × ℕ)) (Atoms : Finset Atom), (∀ x ∈ Rows, Row τ I x) →
      Valid τ N W n Atoms → ∀ (α : ℕ × ℕ → ℂ) (f : Atom → ℂ), (∀ x ∈ Rows, ‖α x‖ ≤ 1) →
        (∀ y ∈ Atoms, ‖f y‖ ≤ Z^4) → ‖crossed a τ Rows Atoms α f‖ ≤ B) :
    ‖bill a I N W τ T₁ Λ₀ (stripe Λ G)‖ ≤ B := by
  rw [h.factor ht]
  refine color_average (b:=τ.b) (c:=τ.c) (Z:=Z^2) _ (fun _ hy => (h.cols hy).bp)
    (fun _ hy => (h.cols hy).cp) (fun _ hy => (h.cols hy).cop) (fun _ hy => h.taus (h.cols hy)) ?_
  intro T hT hh β hβ
  rw [exchange]
  refine hb _ _ (fun _ hx => h.rows hx) ⟨?_,?_,?_⟩ _ _
    (fun _ hx => Dyad.row_bound hΛ hl hx) ?_
  · exact fun _ hy => h.cols (hT (mem_product.mp hy).1)
  · exact fun _ hy => hs (mem_product.mp hy).2
  · exact fun _ hi _ hj => hh _ (mem_product.mp hi).1 _ (mem_product.mp hj).1
  intro i hi
  have hi' := (mem_product.mp hi).1
  rw [norm_mul,show Z^4 = Z^2*Z^2 by ring]
  exact mul_le_mul (hβ _ hi') (signal_bound hg (h.cols (hT hi')) _) (norm_nonneg _) (sq_nonneg _)

end
end
end Collisions.Marked

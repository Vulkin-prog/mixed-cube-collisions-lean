module

public import MixedCube.ModeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Cauchy–Schwarz over the two surviving reduced moduli -/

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
variable {x₀ y₀ x₁ y₁ : Atom} {Atoms : Finset Atom} {f₀ : Atom → ℂ}
variable {ψ₀ : ℕ → ℝ} {β₁ : ℕ → ℕ → ℤ → ℂ}
open FreeNumerator (e_reduce e_dvd)
variable {p₁ p₂ : Atom × Atom} {Pairs : Finset (Atom × Atom)}
variable {m₀ m₁ : Mode} {Ω : Finset Mode}

def flipRow (τ : Tag) (r : ℕ × ℕ) := (τ.t r,τ.r r)

theorem flip_injective (hx : ∀ i ∈ Rows, Row τ I i) :
    Set.InjOn (flipRow τ) (Rows : Set (ℕ × ℕ)) := by
  intro i hi j hj he
  rw [flipRow,flipRow,Prod.mk.injEq] at he
  exact Prod.ext (by rw [← (hx _ hi).first,← (hx _ hj).first,he.2])
    (by rw [← (hx _ hi).second,← (hx _ hj).second,he.1])

theorem scale_box (hQ : 0 < Q) (hg : 0 < g) (hq : q ∈ box Q) (he : g * r = q) :
    r ∈ box (Q/g) := by
  have hp : (0:ℝ) < g := by positivity
  obtain ⟨hl,hu⟩ := (mem_box hQ.le).mp hq
  rw [← he,Nat.cast_mul] at hl hu
  rw [mem_box (by positivity),div_lt_iff₀ hp,← mul_div_assoc,le_div_iff₀ hp,mul_comm (r:ℝ)]
  exact ⟨hl,hu⟩

theorem flip_image (hQ : 0 < Q) (hg : 0 < τ.g) (hi : I ⊆ box Q)
    (hx : ∀ i ∈ Rows, Row τ I i) :
    Rows.image (flipRow τ) ⊆ box (Q/τ.g) ×ˢ box (Q/τ.g) := by
  intro z hz
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hz
  have hf := hx i hi'
  exact mem_product.mpr ⟨scale_box hQ hg (hi hf.mem.2) hf.second,
    scale_box hQ hg (hi hf.mem.1) hf.first⟩

theorem wide_box (hp : 0 < R) : box R ⊆ wide R := by
  intro i hi
  refine mem_Icc.mpr ⟨in_box hi,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
  exact ((mem_box hp.le).mp hi).2.trans ((by linarith : 2*R ≤ 5*R).trans (Nat.le_ceil _))

theorem line_raw (a : ℤ) (τ : Tag) (Atoms : Finset Atom) (f : Atom → ℂ) (row : ℕ × ℕ) :
    line a τ Atoms f row = raw a τ Atoms f (flipRow τ row) := by
  refine sum_congr rfl fun x _ => ?_
  rw [term,mul_ite,mul_zero]
  rfl

theorem Weight.lift_square (hp : 0 < R) (h : Weight R ψ₀)
    (hx : ∀ i ∈ Rows, Row τ I i)
    (hi : Rows.image (flipRow τ) ⊆ box R ×ˢ box R) (a : ℤ) (Atoms : Finset Atom)
    (f : Atom → ℂ) :
    ∑ row ∈ Rows, ‖line a τ Atoms f row‖^2 ≤ second a τ Atoms f R ψ₀ := by
  refine sum_le_sum_of_injOn (flipRow τ) (flip_injective hx)
    (hi.trans (product_subset_product (wide_box hp) (wide_box hp))) ?_
    (fun z _ _ => mul_nonneg (h.nonneg z) (sq_nonneg _))
  intro i hmem
  obtain ⟨ht,hr⟩ := mem_product.mp (hi (mem_image_of_mem _ hmem))
  rw [line_raw,dim,h.full _ ht,h.full _ hr,one_mul,one_mul]

theorem Weight.crossed_le (hp : 0 < R) (h : Weight R ψ₀)
    (hx : ∀ i ∈ Rows, Row τ I i) (hi : Rows.image (flipRow τ) ⊆ box R ×ˢ box R)
    (ha : ∀ i ∈ Rows, ‖α₀ i‖ ≤ 1) :
    ‖crossed a τ Rows Atoms α₀ f₀‖^2 ≤ (2*R)^2 * second a τ Atoms f₀ R ψ₀ := by
  have he := norm_sum_le Rows (fun r => α₀ r * line a τ Atoms f₀ r)
  simp only [norm_mul] at he
  refine (pow_le_pow_left₀ (norm_nonneg _) he _).trans
    ((sum_mul_sq_le_sq_mul_sq Rows _ _).trans (mul_le_mul ?_ (h.lift_square hp hx hi ..)
      (by positivity) (sq_nonneg _)))
  refine (sum_le_sum (g:=fun _ => 1) fun _ hh => pow_le_one₀ (norm_nonneg _) (ha _ hh)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  have hc := (card_le_card hi)
  rw [card_image_of_injOn (flip_injective hx),card_product] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul,sq]
  exact mul_self_le_mul_self (by positivity) (card_box hp.le)

end
end
end Collisions.Marked

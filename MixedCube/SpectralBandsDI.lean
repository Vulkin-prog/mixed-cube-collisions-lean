module

public import MixedCube.SpectralSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Covering all nonzero modes by logarithmically many admissible blocks -/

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
variable {c₃ c₄ : (Atom × Atom) × (Atom × Atom)}
variable {neg : Bool} {A₀ : Mode → ℂ}
open FreeNumerator (cover cover_mem cover_pos)

abbrev Slice := ℝ × ℝ × ℝ × Bool

def slices (L H : ℝ) :=
  cover 1 (L^2) ×ˢ cover 1 (L^2) ×ˢ cover 1 (H*L^4) ×ˢ (univ : Finset Bool)

def panel (s : Slice) := bin (max 2 s.1) (max 1 s.2.1) (max 1 s.2.2.1) s.2.2.2

def Fits (L H : ℝ) (m : Mode) :=
  (2:ℝ) ≤ m.1 ∧ (m.1:ℝ) ≤ L^2 ∧ (1:ℝ) ≤ m.2.1 ∧ (m.2.1:ℝ) ≤ L^2 ∧ m.2.2 ≠ 0 ∧
    (m.2.2.natAbs:ℝ) ≤ H*L^4

theorem interval_hit (hp : 0 < q) (hl : 1 ≤ A) (ha : A ≤ q) (hh : (q:ℝ) ≤ U) :
    ∃ B ∈ cover 1 U, q ∈ interval (max A B) := by
  obtain ⟨B,hB,hq⟩ := cover_mem hp (hl.trans ha) hh
  obtain ⟨h₁,h₂⟩ := (mem_box (cover_pos hB).le).mp hq
  exact ⟨B,hB,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,Nat.le_floor
      (h₂.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)))⟩,
    max_le ha h₁.le⟩⟩

theorem Fits.slices (h : Fits L H m₀) :
    ∃ s ∈ Marked.slices L H, m₀ ∈ panel s := by
  obtain ⟨hu,hU,hv,hV,ht,hT⟩ := h
  have hp := Int.natAbs_pos.mpr ht
  obtain ⟨U,h₁,h₂⟩ := interval_hit (q:=m₀.1)
    (by exact_mod_cast (show (0:ℝ) < m₀.1 by linarith)) (by norm_num) hu hU
  obtain ⟨V,h₃,h₄⟩ := interval_hit (q:=m₀.2.1) (by exact_mod_cast hv) le_rfl hv hV
  obtain ⟨T,h₅,h₆⟩ := interval_hit hp le_rfl (by exact_mod_cast hp) hT
  let b := decide (m₀.2.2 < 0)
  have he : signed b m₀.2.2.natAbs = m₀.2.2 := by
    simp only [signed,b,decide_eq_true_eq]
    split <;> omega
  exact ⟨(U,V,T,b),mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₃,mem_product.mpr ⟨h₅,mem_univ _⟩⟩⟩,
    mem_product.mpr ⟨h₂,mem_product.mpr ⟨h₄,mem_image.mpr ⟨_,h₆,he⟩⟩⟩⟩

theorem BoxSize.count (hb : BoxSize X Q R L H) (hx : Logs X Z) (hp : 1 ≤ X) :
    ((slices L H).card:ℝ) ≤ 2*Z^3 := by
  have hl := one_le_pow₀ hb.base (n:=2)
  have ht := one_le_mul_of_one_le_of_one_le hb.cap (one_le_pow₀ hb.base (n:=4))
  have hs : X^(4/5:ℝ) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (4:ℝ)/5 ≤ 1)).trans_eq (Real.rpow_one X)
  have h₁ := hx.cover_size 1 hl (by linarith [hb.upper])
  have h₂ := hx.cover_size 1 ht (by linarith [hb.fourth])
  have hz : 0 ≤ Z := (Nat.cast_nonneg _).trans h₁
  simp only [slices,card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ Z*(Z*(Z*2)) := by gcongr
    _ = _ := by ring

end
end
end Collisions.Marked

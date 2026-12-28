module

public import MixedCube.PacketParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Recombining the two sides with a single coprimality test -/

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

theorem Row.seed_inv (hx : Row τ I row) (hy : Column τ N W col) :
    (τ.b col * τ.t row * (τ.g*τ.r row)).Coprime τ.D := by
  rw [hx.first]
  exact ((hy.stripped.cop.symm).mul_left
    (hx.other.symm.of_dvd_left (dvd_of_mul_left_eq _ hx.second))).mul_left hx.seed.symm

theorem Row.test (hx : Row τ I row) (hy : Column τ N W col) :
    coupled τ row col ↔ col.1.Coprime row.1 ∧ col.2.Coprime row.2 := by
  have hr : τ.r row ∣ row.1 := dvd_of_mul_left_eq _ hx.first
  have ht : τ.t row ∣ row.2 := dvd_of_mul_left_eq _ hx.second
  have hb : τ.D.Coprime (τ.b col) := hy.stripped.cop
  have he := hx.other.of_dvd_right ht
  have hu := hx.seed.of_dvd_right hr
  have hv := he.of_dvd_left hy.stripped.contains
  have hc := hy.cop.symm
  have hg := hx.cp
  rw [← hx.first,← hx.second,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right,
    and_iff_right hy.gp,and_iff_right hy.gq,← hy.first,← hy.second]
  simp only [coupled,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
  exact ⟨fun h => ⟨⟨hu,h.1.2.2.symm⟩,⟨hv,h.2.2.1⟩⟩,
    fun h => ⟨⟨hb,hc,h.1.2.symm⟩,he,h.2.2,hg⟩⟩

theorem Row.code (hx : Row τ I row) (hy : Column τ N W col) : tag (row,col) = τ := by
  have he : commonPart row = τ.g := hx.common
  have hl := hx.left
  have hr := hx.right
  unfold Tag.r at hl
  unfold Tag.t at hr
  simp only [tag,he,hy.common,hy.full,hl,hr]

theorem Dyad.join (h : Dyad a I Q N W Z) (hl : Modest W τ) (hx : Row τ I row)
    (hy : Column τ N W col) :
    (row,col) ∈ packet a I N W τ ↔ coupled τ row col := by
  rw [packet,mem_filter,and_iff_left (hx.code hy),hx.test hy]
  refine ⟨fun hz => h.root_units hz,fun hh => ?_⟩
  have hg : (row.1.gcd row.2:ℝ) ≤ W := by
    change (commonPart row:ℝ) ≤ W
    rw [hx.common];exact hl.gl
  have he : (col.1:ZMod (row.1.gcd row.2)) = col.2 := by
    change (col.1:ZMod (commonPart row)) = col.2
    rw [hx.common];exact hy.compatible
  exact mem_focus.mpr ⟨⟨hx.mem,hg⟩,hy.clean,ok.both
    (h.pos hx.mem.1) (h.pos hx.mem.2) hh.1 hh.2 he _⟩

end
end
end Collisions.Marked

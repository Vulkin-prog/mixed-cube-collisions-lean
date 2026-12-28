module

public import MixedCube.PacketEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # From solvability to the two sides of each packet -/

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

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.root_ok (hz : w₀ ∈ focus a I N W) :
    ok a w₀.1.1 w₀.2.1 (root a w₀) ∧ ok a w₀.1.2 w₀.2.2 (root a w₀) := by
  obtain ⟨⟨⟨hq,hd⟩,_⟩,_,hr⟩ := mem_focus.mp hz
  have he := root_works hr
  rw [detect,Pi.mul_apply,mul_ne_zero_iff] at he
  exact ⟨(ok_iff (h.pos hq)).mpr he.1,(ok_iff (h.pos hd)).mpr he.2⟩

theorem Dyad.root_units (hz : w₀ ∈ focus a I N W) :
    w₀.2.1.Coprime w₀.1.1 ∧ w₀.2.2.Coprime w₀.1.2 := by
  obtain ⟨⟨⟨hq,hd⟩,_⟩,_⟩ := mem_focus.mp hz
  obtain ⟨hl,hr⟩ := h.root_ok hz
  exact ⟨hl.unit (h.cp _ hq),hr.unit (h.cp _ hd)⟩

theorem Dyad.row_info (hpkt : w₀ ∈ packet a I N W τ) : Row τ I w₀.1 := by
  obtain ⟨hz,rfl⟩ := mem_filter.mp hpkt
  obtain ⟨⟨⟨hq,hd⟩,_⟩,hp,_⟩ := mem_focus.mp hz
  have hn := in_box (mem_product.mp hp.1).1
  have hh := repeated_spec hn
  obtain ⟨k,_,hk⟩ := hh.support
  obtain ⟨hl,hr⟩ := h.root_units hz
  have hg := Nat.gcd_pos_of_pos_left w₀.1.2 (h.pos hq)
  refine ⟨⟨hq,hd⟩,rfl,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),?_,?_,Nat.coprime_div_gcd_div_gcd hg,
    hl.of_dvd_left hh.left,((hr.of_dvd_left hh.right).pow_left k).of_dvd_left hk,rfl,rfl⟩
  · exact Nat.div_pos (Nat.le_of_dvd (h.pos hq) (Nat.gcd_dvd_left ..)) hg
  exact Nat.div_pos (Nat.le_of_dvd (h.pos hd) (Nat.gcd_dvd_right ..)) hg

theorem Dyad.column_info (hpkt : w₀ ∈ packet a I N W τ) : Column τ N W w₀.2 := by
  obtain ⟨hz,rfl⟩ := mem_filter.mp hpkt
  obtain ⟨⟨⟨hq,hd⟩,_⟩,hp,_⟩ := mem_focus.mp hz
  have hn := in_box (mem_product.mp hp.1).1
  have hu := in_box (mem_product.mp hp.1).2
  have hh := repeated_spec hn
  obtain ⟨hl,hr⟩ := h.root_units hz
  obtain ⟨hi,hj⟩ := h.root_ok hz
  refine ⟨hp,rfl,rfl,hh,?_,?_,Nat.mul_div_cancel' hh.left,Nat.mul_div_cancel' hh.right,
    Nat.mul_div_cancel' hh.contains,(hh.base hn).1,(hh.base hn).2,
    hl.of_dvd_right (Nat.gcd_dvd_left ..),hr.of_dvd_right (Nat.gcd_dvd_right ..),
    hi.shared hj (h.pos hq) (h.pos hd) (h.cp _ hq)⟩
  · exact Nat.div_pos (Nat.le_of_dvd hn hh.left) (Nat.pos_of_dvd_of_pos hh.left hn)
  exact Nat.div_pos (Nat.le_of_dvd hu hh.right) (Nat.pos_of_dvd_of_pos hh.right hu)

end
end
end Collisions.Marked

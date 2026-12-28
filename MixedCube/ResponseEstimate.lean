module

public import MixedCube.AdmissibleModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The zero and nonzero parts of the smoothed square -/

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

theorem wide_card (hr : 1 ≤ R) : ((wide R).card:ℝ) ≤ 6*R := by
  rw [wide,Nat.card_Icc, Nat.add_sub_cancel]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 5*R by linarith)]

theorem Weight.response (h : Weight R ψ₀) (hr : 1 ≤ R) (m : Mode) :
    ‖Marked.response R ψ₀ m‖ ≤ (6*R)^2 := by
  rw [response_eq]
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => 1) ?_).trans ?_)
  · intro z _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h.nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
    · exact (mul_le_of_le_one_left (h.bounds _).1 (h.bounds _).2).trans (h.bounds _).2
    unfold dual
    split
    · exact (spin_norm ..).le
    simp
  rw [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul,sq]
  exact mul_self_le_mul_self (by positivity) (wide_card hr)

variable (h : MassData τ a N W Z n Atoms)
include h

theorem MassData.zero_cost (hf : ∀ y ∈ Atoms, ‖f₀ y‖ ≤ Z^4)
    (hs : Weight R ψ₀) (hr : 1 ≤ R) (hq : R ≤ Q) (hh : (n:ℝ) ≤ H*N) :
    ‖responseSum a τ (zeroes τ a Atoms) f₀ R ψ₀‖ ≤ 288*Z^10*Q^2*N^3*H := by
  have hp := zero_lt_one.trans_le hr
  have hz := zero_lt_one.trans_le h.z
  have hn := h.np
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => Z^8*(6*R)^2) ?_).trans ?_)
  · intro p hi
    rw [norm_mul]
    exact mul_le_mul (pair_cost hf (mem_filter.mp hi).1) (hs.response hr _) (norm_nonneg _)
      (by positivity)
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ 8*Z^2*N^2*n * (Z^8*(6*R)^2) :=
      mul_le_mul_of_nonneg_right h.zero_card (by positivity)
    _ ≤ 8*Z^2*N^2*(H*N) * (Z^8*(6*Q)^2) := by
      have hh' : 0 ≤ H*N := (Nat.cast_nonneg _).trans hh
      have hq' := hp.trans_le hq
      gcongr
    _ = _ := by ring

theorem MassData.live_cost (hf : ∀ y ∈ Atoms, ‖f₀ y‖ ≤ Z^4)
    (hs : Spectral X Z R ψ₀) (hl : Modest W τ) (hw : 1 ≤ W)
    (hn : 2*W ≤ N) (ha : |(a:ℝ)| ≤ W) (hh : (n:ℝ) ≤ H*N)
    (hb : BoxSize X Q R (envelope N W) H) (hx : Logs X Z) (hp : 1 ≤ X) :
    ‖responseSum a τ (live τ a Atoms) f₀ R ψ₀‖^2 ≤
      98304*Z^27*W^10*Q^3*H^3*N^11 := by
  rw [live_group]
  have he : 2 ≤ envelope N W ^ 2 := by nlinarith [envelope_two hw hn]
  refine (h.all_panels hf hs hb he hx hp (fun _ hm =>
    h.toValid.range hl hw hn ha hh hb.cap hm)).trans ?_
  have hz := zero_lt_one.trans_le h.z
  have hq := zero_lt_one.trans_le (hb.one.trans hb.high)
  have hh' := zero_lt_one.trans_le hb.cap
  have hm := h.np
  have hl' := zero_lt_one.trans_le hb.base
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
    (by positivity)).trans_eq ?_
  unfold envelope
  ring

end
end
end Collisions.Marked

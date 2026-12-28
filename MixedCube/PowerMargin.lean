module

public import MixedCube.ResponseEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The two finite inequalities which buy a saving in a packet -/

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

structure Margin (Q N W Z H D : ℝ) : Prop where
  positive : 0 < D
  diagonal : 2304*Z^10*H*D^6 ≤ N
  spectral : (64*98304)*Z^27*W^10*H^3*D^12*N^3 ≤ Q

theorem Margin.diag (h : Margin Q N W Z H D) (hn : 0 < N) (hq : 0 < Q) :
    288*Z^10*Q^2*N^3*H ≤ Q^2*N^4/(8*D^6) := by
  have hd := h.positive
  field_simp
  linarith only [h.diagonal]

theorem Margin.osc (h : Margin Q N W Z H D) (hn : 0 < N) (hq : 0 < Q) :
    98304*Z^27*W^10*Q^3*H^3*N^11 ≤ (Q^2*N^4/(8*D^6))^2 := by
  have hd := h.positive
  field_simp
  linarith only [h.spectral]

theorem split_sum (τ : Tag) (a : ℤ) (S : Finset Atom) (f : Atom → ℂ) (R : ℝ) (ψ : ℕ → ℝ) :
    responseSum a τ (S ×ˢ S) f R ψ = responseSum a τ (zeroes τ a S) f R ψ +
      responseSum a τ (live τ a S) f R ψ :=
  (sum_filter_add_sum_filter_not _ (fun z : Atom × Atom => freq τ a z.1 z.2 = 0)
    (fun z => pairWeight f z * response R ψ (mode τ a z))).symm

variable (h : MassData τ a N W Z n Atoms)
include h

theorem MassData.second_bound (hf : ∀ y ∈ Atoms, ‖f₀ y‖ ≤ Z^4)
    (hs : Spectral X Z R ψ₀) (hl : Modest W τ) (hw : 1 ≤ W)
    (hn : 2*W ≤ N) (ha : |(a:ℝ)| ≤ W) (hh : (n:ℝ) ≤ H*N)
    (hb : BoxSize X Q R (envelope N W) H) (hx : Logs X Z) (hp : 1 ≤ X)
    (hd : Margin Q N W Z H D) :
    second a τ Atoms f₀ R ψ₀ ≤ Q^2*N^4/(4*D^6) := by
  have hq := zero_lt_one.trans_le (hb.one.trans hb.high)
  have hn' : 0 < N := by linarith
  have hj := (h.live_cost hf hs hl hw hn ha hh hb hx hp).trans (hd.osc hn' hq)
  have he := (h.zero_cost hf hs.toWeight hb.one hb.high hh).trans (hd.diag hn' hq)
  have hc := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hj
  rw [← Real.norm_of_nonneg (hs.toWeight.second_nonneg (a:=a) (τ:=τ) (Atoms:=Atoms) (f₀:=f₀)),
    ← Complex.norm_real,h.toValid.second_eq,split_sum]
  exact (norm_add_le ..).trans ((add_le_add he hc).trans_eq (by ring))

theorem MassData.crossed_bound (hf : ∀ y ∈ Atoms, ‖f₀ y‖ ≤ Z^4)
    (hs : Spectral X Z R ψ₀) (hl : Modest W τ) (hw : 1 ≤ W)
    (hn : 2*W ≤ N) (ha : |(a:ℝ)| ≤ W) (hh : (n:ℝ) ≤ H*N)
    (hb : BoxSize X Q R (envelope N W) H) (hx : Logs X Z) (hp : 1 ≤ X)
    (hd : Margin Q N W Z H D) (hr : ∀ i ∈ Rows, Row τ I i)
    (hi : Rows.image (flipRow τ) ⊆ box R ×ˢ box R) (hα : ∀ i ∈ Rows, ‖α₀ i‖ ≤ 1) :
    ‖crossed a τ Rows Atoms α₀ f₀‖ ≤ Q^2*N^2/D^3 := by
  have hp' := zero_lt_one.trans_le hb.one
  have hdp := hd.positive
  have h₁ := hs.toWeight.crossed_le (a:=a) (f₀:=f₀) (Atoms:=Atoms) hp' hr hi hα
  have h₂ := h.second_bound hf hs hl hw hn ha hh hb hx hp hd
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h₁.trans ?_)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hb.high (by norm_num : (0:ℝ) ≤ 2)) 2)
    h₂ hs.toWeight.second_nonneg (by positivity)).trans_eq ?_
  ring

end
end
end Collisions.Marked

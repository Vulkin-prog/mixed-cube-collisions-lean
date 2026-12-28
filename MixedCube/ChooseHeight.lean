module

public import MixedCube.ShortSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Integer choices of the Fourier cutoff and smoothing shifts -/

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

theorem floor_half (hx : 2 ≤ x) : x ≤ 2*(⌊x⌋₊:ℝ) := by
  linarith [Nat.lt_floor_add_one x]

namespace Sizes
variable (h : Sizes X ε ξ M N Q)
include h

theorem mZ : 2 ≤ M / X^ε := by
  rw [le_div_iff₀ h.zp]
  exact h.high (h.c2.mul (h.pow ε) h.xp) h.long.low (by linarith [h.eps])

theorem nbound : (height X M Q:ℝ) ≤ stretch X * N := by
  have hp := h.qp
  have hm := h.mp
  have hd := zero_lt_one.trans_le h.gp
  refine (Nat.floor_le (by positivity : 0 ≤ Q^2*gain X/M)).trans ?_
  rw [div_le_iff₀ hm,mul_assoc,mul_comm N M]
  have he := mul_le_mul_of_nonneg_left h.mass (show 0 ≤ stretch X from zero_le_one.trans h.hp)
  unfold stretch at he
  rw [← Real.rpow_add h.xp] at he
  exact h.high ((h.moduli.high.nat 2 h.xp).mul (h.pow (1/10^6)) h.xp) he (by norm_num)

theorem nshort : 2*(height X M Q:ℝ) < Q^2/X^ξ := by
  have hp := h.qp
  have hm := h.mp
  have hd := zero_lt_one.trans_le h.gp
  have hw := zero_lt_one.trans_le h.wp
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.floor_le (by positivity : 0 ≤ Q^2*gain X/M)) (by norm_num : (0:ℝ) ≤ 2)) ?_
  have he : 4*gain X*X^ξ ≤ M :=
    h.high (((h.const (x:=4) (by norm_num) (by norm_num)).mul (h.pow (1/10^6)) h.xp).mul (h.pow ξ) h.xp) h.long.low (by linarith [h.eps,h.tiny])
  field_simp
  nlinarith [mul_pos hd hw]

theorem nupper : (height X M Q:ℝ)*M ≤ Q^2*gain X := by
  have hp := h.qp
  have hm := h.mp
  have hd := zero_lt_one.trans_le h.gp
  exact (le_div_iff₀ hm).mp (Nat.floor_le (by positivity))

theorem nlower : shiftGain X * (4*Q^2) ≤ (width M (X^ε):ℝ)*height X M Q := by
  have hs : 16*shiftGain X*X^ε ≤ gain X :=
    h.high (((h.const (x:=16) (by norm_num) (by norm_num)).mul (h.pow (1/(2*10^6))) h.xp).mul (h.pow ε) h.xp) (show X^(1/10^6:ℝ) ≤ gain X from le_rfl)
      (by linarith [h.eps])
  have hp := h.qp
  have hm := h.mp
  have hd := zero_lt_one.trans_le h.gp
  have hz := h.zp
  have hi := mul_le_mul (floor_half h.mZ) (floor_half h.nlarge) (by positivity) (by positivity)
  have he : M/X^ε*(Q^2*gain X/M) = Q^2*gain X/X^ε := by field_simp
  rw [he,div_le_iff₀ hz] at hi
  unfold width height
  apply le_of_mul_le_mul_left _ hz
  linarith only [hi,mul_le_mul_of_nonneg_right hs (sq_nonneg Q)]

theorem shifts : Shape M ⌊M/2⌋₊ ⌈2*M⌉₊ rounds (width M (X^ε)) := by
  have hm := h.mp
  have hz := h.zp
  have he : 2*(rounds:ℝ) ≤ X^ε := le_trans (by norm_num [rounds]) h.budget
  have hh : 8 ≤ M := by linarith [h.smallM,h.wp]
  refine ⟨hm,Nat.floor_pos.mpr (by linarith [h.mZ]),?_,?_,Nat.le_ceil _,?_⟩
  · linarith [floor_half (show 2 ≤ M/2 by linarith)]
  · have hc : (rounds:ℝ) * width M (X^ε) ≤ M/2 := by
      refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ M/X^ε))
        (by positivity)).trans ?_
      field_simp
      linarith
    linarith [Nat.floor_le (show 0 ≤ M/2 by positivity)]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*M by positivity)]
end Sizes

end
end
end Collisions.Marked

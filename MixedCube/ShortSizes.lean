module

public import MixedCube.FiniteShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Coarse power ranges for the dyadic short-factor estimate -/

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

def gain (X : ℝ) := X^(1/10^6:ℝ)
def shiftGain (X : ℝ) := X^(1/(2*10^6):ℝ)
def stretch (X : ℝ) := X^(13/10^5:ℝ)
def rounds : ℕ := 10^7
def height (X M Q : ℝ) := ⌊Q^2*gain X/M⌋₊
def width (M Z : ℝ) := ⌊M/Z⌋₊

structure Sizes (X ε ξ M N Q : ℝ) : Prop extends Ambient X ε where
  budget : 10^8 ≤ X^ε
  eps : ε ≤ 1/10^10
  rate : 0 < ξ
  tiny : ξ ≤ 1/10^10
  long : Between X M (83/100) (9998/10000)
  short : Between X N (29/10^5) (165001/10^6)
  moduli : Between X Q (49999/10^5) (50006/10^5)
  mass : X^(999999/10^6:ℝ) ≤ M*N

namespace Sizes
variable (h : Sizes X ε ξ M N Q)
include h

theorem mp : 0 < M := h.long.pos h.xp
theorem np : 0 < N := h.short.pos h.xp
theorem qp : 0 < Q := h.moduli.pos h.xp
theorem zp : 0 < X^ε := Real.rpow_pos_of_pos h.xp _
theorem wp : 1 ≤ X^ξ := Real.one_le_rpow h.one h.rate.le
theorem gp : 1 ≤ gain X := Real.one_le_rpow h.one (by norm_num)
theorem hp : 1 ≤ stretch X := Real.one_le_rpow h.one (by norm_num)
theorem mX : M ≤ X := h.top h.long.high (by norm_num)
theorem nX : N ≤ X := h.top h.short.high (by norm_num)
theorem qX : Q ≤ X := h.top h.moduli.high (by norm_num)

theorem const {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 10^8) : Cover X x ε :=
  ⟨hx,hb.trans h.budget⟩

theorem smallM : 8*X^ξ ≤ M :=
  h.high ((h.const (by norm_num) (by norm_num)).mul (h.pow ξ) h.xp)
    h.long.low (by linarith [h.eps,h.tiny])
theorem smallN : 2*X^ξ ≤ N :=
  h.high (h.c2.mul (h.pow ξ) h.xp) h.short.low (by linarith [h.eps,h.tiny])
theorem minQ : X^(49/100:ℝ)*X^ξ ≤ Q :=
  h.high ((h.pow _).mul (h.pow _) h.xp) h.moduli.low (by linarith [h.tiny])

theorem nlarge : 2 ≤ Q^2 * gain X / M := by
  rw [le_div_iff₀ h.mp]
  have hx := h.xp
  have hl := pow_le_pow_left₀ (by positivity) h.moduli.low 2
  rw [← Real.rpow_mul_natCast h.xp.le] at hl
  have he := mul_le_mul_of_nonneg_right hl (show 0 ≤ gain X by exact zero_le_one.trans h.gp)
  unfold gain at he
  rw [← Real.rpow_add h.xp] at he
  exact h.high (h.c2.mul h.long.high h.xp) he (by push_cast;linarith [h.eps])

end Sizes

end
end
end Collisions.Marked

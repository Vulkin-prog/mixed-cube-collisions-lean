module

public import MixedCube.ChooseHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Verifying the simultaneous power margins -/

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

namespace Sizes
variable (h : Sizes X ε ξ M N Q)
include h

theorem margin : Margin Q N (X^ξ) (X^ε) (stretch X) (gain X) := by
  refine ⟨zero_lt_one.trans_le h.gp,?_,?_⟩
  · exact h.high ((((h.const (x:=2304) (by norm_num) (by norm_num)).mul ((h.pow ε).nat 10 h.xp) h.xp).mul (h.pow (13/10^5)) h.xp).mul ((h.pow (1/10^6)).nat 6 h.xp) h.xp) h.short.low (by push_cast;linarith [h.eps,h.tiny])
  rw [show (64:ℝ)*98304 = 6291456 by norm_num]
  exact h.high ((((((h.const (x:=6291456) (by norm_num) (by norm_num)).mul ((h.pow ε).nat 27 h.xp) h.xp).mul ((h.pow ξ).nat 10 h.xp) h.xp).mul ((h.pow (13/10^5)).nat 3 h.xp) h.xp).mul ((h.pow (1/10^6)).nat 12 h.xp) h.xp).mul (h.short.high.nat 3 h.xp) h.xp) h.moduli.low (by push_cast;linarith [h.eps,h.tiny])

theorem envelope_size : Cover X (envelope N (X^ξ)) (166/1000) :=
  ((h.c2.mul ((h.pow ξ).nat 2 h.xp) h.xp).mul h.short.high h.xp).weaken h.one (by push_cast;linarith [h.eps,h.tiny])

theorem ready (hd : SpectralRange X (X^ε)) :
    Ready X Q N (X^ξ) (X^ε) (stretch X) (gain X) (height X M Q) := by
  refine ⟨h.one,h.logs,hd,fun _ => h.tau_bound,h.wp,h.smallN,h.nX,h.qX,h.minQ,h.nbound,
    h.high (h.pow _) h.short.low (by norm_num),h.hp,h.margin,?_,?_⟩
  · exact h.high (h.envelope_size.nat 3 h.xp) h.moduli.low (by norm_num)
  exact ((h.pow (13/10^5) : Cover X (stretch X) (13/10^5)).mul
    (h.envelope_size.nat 4 h.xp) h.xp).weaken h.one (by norm_num : (13:ℝ)/10^5+166/1000*(4:ℕ) ≤ 4/5) |>.le

theorem room (hd : SpectralRange X (X^ε)) :
    Room X M N Q (X^ξ) (X^ε) (stretch X) (gain X) (shiftGain X)
      ⌊M/2⌋₊ ⌈2*M⌉₊ rounds (width M (X^ε)) (height X M Q) := by
  have hp := h.xp
  refine ⟨h.ready hd,h.shifts,h.gp,Real.rpow_pos_of_pos hp _,h.smallM,h.mX,
    ?_,?_,?_,?_,?_,h.nshort,h.nupper,h.nlower⟩
  · have hh := pow_le_pow_left₀ (by positivity) h.moduli.low 2
    rw [← Real.rpow_mul_natCast hp.le] at hh
    exact h.high (((((h.const (x:=256) (by norm_num) (by norm_num)).mul ((h.pow ε).nat 2 h.xp) h.xp).mul ((h.pow (13/10^5)).nat 2 h.xp) h.xp).mul h.short.high h.xp).mul ((h.pow (1/10^6)).nat 3 h.xp) h.xp) hh (by push_cast;linarith [h.eps,h.tiny])
  · unfold gain
    conv_rhs => rw [← Real.rpow_mul_natCast hp.le]
    exact h.high ((h.const (x:=780) (by norm_num) (by norm_num)).mul ((h.pow ξ).nat 14 h.xp) h.xp) le_rfl (by push_cast;linarith [h.eps,h.tiny])
  · unfold shiftGain rounds
    conv_rhs => rw [← Real.rpow_mul_natCast hp.le]
    exact h.high ((((h.const (x:=96) (by norm_num) (by norm_num)).mul ((h.pow ε).nat 2 h.xp) h.xp).mul (h.moduli.high.nat 2 h.xp) h.xp).mul (h.pow ξ) h.xp) le_rfl (by push_cast;linarith [h.eps,h.tiny])
  · exact h.high (((h.pow ε).nat 4 h.xp).mul (h.pow ξ) h.xp) h.moduli.low (by push_cast;linarith [h.eps,h.tiny])
  exact h.high ((((h.pow ε).nat 4 h.xp).mul ((h.pow ξ).nat 2 h.xp) h.xp).mul h.moduli.high h.xp) h.long.low (by push_cast;linarith [h.eps,h.tiny])
end Sizes

end
end
end Collisions.Marked

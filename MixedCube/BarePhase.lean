module

public import MixedCube.BandAbel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The common class and a Fourier band independent of the moduli -/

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

def modulus (r : ℕ × ℕ) := r.1.lcm r.2

def root (a : ℤ) (z : Quad) : ℕ :=
  if h : ∃ m, detect a z m ≠ 0 then h.choose else 0

def bare (a : ℤ) (z : Quad) (s : ℤ) :=
  FreeNumerator.e (modulus z.1) (s*root a z)

theorem root_works (h : detect a w₀ ≠ 0) : detect a w₀ (root a w₀) ≠ 0 := by
  have he : ∃ m, detect a w₀ m ≠ 0 := by
    by_contra ht
    push Not at ht
    exact h (funext ht)
  rw [root,dite_eq_left he]
  exact he.choose_spec

theorem mem_focus : w₀ ∈ focus a I N W ↔
    ((w₀.1.1 ∈ I ∧ w₀.1.2 ∈ I) ∧ (w₀.1.1.gcd w₀.1.2:ℝ) ≤ W) ∧
      clean N W w₀.2 ∧ detect a w₀ ≠ 0 := by
  simp only [focus,onGrid,mem_filter,mem_grid,clean,mem_product]
  tauto

theorem focus_sub : focus a I N W ⊆ grid I N :=
  fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).1

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.period (hz : w₀ ∈ focus a I N W) :
    0 < modulus w₀.1 ∧ Q^2/W ≤ modulus w₀.1 ∧ (modulus w₀.1:ℝ) ≤ 4*Q^2 := by
  obtain ⟨⟨⟨hq,hd⟩,hg⟩,_⟩ := mem_focus.mp hz
  have hl := Nat.lcm_pos (h.pos hq) (h.pos hd)
  have he : (w₀.1.1.gcd w₀.1.2:ℝ)*modulus w₀.1 = (w₀.1.1:ℝ)*w₀.1.2 := by
    unfold modulus
    exact_mod_cast Nat.gcd_mul_lcm ..
  have hp := h.qp
  refine ⟨hl,?_,?_⟩
  · rw [div_le_iff₀ h.wp,mul_comm _ W]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (by positivity))
    rw [he,sq]
    exact mul_le_mul (h.ql hq).le (h.ql hd).le hp.le (by positivity)
  have hh : (1:ℝ) ≤ w₀.1.1.gcd w₀.1.2 := by
    exact_mod_cast Nat.gcd_pos_of_pos_left w₀.1.2 (h.pos hq)
  refine (le_mul_of_one_le_left (by positivity) hh).trans ?_
  rw [he,show 4*Q^2 = (2*Q)*(2*Q) by ring]
  exact mul_le_mul ((mem_box hp.le).mp (h.sub hq)).2 ((mem_box hp.le).mp (h.sub hd)).2
    (by positivity) (by positivity)

theorem Dyad.solution (hz : w₀ ∈ focus a I N W) :
    detect a w₀ = rawTest (modulus w₀.1) (root a w₀) := by
  obtain ⟨⟨⟨hq,hd⟩,_⟩,_,hr⟩ := mem_focus.mp hz
  exact h.detect_line hq hd _ (root_works hr)

end
end
end Collisions.Marked

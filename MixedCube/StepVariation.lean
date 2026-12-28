module

public import MixedCube.Truncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Total variation of the discrete Fourier multiplier -/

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

structure Shape (M : ℝ) (t k j l : ℕ) : Prop where
  mp : 0 < M
  width : 0 < l
  beginAt : M/4 ≤ t
  startAt : (t:ℝ) + j*l ≤ M
  length : 2*M ≤ k
  long : (k:ℝ) ≤ 3*M

theorem phase_motion (x : ℝ) : ‖phase x - 1‖ ≤ 8*|x| := by
  rw [FreeNumerator.phase_ofReal,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_div,abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity),
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg x)]

theorem wave_motion (hp : 0 < q) (hs : |s-s'| ≤ 1) (m : ℕ) :
    ‖wave q s m - wave q s' m‖ ≤ 8*m/q := by
  let x := -(s:ℝ)/q
  let y := -(s':ℝ)/q
  have he : wave q s m - wave q s' m =
      (phase (m*(x-y)) - 1)*phase (m*y) := by
    rw [sub_mul,one_mul,← phase_add,← mul_add,sub_add_cancel]
    rfl
  rw [he,norm_mul,phase_norm,mul_one]
  refine (phase_motion _).trans ?_
  rw [abs_mul,Nat.abs_cast,show x-y = -((s:ℝ)-s') / q by unfold x y;ring,abs_div,abs_neg,
    Nat.abs_cast,← mul_div_assoc,← mul_div_assoc]
  have hc : |(s:ℝ)-s'| ≤ 1 := by exact_mod_cast hs
  gcongr
  exact mul_le_of_le_one_right (by positivity) hc

variable (h : Shape M t k j l)
include h

theorem Shape.support (f : Toss j l) (i : ℕ) (hi : i ∈ range k) :
    M/4 ≤ ((start t f+i:ℕ):ℝ) ∧ ((start t f+i:ℕ):ℝ) ≤ 4*M := by
  have hb : (t:ℝ) ≤ start t f ∧ (start t f:ℝ) ≤ (t:ℝ)+j*l := by exact_mod_cast start_bound f t
  rw [Nat.cast_add]
  have hh : (i:ℝ) < k := by exact_mod_cast mem_range.mp hi
  constructor <;> linarith [h.beginAt,h.startAt,h.long,Nat.cast_nonneg (α:=ℝ) i]

theorem Shape.plateau (f : Toss j l) : Plateau M (start t f) k := by
  intro i hi
  have hp := h.mp
  obtain ⟨hl,hu⟩ := (mem_box hp.le).mp hi
  have hb : (t:ℝ) ≤ start t f ∧ (start t f:ℝ) ≤ (t:ℝ)+j*l := by exact_mod_cast start_bound f t
  have he : (start t f:ℝ) ≤ i ∧ (i:ℝ) < (start t f:ℝ)+k := by
    constructor <;> linarith [h.beginAt,h.startAt,h.length]
  exact_mod_cast he

theorem Shape.step_bound (q : ℕ) (s : ℤ) :
    ‖step (smooth t k j l) q s‖ ≤ 3*M/q := by
  rw [step,norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he := over_blocks (s:=({0} : Finset ℕ)) (fun _ => wave q s)
    (b₀:=start t) (k:=k) (B:=1) (toss_nonempty h.width j)
    (fun _ _ _ _ => by simp [wave,tone_norm])
  rw [sum_singleton,mul_one] at he
  exact he.trans h.long

theorem Shape.step_diff (hp : 0 < q) (hs : |s-s'| ≤ 1) :
    ‖step (smooth t k j l) q s - step (smooth t k j l) q s'‖ ≤
      96*(M/q)^2 := by
  rw [step,step,← sub_div,← map_sub,norm_div,Complex.norm_natCast]
  have he := over_blocks (s:=({0} : Finset ℕ)) (fun _ => wave q s - wave q s')
    (b₀:=start t) (k:=k) (B:=8*(4*M)/q) (toss_nonempty h.width j)
    (fun f _ i hi => by
      rw [sum_singleton,Pi.sub_apply]
      exact (wave_motion hp hs _).trans (by gcongr;exact (h.support f i hi).2))
  rw [sum_singleton] at he
  have hm := h.mp
  refine le_trans (div_le_div_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_right h.long (by positivity))) (by positivity)) ?_
  exact le_of_eq (by ring)

end
end
end Collisions.Marked

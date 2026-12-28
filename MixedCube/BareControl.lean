module

public import MixedCube.BarePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The cost of Fourier inversion and a common cutoff -/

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

def fourier (P : Test) (a : ℤ) (I : Finset ℕ) (N W : ℝ) (c : Quad → ℂ) (n : ℕ) :=
  ∑ z ∈ focus a I N W, ∑ s ∈ band n, step P (modulus z.1) s * (c z * bare a z s)

def control (a : ℤ) (I : Finset ℕ) (N W : ℝ) (c : Quad → ℂ) (n : ℕ) (B : ℝ) :=
  PartialBound (focus a I N W) Prod.fst n (fun z s => c z * bare a z s) B

def depth (M W Q : ℝ) := M * W / Q^2

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.short_tail (hs : Shape M t k j l) (hn : 2*(n:ℝ) < Q^2/W)
    (hy : Y*(4*Q^2) ≤ l*(n:ℝ)) (hp : 0 < Y) (hz : w₀ ∈ focus a I N W) :
    ‖core (smooth t k j l) a w₀ - trunc (smooth t k j l) (modulus w₀.1) (root a w₀) n‖ ≤
      Y⁻¹^j * k := by
  obtain ⟨hl,hu,hv⟩ := h.period hz
  obtain ⟨⟨⟨hq,hd⟩,_⟩,_⟩ := mem_focus.mp hz
  have : NeZero (modulus w₀.1) := ⟨hl.ne'⟩
  have : NeZero (w₀.1.1*w₀.1.2) := ⟨(Nat.mul_pos (h.pos hq) (h.pos hd)).ne'⟩
  rw [core,h.solution hz]
  exact truncate (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
    (by exact_mod_cast hn.trans_le hu) hs.width
    ((mul_le_mul_of_nonneg_left hv hp.le).trans hy) hp

theorem Dyad.fourier_error (hs : Shape M t k j l) (hn : 2*(n:ℝ) < Q^2/W)
    (hy : Y*(4*Q^2) ≤ l*(n:ℝ)) (hp : 0 < Y)
    (hc : ∀ i ∈ grid I N, ‖c₀ i‖ ≤ A) (ha : 0 ≤ A) :
    ‖focused (smooth t k j l) a I N W c₀ - fourier (smooth t k j l) a I N W c₀ n‖ ≤
      A * ((2*Q)^2 * (2*N)^2 * (Y⁻¹^j * k)) := by
  let P := smooth t k j l
  have he : fourier P a I N W c₀ n = ∑ z ∈ focus a I N W,
      c₀ z * trunc P (modulus z.1) (root a z) n := by
    refine sum_congr rfl fun z _ => ?_
    rw [trunc,mul_sum]
    exact sum_congr rfl fun s _ => by rw [harmonic,bare];ring
  rw [focused,he,← sum_sub_distrib]
  simp only [← mul_sub]
  refine weighted_sum _ _ (fun i hi => hc _ (focus_sub hi)) ha
    ((sum_le_sum (fun _ hz => h.short_tail hs hn hy hp hz)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card focus_sub)).trans h.grid_card) (by positivity)

theorem Dyad.depth_le (hm : 0 ≤ M) (hz : w₀ ∈ focus a I N W) :
    M / modulus w₀.1 ≤ depth M W Q := by
  have hw := h.wp
  have hq := h.qp
  unfold depth
  rw [show M * W / Q^2 = M/(Q^2/W) by field_simp]
  exact div_le_div_of_nonneg_left hm (by positivity) (h.period hz).2.1

theorem Dyad.fourier_le (hs : Shape M t k j l) (hc : control a I N W c₀ n B) :
    ‖fourier (smooth t k j l) a I N W c₀ n‖ ≤
      (3 * depth M W Q + 2*n*(96 * depth M W Q ^ 2)) * B := by
  have hp := h.qp
  have hw := h.wp
  have hm := hs.mp
  have hd : 0 < depth M W Q := by unfold depth;positivity
  refine PartialBound.variation hc (fun r => step (smooth t k j l) (modulus r))
    (by positivity) (by positivity) ?_ ?_
  · intro z hz
    refine (hs.step_bound ..).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.depth_le hm.le hz) (by norm_num)
  intro z hz i
  unfold inc
  refine (hs.step_diff (h.period hz).1 (by simp)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h.depth_le hm.le hz) 2)
    (by norm_num)

theorem Dyad.by_fourier (hs : Shape M t k j l) (hn : 2*(n:ℝ) < Q^2/W)
    (hy : Y*(4*Q^2) ≤ l*(n:ℝ)) (hp : 0 < Y)
    (hc : ∀ i ∈ grid I N, ‖c₀ i‖ ≤ Z^2) (hb : control a I N W c₀ n B) :
    ‖focused (smooth t k j l) a I N W c₀‖ ≤
      (3 * depth M W Q + 2*n*(96 * depth M W Q ^ 2)) * B +
        Z^2 * ((2*Q)^2 * (2*N)^2 * (Y⁻¹^j * k)) := by
  have he := h.fourier_error hs hn hy hp hc (sq_nonneg Z)
  rw [norm_sub_rev] at he
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (h.fourier_le hs hb) he)

end
end
end Collisions.Marked

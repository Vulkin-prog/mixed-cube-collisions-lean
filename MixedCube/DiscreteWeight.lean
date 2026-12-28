module

public import MixedCube.BeforeFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Averaging discrete intervals with independent shifts -/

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

abbrev Toss (j l : ℕ) := Fin j → Fin l

def start (t : ℕ) (u : Toss j l) := t + ∑ i, (u i).val

def smooth (t k j l : ℕ) := blocks (univ : Finset (Toss j l)) (start t) k

theorem toss_count (j l : ℕ) : (univ : Finset (Toss j l)).card = l^j := by
  simp only [Toss,card_univ,Fintype.card_pi_const,Fintype.card_fin]

theorem toss_nonempty (hl : 0 < l) (j : ℕ) :
    (univ : Finset (Toss j l)).Nonempty :=
  ⟨fun _ => ⟨0,hl⟩,mem_univ _⟩

theorem start_bound (u : Toss j l) (t : ℕ) : t ≤ start t u ∧ start t u ≤ t+j*l := by
  refine ⟨Nat.le_add_right ..,Nat.add_le_add_left ?_ t⟩
  exact (sum_le_sum (g:=fun _ => l) fun i _ => (u i).isLt.le).trans_eq (by simp)

def tone (x : ℝ) (m : ℕ) := phase (m*x)

theorem tone_add (x : ℝ) (i j : ℕ) : tone x (i+j) = tone x i * tone x j := by
  simp only [tone,Nat.cast_add,add_mul,phase_add]

theorem tone_norm (x : ℝ) (i : ℕ) : ‖tone x i‖ = 1 := phase_norm _

theorem tone_sum {s : Finset κ} (f : κ → ℕ) (x : ℝ) :
    tone x (∑ i ∈ s, f i) = ∏ i ∈ s, tone x (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [tone,FreeNumerator.phase_zero]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,tone_add,ih]

theorem starting_sum (x : ℝ) (j l t : ℕ) :
    ∑ u : Toss j l, tone x (start t u) =
      tone x t * (block 0 l (tone x))^j := by
  simp only [start,tone_add,← mul_sum,tone_sum]
  have he := Fintype.prod_sum (κ:=fun _ : Fin j => Fin l)
    (fun (_ : Fin j) (i : Fin l) => tone x i.val)
  rw [← he,prod_const,card_univ,Fintype.card_fin,Fin.sum_univ_eq_sum_range (tone x),block_zero]

theorem smooth_tone (x : ℝ) (t k j l : ℕ) :
    smooth t k j l (tone x) =
      tone x t * (block 0 l (tone x) / l)^j * block 0 k (tone x) := by
  have he (u : Toss j l) :
      block (start t u) k (tone x) = tone x (start t u) * block 0 k (tone x) := by
    simp only [block_apply,zero_add,tone_add,← mul_sum]
  simp only [smooth,blocks_apply,toss_count,Nat.cast_pow,he,← sum_mul,starting_sum,
    div_eq_mul_inv]
  ring

theorem block_trivial (k : ℕ) (x : ℝ) : ‖block 0 k (tone x)‖ ≤ k := by
  rw [block_zero]
  exact (norm_sum_le ..).trans_eq (by simp [tone_norm])

theorem block_geometric (hx : |x| ≤ 1/2) (l : ℕ) :
    ‖block 0 l (tone x)‖ * |x| ≤ 1 := by
  have he : block 0 l (tone x) * (phase x-1) = phase x^l-1 := by
    simp only [block_zero,tone,phase_nat_mul,geom_sum_mul]
  have hb : ‖block 0 l (tone x)‖ * ‖phase x-1‖ ≤ 2 := by
    rw [← norm_mul,he]
    exact (norm_sub_le ..).trans_eq (by simp [norm_pow,phase_norm];norm_num)
  have hc : FreeNumerator.circ x = |x| := by
    simpa using FreeNumerator.circ_far x 0 (by simpa using hx)
  have hh := FreeNumerator.chord x
  rw [hc] at hh
  linarith only [hb,mul_le_mul_of_nonneg_left hh (norm_nonneg (block 0 l (tone x)))]

theorem smooth_decay (hl : 0 < l) (hx : |x| ≤ 1/2) (hy : Y ≤ l*|x|) (hp : 0 < Y) :
    ‖smooth t k j l (tone x)‖ ≤ Y⁻¹^j * k := by
  rw [smooth_tone,norm_mul,norm_mul,tone_norm,one_mul,norm_pow,norm_div,Complex.norm_natCast]
  refine mul_le_mul ?_ (block_trivial _ _) (norm_nonneg _) (by positivity)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← one_div,div_le_div_iff₀ (by positivity) hp,one_mul]
  refine (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (block_geometric hx l)

end
end
end Collisions.Marked

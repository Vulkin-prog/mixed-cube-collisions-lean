module

public import MixedCube.PairTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Linear dependence on the periodic mass after taking square roots -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {E T C A Q O α β γ : ℝ} {w : Point} {D₀ k₀ : ℤ} {b₁ b₂ : Frame p}
  {l : Fin 4 → Point} {G : Data d 4} {Ψ : Point → ℂ} {s : Finset (Frame p)}
    {t : Finset Point}

variable {I : Finset ι} {J₀ : Finset κ} {P : κ → κ → Prop}
    {m₀ : κ → ℝ} {f : κ → ι → ℂ} {g : ι → ℂ}

theorem mass_row [∀ i, DecidablePred (P i)] {i : κ} (hv : 0 ≤ V)
    (hm : ∀ i, 0 ≤ m₀ i)
    (hp : ((J₀.filter (P i)).card:ℝ) ≤ M)
    (ha : ∀ j ∈ J₀, ‖cross I f i j‖ ≤ I.card*m₀ i)
    (hb : ∀ j ∈ J₀, ¬ P i j → ‖cross I f i j‖ ≤ I.card*(m₀ i*m₀ j*V)) :
    ∑ j ∈ J₀, (cross I f i j).re ≤ I.card*m₀ i*(M + V*∑ j ∈ J₀, m₀ j) := by
  rw [← sum_filter_add_sum_filter_not J₀ (P i),mul_add]
  apply add_le_add
  · have hh := sum_le_sum (s := J₀.filter (P i)) (fun j hj =>
      (Complex.re_le_norm _).trans (ha j (mem_filter.mp hj).1))
    rw [sum_const,nsmul_eq_mul,mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg _) (hm _)))
  · refine (sum_le_sum (s := J₀.filter (fun j => ¬ P i j)) (fun j hj =>
      (Complex.re_le_norm _).trans (hb j (mem_filter.mp hj).1 (mem_filter.mp hj).2))).trans ?_
    have hi := hm i
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) ?_
    · intro j _ _
      have := hm j
      positivity
    · simp_rw [← mul_sum,← sum_mul,← mul_sum]
      exact le_of_eq (by ring)

theorem mass_inequality (hm : 0 ≤ M) (hu : 0 ≤ U) (hv : 0 < V) :
    U*(M+26*V^2*U) ≤ (M/V+6*V*U)^2 := by
  rw [add_sq,show 2*(M/V)*(6*V*U)=12*M*U by field_simp;ring]
  nlinarith only [sq_nonneg (M/V),mul_nonneg hm hu,sq_nonneg (V*U)]

theorem mass_cauchy [∀ i, DecidablePred (P i)] (hg : ∀ i, ‖g i‖ ≤ 1) (hm : ∀ i, 0 ≤ m₀ i)
    (hv : 0 < V) (hM : 0 ≤ M) (hp : ∀ i ∈ J₀, ((J₀.filter (P i)).card:ℝ) ≤ M)
    (ha : ∀ i ∈ J₀, ∀ j ∈ J₀, ‖cross I f i j‖ ≤ I.card*m₀ i)
    (hb : ∀ i ∈ J₀, ∀ j ∈ J₀, ¬ P i j → ‖cross I f i j‖ ≤ I.card*(m₀ i*m₀ j*(26*V^2))) :
    ‖∑ x ∈ I, g x * ∑ i ∈ J₀, f i x‖ ≤ I.card*(M/V+6*V*∑ i ∈ J₀, m₀ i) := by
  have ht := sum_nonneg (s := J₀) (fun i _ => hm i)
  apply le_of_sq_le_sq _ (by positivity)
  refine (square_mean_le I _ _ hg).trans ?_
  rw [cross_sum]
  have hh := sum_le_sum (s := J₀) fun i hi => mass_row (by positivity) hm (hp i hi)
    (ha i hi) (hb i hi)
  rw [← sum_mul,← mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
  rw [mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (mass_inequality hM ht hv) (sq_nonneg _))

end
end
end Collisions.Axes

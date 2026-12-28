module

public import MixedCube.GoodDyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Support and a positive main correlation for the chosen coefficients -/

namespace Collisions.ModelBound
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Shifts Mass Cube Rectangles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}

variable {γ σ u ρ : ℝ} [NeZero p] {G₁ G₂ : ZMod p → ℂ}

variable [NeZero q] [NeZero R] {χ : DirichletCharacter ℂ q}
    {v : ZMod q → ℂ} {τ₀ : ZMod R → ZMod p}

variable (h : Room p X U V γ)
include h

omit [NeZero p] in
theorem convolution_early (a b : ℤ → ℂ) : early (convolution p U V a b) := by
  intro x hx
  rw [cell_sum] at hx
  obtain ⟨z,hz,_⟩ := exists_ne_zero_of_sum_ne_zero hx
  have hp := zero_lt_one.trans_le h.first
  have hn := hp.trans_le h.order
  have ht := product_cell hp hn (by linarith [h.lo,h.prod,h.root_pos] : 4*(U*V) < p) hz
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hz).1
  have hc := mul_le_mul (mem_dyad.mp hi).2 (mem_dyad.mp hj).2
    (hn.trans (mem_dyad.mp hj).1).le (by positivity)
  have he : (z.1:ℝ)*z.2 = x.val := by exact_mod_cast ht.2.2
  exact_mod_cast (show 2*(x.val:ℝ) < p by linarith [h.lo,h.prod,h.root_pos])

omit [NeZero p] in
theorem val_product (hm : m ∈ dyad U) (hn : n ∈ dyad V) :
    m*n = (((m:ZMod p)*n).val:ℤ) := by
  have hp := zero_lt_one.trans_le h.first
  exact (Model.product_cell hp (hp.trans_le h.order) (by linarith [h.lo,h.prod,h.root_pos] :
    4*(U*V) < p) (u := (m,n)) (x := (m:ZMod p)*(n:ZMod p))
      (mem_filter.mpr ⟨mem_product.mpr ⟨hm,hn⟩,rfl⟩)).2.2

variable [Fact q.Prime]
omit [NeZero q]


theorem main_test (hm : 4 ≤ U) (χ : DirichletCharacter ℂ q) :
    1/128000 ≤ ‖Peaks.test (observed p (fun t => χ t))
      (convolution p U V (multiplicative χ) (multiplicative χ))‖ := by
  have he : Peaks.test (observed p (fun t => χ t)) (convolution p U V (multiplicative χ) (multiplicative χ)) =
      (↑(∑ m ∈ dyad U, good q m) * ↑(∑ n ∈ dyad V, good q n) : ℂ)/p := by
    rw [Peaks.test,Fintype.expect_eq_sum_div_card,ZMod.card,conv_test,Complex.ofReal_sum,
      Complex.ofReal_sum,sum_mul]
    refine congrArg (· / (p:ℂ)) (sum_congr rfl fun m h₁ => ?_)
    rw [mul_sum]
    refine sum_congr rfl fun n h₂ => ?_
    have hx : (((m:ZMod p)*n).val:ZMod q) = (m:ZMod q)*n := by
      rw [← Int.cast_natCast,← val_product h h₁ h₂,Int.cast_mul]
    rw [observed,hx,map_mul,← good_product χ,← good_product χ]
    ring
  have hp := NeZero.pos p
  have hv := hm.trans h.order
  have h₁ := good_mass (q := q) hm
  have h₂ := good_mass (q := q) hv
  rw [he,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ ∑ m ∈ dyad U, good q m),
    Real.norm_of_nonneg (by linarith : 0 ≤ ∑ n ∈ dyad V, good q n),
    le_div_iff₀ (by positivity)]
  exact le_trans (by linarith [h.prod,h.hi])
    (mul_le_mul h₁ h₂ (by linarith) (by linarith))

end
end
end Collisions.ModelBound

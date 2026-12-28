module

public import MixedCube.AuxiliaryFourier
public import MixedCube.CountingTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Parseval uniformly for every prefix of the product sequence -/

namespace Collisions.Arc
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model FourierModel Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate FourierTransform SchwartzMap Topology

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : RationalPoint}
    {Y : Series ι} {P : ℕ → ℂ} {t u v y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)}


theorem partial_circle [NeZero p] (hu : 0 < U) (hv : 0 < V) (hp : 4*(U*V) < p)
    (a b : ℤ → ℂ) (w : ℕ) (ξ : ℝ) :
    circle (fun x : ZMod p => if x.val ≤ w then convolution p U V a b x else 0) ξ =
      partialFourier (input U V a b) ξ w := by
  let W₀ (x : ZMod p) := if x.val ≤ w then additive (-ξ*x.val) else 0
  have he : circle (fun x : ZMod p => if x.val ≤ w then convolution p U V a b x else 0) ξ =
      ∑ x, convolution p U V a b x * W₀ x := by simp only [circle,W₀,ite_mul,mul_ite,
        mul_zero,zero_mul]
  rw [he,conv_test,partialFourier,input]
  simp only [sum_product]
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  have h : (m,n) ∈ Model.cell U V ((m:ZMod p)*(n:ZMod p)) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hm,hn⟩,rfl⟩
  obtain ⟨ha,hb,hx⟩ := Model.product_cell hu hv hp h
  have he' : ((m:ZMod p)*(n:ZMod p)).val = m.toNat*n.toNat := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb.le,hx]
  simp only [W₀,he',mul_ite,mul_zero]

theorem circle_size [NeZero p] (F : ZMod p → ℂ) :
    two univ (fun x : ZMod p => ‖circle F (frac x)‖) = p * two univ (fun x => ‖ft F x‖) := by
  have := NeZero.pos p
  rw [← two_const (by positivity)]
  congr 1
  funext x
  rw [cycle_sample,norm_div,Complex.norm_natCast,mul_div_cancel₀ _ (by positivity)]

theorem prefix_norm [NeZero p] (hu : 0 < U) (hv : 0 < V) (hp : 4*(U*V) < p)
    (ht : 0 ≤ T) (hc : ∀ x, ‖convolution p U V a b x‖ ≤ T) (w : ℕ) :
    two univ (fun x : ZMod p => ‖partialFourier (input U V a b) (frac x) w‖) ≤ p*T := by
  simp_rw [← partial_circle hu hv hp a b w]
  rw [circle_size]
  refine mul_le_mul_of_nonneg_left (two_bound ht ?_) (by positivity)
  rw [parseval]
  refine le_trans (expect_le_expect (g := fun _ => T^2) (fun x _ => ?_))
    (Fintype.expect_const _).le
  apply pow_le_pow_left₀ (norm_nonneg _)
  split
  · exact hc x
  · rwa [norm_zero]

end
end
end Collisions.Arc

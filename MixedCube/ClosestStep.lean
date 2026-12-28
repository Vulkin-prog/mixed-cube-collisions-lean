module

public import MixedCube.Capture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The smallest cell gap controls its diameter in units of that gap -/

namespace Collisions.Arc
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model FourierModel Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate FourierTransform SchwartzMap Topology

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : RationalPoint}
    {Y : Series ι} {P : ℕ → ℂ} {t u v y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)}


theorem closest_step (h : Avoid (U*V) D ξ) (hu : 0 < U) (huv : U ≤ V)
    (hl : 4*V ≤ L) (hm : |(m:ℝ)| ≤ U) (hn : |(n:ℝ)| ≤ U)
    (hm' : m ≠ 0) (hmD : |(m:ℝ)| < D)
    (ha : Near (m*ξ) (1/L)) (hb : Near (n*ξ) (1/L)) :
    |(n:ℝ)| ≤ |(m:ℝ)| * (U/D) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hv := hu.trans_le huv
  have hd := (abs_nonneg _).trans_lt hmD
  have he := common_rational (by linarith : 0 < L) (by linarith : 4*U ≤ L) hm hn ha hb
  have he' : (a:ℝ)*n = b*m := by exact_mod_cast he
  have hw : (n:ℝ)*(m*ξ-a) = m*(n*ξ-b) := by linarith
  have ht := mul_le_mul_of_nonneg_left (h.gap hm' hmD a).le (abs_nonneg (n:ℝ))
  rw [← abs_mul,hw,abs_mul] at ht
  have hh := ht.trans (mul_le_mul_of_nonneg_left
    (hb.trans (one_div_le_one_div_of_le hv (by linarith))) (abs_nonneg _))
  field_simp at hh ⊢
  linarith

theorem closest_pair (I : Finset ℕ) (D : ℝ)
    (h : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ |(i:ℝ)-j| < D) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ |(i:ℝ)-j| < D ∧
      ∀ a ∈ I, ∀ b ∈ I, a ≠ b → |(i:ℝ)-j| ≤ |(a:ℝ)-b| := by
  let S := (I ×ˢ I).filter fun z => z.1 ≠ z.2
  obtain ⟨i,hi,j,hj,he,hu⟩ := h
  have hs : (i,j) ∈ S := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,he⟩
  obtain ⟨z,hz,hmin⟩ := S.exists_min_image (fun z => |(z.1:ℝ)-z.2|) ⟨_,hs⟩
  obtain ⟨hh,hz⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp hh
  exact ⟨_,ha,_,hb,hz,(hmin _ hs).trans_lt hu,fun u ha v hb he =>
    hmin (u,v) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,he⟩)⟩

end
end
end Collisions.Arc

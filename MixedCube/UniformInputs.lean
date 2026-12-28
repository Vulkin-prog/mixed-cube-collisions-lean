module

public import MixedCube.UniformAuxiliary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Smooth windows with the plateaux and support of the article -/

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


/-- The window hypotheses suffice also if the supports meet the endpoints. -/
structure Windows (W Ψ : ℝ → ℂ) : Prop extends Tests W Ψ where
  flat : Arc.plateau W
  smooth_all : ContDiff ℝ (⊤ : ℕ∞) Ψ

def beta (γ : ℝ) := min γ (1/6)

structure Ranges (p : ℕ) (X B U V : ℝ) (a b : ℤ → ℂ) : Prop where
  size : 1 ≤ B
  sixth : B^6 ≤ X
  short : B ≤ U
  order : U ≤ V
  prod : U*V = X
  lo : 4000*X ≤ p
  hi : (p:ℝ) ≤ 8000*X
  left : ∀ i ∈ dyad U, ‖a i‖ ≤ 1
  right : ∀ j ∈ dyad V, ‖b j‖ ≤ 1

theorem aux_range (hx : 1 ≤ X) {γ : ℝ} (hg : 0 < γ) (hu : X^γ ≤ U) :
    1 ≤ X^(beta γ) ∧ (X^(beta γ))^6 ≤ X ∧ X^(beta γ) ≤ U := by
  refine ⟨Real.one_le_rpow hx (le_min hg.le (by norm_num)),?_,
    (Real.rpow_le_rpow_of_exponent_le hx (min_le_left ..)).trans hu⟩
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx)]
  exact (Real.rpow_le_rpow_of_exponent_le hx (show _ ≤ (1:ℝ) by
    norm_num
    unfold beta
    linarith [min_le_right γ (1/6:ℝ)])).trans_eq (Real.rpow_one X)

theorem Ranges.room (h : Ranges p X B U V a b) (hx : 40000 ≤ X) : 200*B ≤ X := by
  apply le_of_sq_le_sq _ (by linarith)
  rw [mul_pow]
  exact (mul_le_mul (by linarith : (200:ℝ)^2 ≤ X)
    ((pow_le_pow_right₀ h.size (by decide : 2 ≤ 6)).trans h.sixth) (sq_nonneg _) (by linarith))
    |>.trans_eq (sq X).symm

theorem Ranges.setup (h : Ranges p X B U V a b) (hx : 40000 ≤ X) (hw : WindowTest w₀)
    (hP : plateau w₀) (hc : Cutoff Ψ A) (hf : ∀ t ∈ Set.Icc (1:ℝ) 4, Ψ t = 1)
    (hd : Decay (𝓕 w₀) C) :
    Region p X B U V A C a b w₀ Ψ := by
  have hb := zero_lt_one.trans_le h.size
  have hu := (Nat.floor_le hb.le).trans h.short
  refine ⟨⟨Nat.floor_pos.mpr h.size,h.prod,hu,hu.trans h.order,h.lo,zero_le_one,
    h.left,h.right⟩,h.order,h.short,h.size,h.room hx,h.sixth,hw,hP,?_,hc.positive,hd.positive⟩
  intro k hk
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
  have ht : (1:ℝ) ≤ k := by exact_mod_cast h₁
  have hk' := zero_lt_one.trans_le ht
  have hkB := (Nat.le_floor_iff hb.le).mp h₂
  refine ⟨by linarith,?_,?_,hc,hf,hd⟩
  · rw [length,one_le_div hk'];linarith
  · rw [length,div_lt_iff₀ hk']
    linarith [h.room hx,le_mul_of_one_le_right (show 0 ≤ X by linarith) ht]

end
end
end Collisions.Arc

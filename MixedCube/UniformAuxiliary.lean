module

public import MixedCube.AuxiliaryTwo
public import MixedCube.MixedEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Finite uniformity estimate at every admissible scale -/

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


theorem scale_two [NeZero p] (hb : 0 < B) (hf : ∀ x, ‖ft F x‖ ≤ L/√B)
    (hc : two univ (fun x => ‖ft F x‖) ≤ L*T)
    (hl : 1 ≤ L) (ht : 1 ≤ T) : gowersNorm 2 F ≤ L*T/B^(1/4:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  refine (spectral_two hf hc).trans ?_
  have he : (B^(1/4:ℝ))^4 = B := by rw [← Real.rpow_mul_natCast hb.le];norm_num
  rw [div_pow L,Real.sq_sqrt hb.le,div_pow,he]
  have := zero_lt_one.trans_le hl
  have := zero_lt_one.trans_le ht
  field_simp
  nlinarith

theorem finite_two [NeZero p] (h : Region p X B U V A C a b w₀ Ψ)
    (hs : Cube.Setup U V T p) :
    gowersNorm 2 (convolution p U V a b-auxiliary p X B U V a b w₀ Ψ) ≤
      fee A C*T/B^(1/4:ℝ) := by
  have hl : Peaks.harmonicMass ⌊B⌋₊ ≤ T := by
    refine (Peaks.harmonic_upper _).trans (le_trans ?_ hs.log)
    have hh := Nat.floor_pos.mpr h.pos
    have hu := (Nat.floor_le (zero_le_one.trans h.pos)).trans h.size
    exact add_le_add le_rfl (Real.log_le_log (by positivity) (hu.trans
      (by linarith [hs.lo,hs.mx,hs.b.scale])))
  have hc (x) : ‖convolution p U V a b x‖ ≤ T := by
    have he := Model.convolution_le hs.mp hs.np (by linarith [hs.lo,hs.b.scale] : 4*(U*V) < p)
      zero_le_one h.data.first h.data.second x
    rw [one_pow,mul_one] at he
    exact he.trans (hs.b.tau _ ((Nat.cast_le.mpr x.val_lt.le).trans hs.powers))
  have he := fee_one h.left h.right
  exact scale_two (zero_lt_one.trans_le h.pos)
    (fun x => (h.transform x).trans (div_le_div_of_nonneg_right he.2 (by positivity)))
    (h.second hs.b.one hl hc) (he.1.trans he.2) hs.b.one

end
end
end Collisions.Arc

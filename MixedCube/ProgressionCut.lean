module

public import MixedCube.ControlledRaw
public import BilinearSampling.ArcSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A logarithmic price for restricting a cyclic function to multiples in a prefix -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {F₀ : ZMod p₀ → ℂ} {d₀ e₀ k₀ : ℕ}

theorem prefix_count [NeZero p₀] (hl : k₀ < p₀) (x : ZMod p₀) :
    Sampling.Arc.count 0 (k₀+1) x = if x.val ≤ k₀ then 1 else 0 := by
  rw [Sampling.Arc.count]
  simp only [zero_add]
  have hi (j : ℕ) (hj : j ∈ range (k₀+1)) (h : (j:ZMod p₀) = x) : j = x.val :=
    (ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hl)).symm.trans (congrArg ZMod.val h)
  split
  next h =>
    rw [sum_eq_single_of_mem x.val (mem_range.mpr (by omega))]
    · simp
    · exact fun j hj he => ite_eq_right (fun hh => he (hi j hj hh))
  next h =>
    exact sum_eq_zero fun j hj => ite_eq_right fun hh => h (by
      have := hi j hj hh
      have := mem_range.mp hj
      omega)

theorem multiple_prefix [Fact p₀.Prime] (hd : 0 < d₀) (hl : k₀ < p₀) :
    ∃ (r : ZMod p₀) (l : ℕ), l ≤ p₀ ∧ ∀ x : ZMod p₀,
      (if x.val ≤ k₀ ∧ d₀ ∣ x.val then (1:ℂ) else 0) =
        Sampling.Arc.count 0 l (r*x) := by
  by_cases hs : k₀ < d₀
  · refine ⟨1,1,by omega,fun x => ?_⟩
    rw [one_mul,prefix_count (by omega : 0 < p₀)]
    congr 1
    ext
    exact ⟨fun h => by
      by_cases hx : x.val = 0
      · omega
      have := Nat.le_of_dvd (by omega : 0 < x.val) h.2
      omega, fun h => ⟨by omega,by rw [show x.val = 0 by omega];simp⟩⟩
  have hn : (d₀:ZMod p₀) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hs (hl.trans_le (Nat.le_of_dvd hd h))
  have hv := (Nat.div_le_self k₀ d₀).trans_lt hl
  refine ⟨(d₀:ZMod p₀)⁻¹,k₀/d₀+1,hv,fun x => ?_⟩
  rw [prefix_count hv]
  have he : x.val ≤ k₀ ∧ d₀ ∣ x.val ↔ ((d₀:ZMod p₀)⁻¹*x).val ≤ k₀/d₀ := by
    constructor
    · rintro ⟨h,h'⟩
      have he : (d₀:ZMod p₀)⁻¹*x = ↑(x.val/d₀) := by
        apply (mul_left_cancel₀ hn)
        rw [mul_inv_cancel_left₀ hn,← Nat.cast_mul,Nat.mul_div_cancel' h',ZMod.natCast_zmod_val]
      rw [he,ZMod.val_natCast_of_lt ((Nat.div_le_self _ _).trans_lt (x.val_lt))]
      exact Nat.div_le_div_right h
    · intro h
      have hm := (Nat.le_div_iff_mul_le hd).mp h
      have ht := ZMod.val_natCast_of_lt (hm.trans_lt hl)
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm,mul_inv_cancel_left₀ hn] at ht
      rw [ht]
      exact ⟨hm,dvd_mul_left ..⟩
  simp only [he]

theorem prefix_norm [Fact p₀.Prime] (hd : 0 < d₀) (hl : k₀ < p₀) (F : ZMod p₀ → ℂ) :
    gowersNorm 3 (fun x => (if x.val ≤ k₀ ∧ d₀ ∣ x.val then (1:ℂ) else 0) * F x) ≤
      Sampling.Arc.fee p₀ * gowersNorm 3 F := by
  obtain ⟨r,l,h₀,he⟩ := multiple_prefix hd hl
  let V (t x : ZMod p₀) := Sampling.Arc.coef 0 l t * (Sampling.Arc.mode (t*r) x * F x)
  have he' : (fun x => (if x.val ≤ k₀ ∧ d₀ ∣ x.val then (1:ℂ) else 0) * F x) =
      fun x => ∑ t, V t x := by
    funext x
    rw [he,Sampling.Arc.inversion,sum_mul]
    simp only [V,Sampling.Arc.mode,mul_assoc]
  rw [he']
  refine (gowersNorm_sum 2 V).trans ?_
  have hi (t : ZMod p₀) : gowersNorm 3 (V t) =
      ‖Sampling.Arc.coef 0 l t‖ * gowersNorm 3 F := by
    unfold V
    rw [gowersNorm_const_mul 2,gowersNorm_mul_character 1 (Sampling.Arc.mode (t*r)) F
      (Sampling.Arc.mode_add (t*r)) (Sampling.Arc.mode_norm (t*r))]
  simp_rw [hi]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (Sampling.Arc.mass 0 h₀) (gowersNorm_nonneg 2 _)

end
end
end Collisions.Bilinear

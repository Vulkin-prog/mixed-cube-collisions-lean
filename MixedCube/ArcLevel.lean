module

public import MixedCube.Spacing
public import KloostermanComplements.ConvolutionApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A denominator-sensitive alternative for one real frequency -/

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


def Avoid (X D ξ : ℝ) :=
  ∀ k : ℕ, 0 < k → (k:ℝ) < D → ¬ Near (k*ξ) (D/X)

def captured (X B ξ : ℝ) (s : RationalPoint) :=
  Near (ξ-rationalPoint s) (B/(s.1*X))

theorem levels (hx : 0 < X) (h : ¬Avoid X B ξ) :
    ∃ s ∈ fractions ⌊B⌋₊, (s.1:ℝ) < B ∧ captured X B ξ s := by
  unfold Avoid at h
  push Not at h
  obtain ⟨k,hk,hB,n,hn⟩ := h
  have hb : 0 < B := lt_trans (by positivity) hB
  obtain ⟨s,hs,hh⟩ := fraction_exists (mem_Icc.mpr ⟨hk,le_rfl⟩ : k ∈ Icc 1 k) n
  obtain ⟨hd,ha⟩ := mem_fractions.mp hs
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  have hl : (s.1:ℝ) < B := (Nat.cast_le.mpr h₂).trans_lt hB
  refine ⟨s,mem_fractions.mpr ⟨mem_Icc.mpr ⟨h₁,Nat.le_floor hl.le⟩,ha⟩,hl,?_⟩
  have he : |ξ-(n:ℝ)/k| ≤ B/(s.1*X) := by
    rw [← mul_div_cancel_left₀ ξ (by positivity : (k:ℝ) ≠ 0),← sub_div,abs_div,
      abs_of_pos (by positivity : (0:ℝ) < k)]
    exact (div_le_div_of_nonneg_right hn (by positivity)).trans (by
      have : 0 < s.1 := h₁
      field_simp
      exact_mod_cast h₂)
  simpa only [captured,sub_sub_sub_cancel_right,add_zero] using (Near.abs he).sub hh

theorem Avoid.neg (h : Avoid X D ξ) : Avoid X D (-ξ) := by
  intro k hk hu he
  rw [mul_neg] at he
  exact h k hk hu (by simpa using he.neg)

end
end
end Collisions.Arc

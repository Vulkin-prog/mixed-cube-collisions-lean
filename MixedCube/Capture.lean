module

public import MixedCube.ArcLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The unique relevant rational and the gap to smaller denominators -/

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


theorem captured.close (hb : 1 ≤ B) (hx : 4*B^3 ≤ X)
    (hs : s ∈ fractions ⌊B⌋₊) (hc : captured X B ξ s) :
    Near (ξ-rationalPoint s) (arcRadius ⌊B⌋₊) := by
  have ht := (mem_Icc.mp (mem_fractions.mp hs).1).1
  have hp : (0:ℝ) < ⌊B⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hb
  have hb' := zero_lt_one.trans_le hb
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hk : (1:ℝ) ≤ s.1 := by exact_mod_cast ht
  apply Near.mono hc
  rw [arcRadius,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ B*(4*B^2) := by gcongr; exact Nat.floor_le hb'.le
    _ = 4*B^3 := by ring
    _ ≤ _ := hx.trans (le_mul_of_one_le_left hx'.le hk)

theorem captured.avoid (hb : 1 ≤ B) (hx : 4*B^3 ≤ X)
    (hs : s ∈ fractions ⌊B⌋₊) (hc : captured X B ξ s) : Avoid X s.1 ξ := by
  have hb' := zero_lt_one.trans_le hb
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hu : (s.1:ℝ) ≤ B :=
    (Nat.le_floor_iff hb'.le).mp (mem_Icc.mp (mem_fractions.mp hs).1).2
  by_contra hn
  obtain ⟨v,hv,hl,he⟩ := levels hx' hn
  have hv' : v ∈ fractions ⌊B⌋₊ := by
    obtain ⟨hd,h⟩ := mem_fractions.mp hv
    exact mem_fractions.mpr ⟨mem_Icc.mpr
      ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans (Nat.floor_mono hu)⟩,h⟩
  have he' : captured X B ξ v :=
    Near.mono he (div_le_div_of_nonneg_right hu (by positivity))
  obtain rfl := single_central hs hv' (hc.close hb hx hs) (he'.close hb hx hv')
  exact lt_irrefl _ hl

theorem Avoid.gap (h : Avoid X D ξ) (hm : m ≠ 0) (hl : |(m:ℝ)| < D) (a : ℤ) :
    D/X < |(m:ℝ)*ξ-a| := by
  have he : (m.natAbs:ℝ) = |(m:ℝ)| := by
    rw [← Int.cast_natCast m.natAbs,Int.natCast_natAbs,Int.cast_abs]
  have hu := h _ (Int.natAbs_pos.mpr hm) (he.trans_lt hl)
  rw [he] at hu
  by_cases hh : 0 ≤ (m:ℝ)
  · rw [abs_of_nonneg hh] at hu
    exact lt_of_not_ge (fun h => hu ⟨_,h⟩)
  rw [abs_of_neg (not_le.mp hh),neg_mul] at hu
  exact lt_of_not_ge (fun h => hu ⟨-a,by rw [Int.cast_neg,neg_sub_neg,abs_sub_comm];exact h⟩)

end
end
end Collisions.Arc

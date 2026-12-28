module

public import MixedCube.GaussComponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The sharp primitive saving for the entire imprimitive profile -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass Peaks Shifts LocalCube
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {χ : DirichletCharacter ℂ d} {V₀ : ZMod q → ℂ} {χ₀ : Frequency} {s : Band}

variable [NeZero q]


theorem scale_eighth (c : ℂ) (V : ZMod q → ℂ) :
    gowersNorm 3 (fun x => c*V x)^8 = ‖c‖^8 * gowersNorm 3 V^8 := by
  rw [gowersNorm_const_mul,mul_pow]

theorem piece_cube (h : levelOf s ∣ q) (hr : 0 < s.1) (i : Slots s)
    (hd : (s.2.modulus.divisors.card:ℝ) ≤ D) :
    gowersNorm 3 (scaledPiece h i)^8 ≤ 4*D^3/s.2.modulus := by
  let _ := s.2.positive
  let _ : NeZero i.val := ⟨(slot_pos i).ne'⟩
  have hh := (Nat.cast_nonneg _).trans hd
  unfold scaledPiece
  rw [scale_eighth,Separate.period_cube]
  refine (mul_le_mul_of_nonneg_left (sharp_mask s.2.primitive hd) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (slot_factor hr i)

theorem sum_eighth [Fintype ι] [Nonempty ι] (F : ι → ZMod q → ℂ)
    (he : ∀ i, gowersNorm 3 (F i)^8 ≤ A) :
    gowersNorm 3 (fun x => ∑ i, F i x)^8 ≤ (Fintype.card ι:ℝ)^8 * A := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => gowersNorm 3 (F j)) univ_nonempty
  have hu := (gowersNorm_sum 2 F).trans (sum_le_sum hi)
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  refine (pow_le_pow_left₀ (gowersNorm_nonneg 2 _) hu _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (he i) (by positivity)

theorem profile_cube [NeZero (levelOf s)] (h : levelOf s ∣ q) (hr : 0 < s.1)
    (hr' : (s.1.divisors.card:ℝ) ≤ D) (hd : (s.2.modulus.divisors.card:ℝ) ≤ D) :
    gowersNorm 3 (periodicProfile h)^8 ≤ 4*D^11/s.2.modulus := by
  let _ : Nonempty (Slots s) := ⟨⟨1,Nat.one_mem_divisors.mpr hr.ne'⟩⟩
  have hh := (Nat.cast_nonneg _).trans hd
  rw [periodic_decomposition h hr]
  refine (sum_eighth _ (fun i => piece_cube h hr i hd)).trans ?_
  rw [Fintype.card_coe]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr' 8)
    (by positivity : 0 ≤ 4*D^3/s.2.modulus)).trans_eq (by ring)

end
end
end Collisions.Separate

module

public import MixedCube.GraphCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Recovering the two rows from a witnessed collision -/

namespace Collisions.Cube
open Finset Complements Rows Amplification Sampling.Cubes Spectrum Products Insertion
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}
  {m n i j k v r s : ℤ} {S : Finset ℤ}

variable {p : ℕ} [NeZero p] {h y l t x : ZMod p} {F G : ZMod p → ℂ}
  {H : Finset (ZMod p)} {ξ : ZMod p → ZMod p}


abbrev Meeting (p : ℕ) := Σ _ : ℤ, Σ _ : ZMod p, ℤ × ℤ

def meetings (M N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) : Finset (Meeting p) :=
  ((Plane.axis N).erase 0).sigma fun v => univ.sigma (twins M H ξ v)

def both (z : Meeting p) := (locate z.2.1 z.1 z.2.2.1,locate z.2.1 z.1 z.2.2.2)
def witnessValue (z : Meeting p) := (z.2.2.1-z.2.2.2)*z.1

def sameRows (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :=
  (H ×ˢ H).filter fun z => ξ z.2 = ξ z.1

theorem same_frac (hh : Pairs.Same (frac x) (frac y)) : x = y := by
  have he : (p:ℤ) ∣ ((x.val:ℤ)-y.val) := by
    apply (Pairs.int_iff (NeZero.pos p) _).mp
    unfold Pairs.Same frac at hh
    rwa [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_div]
  simpa only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_zero] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he

theorem rows_bound (hs : Sparse H ξ V) :
    ((sameRows H ξ).card:ℝ) ≤ p*V := by
  have hv : 0 ≤ V := (Nat.cast_nonneg _).trans (hs 0)
  refine le_trans (fibre_sum (t := H) Prod.fst (fun _ hz =>
    (mem_product.mp (mem_filter.mp hz).1).1) (C := V) ?_) ?_
  · intro x _
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn Prod.snd ?_ ?_)) (hs (ξ x))
    · intro z hz
      obtain ⟨hl,hr⟩ := mem_filter.mp hz
      obtain ⟨ht,hh⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨(mem_product.mp ht).2,hh.trans (congrArg ξ hr)⟩
    · intro z hz w hw he
      exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he
  · have := card_le_univ H
    rw [ZMod.card] at this
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hv

variable {z w : Meeting p} {d : ZMod p × ZMod p}


theorem meeting_data (hz : z ∈ meetings M N H ξ) :
    both z ∈ sameRows H ξ ∧ z.1 ≠ 0 ∧ z.2.2.1 ∈ Plane.axis (4*M) ∧
      witnessValue z ≠ 0 ∧ |(witnessValue z:ℝ)| ≤ 8*M*N := by
  obtain ⟨hv,hy⟩ := mem_sigma.mp hz
  obtain ⟨hn,hv⟩ := mem_erase.mp hv
  obtain ⟨hl,hne⟩ := mem_filter.mp (mem_sigma.mp hy).2
  obtain ⟨he,hf⟩ := mem_filter.mp hl
  obtain ⟨ha,hb⟩ := mem_product.mp he
  obtain ⟨hs,ha⟩ := mem_filter.mp ha
  obtain ⟨ht,hb⟩ := mem_filter.mp hb
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,(same_frac hf).symm⟩,hn,hs,
    mul_ne_zero (sub_ne_zero.mpr hne) hn,?_⟩
  rw [witnessValue,Int.cast_mul,Int.cast_sub,abs_mul]
  have hw := Plane.mem_axis.mp hs
  have hu := Plane.mem_axis.mp ht
  exact mul_le_mul ((abs_sub ..).trans (by linarith)) (Plane.mem_axis.mp hv)
    (abs_nonneg _) (by linarith [abs_nonneg (z.2.2.1:ℝ)])

end
end
end Collisions.Cube

module

public import MixedCube.MeetingValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exact multiplicity control for ordered pairs of rows -/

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

variable {z w : Meeting p} {d : ZMod p × ZMod p}


theorem per_pair (h : Graph.Scale M N R T) (hp : 16*M*N < p)
    (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (d : ZMod p × ZMod p) :
    (((meetings M N H ξ).filter (fun z => both z = d)).card:ℝ) ≤ 24*M*T := by
  let S := (meetings M N H ξ).filter fun z => both z = d
  have ht := h.tp
  have hm := h.mp
  by_cases hh : S.Nonempty
  · obtain ⟨z,hz⟩ := hh
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    let L := FreeNumerator.signs (witnessValue z) ×ˢ Plane.axis (4*M)
    have hc : S.card ≤ L.card := by
      refine card_le_card_of_injOn (fun w : Meeting p => (w.1,w.2.2.1)) ?_ ?_
      · intro w hw
        obtain ⟨hw,hh⟩ := mem_filter.mp hw
        refine mem_product.mpr ⟨(FreeNumerator.mem_signs (meeting_data hz).2.2.2.1).mpr ?_,
          (meeting_data hw).2.2.1⟩
        rw [value_unique hp hz hw (he.trans hh.symm)]
        exact dvd_mul_left _ _
      · intro u hu w hw hg
        have hh := (mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm
        exact meeting_unique (meeting_data (mem_filter.mp hu).1).2.1 hh
          (value_unique hp (mem_filter.mp hu).1 (mem_filter.mp hw).1 hh)
          (congrArg Prod.fst hg) (congrArg Prod.snd hg)
    unfold L at hc
    rw [card_product] at hc
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_mul]
    exact (mul_le_mul (value_divisors h hz) (Graph.Geometry.axis_bound h.m1)
      (by positivity) (by positivity)).trans_eq (by ring)
  · change (S.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
    positivity

theorem meeting_cost (h : Graph.Scale M N R T) (hp : 16*M*N < p)
    (hs : Sparse H ξ V) :
    ∑ v ∈ (Plane.axis N).erase 0, ∑ y, ((twins M H ξ v y).card:ℝ) ≤ p*V*(24*M*T) := by
  have hc : ((meetings M N H ξ).card:ℝ) ≤ (sameRows H ξ).card*(24*M*T) :=
    fibre_sum both (fun _ hz => (meeting_data hz).1) (fun d _ => per_pair h hp H ξ d)
  simp only [meetings,card_sigma,Nat.cast_sum] at hc
  have := h.mp
  have := h.tp
  exact hc.trans (mul_le_mul_of_nonneg_right (rows_bound hs) (by positivity))

end
end
end Collisions.Cube

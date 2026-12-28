module

public import MixedCube.WitnessGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Summing graph sizes over translated origins -/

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


theorem graph_total (hm : 2 ≤ M) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p)
    (N c : ℝ) (v : ℤ) :
    M/2 * (crowded M N H ξ v c).card ≤ ∑ y, ((graph M N H ξ v c y).card:ℝ) := by
  let L := dyad M ×ˢ crowded M N H ξ v c
  let U := (univ : Finset (ZMod p)).sigma (graph M N H ξ v c)
  let f (z : ℤ × ℤ × ZMod p) : Σ _ : ZMod p, Graph.Edge :=
    ⟨z.2.2-(z.1:ZMod p)*v,z.1,z.1+z.2.1⟩
  have hc : L.card ≤ U.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨r,m,h⟩ hz
      obtain ⟨hr,hh⟩ := mem_product.mp hz
      have hM : 1 ≤ M := by linarith
      have hx := (mem_product.mp (mem_filter.mp (mem_filter.mp hh).1).1).1
      refine mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_product.mpr ⟨hr,?_⟩,?_⟩⟩
      · apply Plane.mem_axis.mpr
        change |((r+m:ℤ):ℝ)| ≤ _
        rw [Int.cast_add]
        exact (abs_add_le ..).trans (by linarith [dyad_abs hM hr,dyad_abs hM hx])
      · simpa only [f,locate,add_sub_cancel_left,sub_add_cancel] using hh
    · rintro ⟨r,m,h⟩ _ ⟨s,n,k⟩ _ he
      have he₁ := congrArg Sigma.fst he
      have he₂ := congrArg (fun z : Σ _ : ZMod p, Graph.Edge => z.2) he
      simp only [f,Prod.mk.injEq] at he₂ he₁
      obtain ⟨rfl,hx⟩ := he₂
      rw [add_right_inj] at hx
      rw [sub_left_inj] at he₁
      rw [hx,he₁]
  unfold L U at hc
  rw [card_product,card_sigma] at hc
  refine (mul_le_mul_of_nonneg_right (dyad_lower hm) (by positivity)).trans ?_
  exact_mod_cast hc

theorem graph_max (hm : 1 ≤ M) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p)
    (N c : ℝ) (v : ℤ) (y : ZMod p) : ((graph M N H ξ v c y).card:ℝ) ≤ 24*M^2 := by
  have h := card_filter_le (dyad M ×ˢ Plane.axis (4*M)) (fun e =>
    (e.2-e.1,locate y v e.1) ∈ crowded M N H ξ v c)
  rw [card_product] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul (dyad_bound hm) (Graph.Geometry.axis_bound hm)
    (by positivity) (by positivity)).trans_eq (by ring)

end
end
end Collisions.Cube

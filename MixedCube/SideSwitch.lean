module

public import MixedCube.JointDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Interchanging the two hyperbola variables for tall rectangles -/

namespace Collisions.Second
open Finset Real Filter Complements Plane Rows Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {M₀ D₀ E₀ s₀ h : ℕ} {P : Finset Point} {B₀ : ℝ} {a₁ a₂ : ℤ}

def Ready (L : ℝ) :=
  ∀ (q d : ℕ) (Δ C : ℝ) (S T : Finset ℤ) (P : Finset Point) (a : (ZMod q)ˣ),
    L^81 ≤ (q:ℝ) → 0 < d → (d:ℝ) ≤ L^12 → 1/L^3 ≤ Δ →
    d.Coprime q → 1 ≤ C → Δ ≤ C →
    Bezout.Progression d (C*q) S → Bezout.Progression d (Δ*q) T →
    P ⊆ S ×ˢ T → (∀ z ∈ P, (z.1:ZMod q)*(z.2:ZMod q) = a.val) →
      (P.card:ℝ) ≤ 340*C*(Δ*q/(d:ℝ)^2)

theorem ready_eventually : ∀ᶠ L : ℝ in atTop, Ready L := Bezout.lemma_7_1

def Runs (S : Finset ι) (D₀ : ℕ) (H : ℝ) (f : ι → ℤ) :=
  ∀ i ∈ S, ∀ j ∈ S, (D₀:ℤ) ∣ f i - f j ∧ (f i:ℝ)-f j ≤ H

theorem Runs.progression {f : ι → ℤ} (h : Runs S D₀ H f) :
    Bezout.Progression D₀ H (S.image f) := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact h i hi j hj

theorem switch_count (w : (ZMod s₀)ˣ) (hr : Ready L) (hl : 1 ≤ L) (hq : L^81 ≤ (s₀:ℝ))
    (hd : 0 < D₀) (hu : (D₀:ℝ) ≤ L^12) (hc : D₀.Coprime s₀)
    (hk : 1 ≤ K) (hj : 1/L^3 ≤ H)
    (hx : Runs P D₀ (K*s₀) Prod.fst) (hy : Runs P D₀ (H*s₀) Prod.snd)
    (ha : ∀ i ∈ P, (i.1:ZMod s₀)*(i.2:ZMod s₀) = w.val) :
    (P.card:ℝ) ≤ 340*K*(H*s₀/(D₀:ℝ)^2) := by
  rcases le_total H K with he|he
  · exact hr _ _ _ _ _ _ _ w hq hd hu hj hc hk he hx.progression hy.progression
      (fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩) ha
  have ht := (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n := 3) hl)).trans
    ((by norm_num : (1:ℝ)/1 ≤ 1).trans hk)
  rw [← card_image_of_injective P Prod.swap_injective]
  refine (hr _ _ _ _ _ _ _ w hq hd hu ht hc (hk.trans he) he hy.progression hx.progression
    ?_ ?_).trans_eq (by ring)
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨mem_image_of_mem _ hv,mem_image_of_mem _ hv⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact (mul_comm ..).trans (ha v hv)

end
end
end Collisions.Second

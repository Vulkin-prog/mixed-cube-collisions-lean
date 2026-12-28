module

public import MixedCube.SideSwitch
public import MixedCube.LiftBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two residue restrictions give one full period of saving -/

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

structure Tests (P : Finset Point) (M₀ E₀ : ℕ) (H W : ℝ) : Prop where
  first : ∀ i ∈ P, ∀ j ∈ P, (M₀:ℤ) ∣ i.1-j.1 ∧ (i.1:ℝ)-j.1 ≤ H
  second : ∀ i ∈ P, ∀ j ∈ P, (E₀:ℤ) ∣ i.1-j.1 → (E₀:ℤ) ∣ i.2-j.2
  width : ∀ i ∈ P, ∀ j ∈ P, (i.2:ℝ)-j.2 ≤ W

theorem mixed_count (w : (ZMod s₀)ˣ) (hr : Ready L) (hl : 1 ≤ L) (hq : L^81 ≤ (s₀:ℝ))
    (hm : 0 < M₀) (he : 0 < E₀) (hd : D₀ = M₀*E₀)
    (hu : (D₀:ℝ) ≤ L^12) (hc : D₀.Coprime s₀)
    (hk : 1 ≤ K) (hj : 1/L^3 ≤ H) (ht : Tests P M₀ E₀ (K*s₀) (H*s₀))
    (ha : ∀ i ∈ P, (i.1:ZMod s₀)*(i.2:ZMod s₀) = w.val) :
    (P.card:ℝ) ≤ 340*K*(H*s₀/D₀) := by
  have hd' : 0 < D₀ := hd.symm ▸ Nat.mul_pos hm he
  have hh : 0 < H := lt_of_lt_of_le (by have := zero_lt_one.trans_le hl; positivity) hj
  have hv := zero_lt_one.trans_le hk
  let cost := 340*K*(H*s₀/(D₀:ℝ)^2)
  have hpos : 0 ≤ cost := by unfold cost;positivity
  have heq : 340*K*(H*s₀/D₀) = E₀*(M₀*cost) := by
    unfold cost
    rw [hd,Nat.cast_mul]
    field_simp
  rw [heq]
  have hx := ways_class (S := P) Prod.fst hm he hd fun i hi j hj => (ht.first i hi j hj).1
  refine by_fibres hx (by positivity) ?_
  intro a ha' S hs hs'
  have ht' (i) (hi : i ∈ S) (j) (hj : j ∈ S) : (D₀:ℤ) ∣ i.1-j.1 :=
    atMod_iff.mp ((hs' i hi).trans (hs' j hj).symm)
  have hy : (E₀:ℤ) ∣ D₀ := by rw [hd,Nat.cast_mul];exact dvd_mul_left ..
  have hw := ways_class (S := S) Prod.snd he hm (hd.trans (mul_comm ..)) fun i hi j hj =>
    ht.second i (hs hi) j (hs hj) (hy.trans (ht' i hi j hj))
  refine by_fibres hw hpos ?_
  intro b _ U hU hU'
  refine switch_count w hr hl hq hd' hu hc hk hj ?_ ?_ (fun _ hi => ha _ (hs (hU hi)))
  · intro i hi j hj
    exact ⟨ht' _ (hU hi) _ (hU hj),(ht.first _ (hs (hU hi)) _ (hs (hU hj))).2⟩
  · intro i hi j hj
    exact ⟨atMod_iff.mp ((hU' i hi).trans (hU' j hj).symm),ht.width _ (hs (hU hi)) _ (hs (hU hj))⟩

end
end
end Collisions.Second

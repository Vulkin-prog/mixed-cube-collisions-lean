module

public import MixedCube.HyperbolaEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Lemma 7.1 with a larger range for the step -/

namespace Collisions.Bezout
open Finset Real Filter Residues.Hyperbola
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {q d i j m n r s k u v : ℕ} {a : (ZMod q)ˣ}
    {X Y Z A B C D E H K M N L U V Δ δ σ ε : ℝ} {S T : Finset ℤ}
    {b w x y : ℤ} {P : Finset (ℤ × ℤ)} {ι : Type*}

/-- The two sets may be arbitrary subsets of their translated progressions.
The constant is uniform in the unit on the right, and in the two origins. -/
theorem hyperbola :
    ∀ᶠ q : ℕ in atTop, ∀ (d : ℕ) (Δ C : ℝ)
      (S T : Finset ℤ) (P : Finset (ℤ × ℤ)) (a : (ZMod q)ˣ),
      0 < d → 0 < Δ → (d:ℝ)^2 ≤ Δ*(q:ℝ)^(1/3:ℝ) →
      d.Coprime q → 1 ≤ C → Δ ≤ C →
      Progression d (C*q) S → Progression d (Δ*q) T →
      P ⊆ S ×ˢ T → (∀ z ∈ P, (z.1:ZMod q)*(z.2:ZMod q) = a.val) →
        (P.card:ℝ) ≤ 340*C*(Δ*q/(d:ℝ)^2) := by
  filter_upwards [uniform_control,eventually_gt_atTop (0:ℕ)] with
    q h hq d Δ C S T P a hd hΔ hu hc hC he hs ht hp ha
  let _ : NeZero q := ⟨hq.ne'⟩
  exact (h hd hΔ hu).estimate hc hC he hs ht hp ha

theorem sufficient (hl : 1 ≤ L) (hq : L^81 ≤ (q:ℝ)) (hd : (d:ℝ) ≤ L^12)
    (hΔ : 1/L^3 ≤ Δ) : (d:ℝ)^2 ≤ Δ*(q:ℝ)^(1/3:ℝ) := by
  have hp := zero_lt_one.trans_le hl
  have hh : L^27 ≤ (q:ℝ)^(1/3:ℝ) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) hq
      (by norm_num : (0:ℝ) ≤ 1/3))
    rw [← Real.rpow_natCast_mul hp.le]
    norm_num
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2).trans ?_
  exact le_trans (le_of_eq (by field_simp : (L^12)^2 = 1/L^3 * L^27))
    (mul_le_mul hΔ hh (by positivity) (le_trans (by positivity) hΔ))

theorem lemma_7_1 :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) (d : ℕ) (Δ C : ℝ)
      (S T : Finset ℤ) (P : Finset (ℤ × ℤ)) (a : (ZMod q)ˣ),
      L^81 ≤ (q:ℝ) → 0 < d → (d:ℝ) ≤ L^12 → 1/L^3 ≤ Δ →
      d.Coprime q → 1 ≤ C → Δ ≤ C →
      Progression d (C*q) S → Progression d (Δ*q) T →
      P ⊆ S ×ˢ T → (∀ z ∈ P, (z.1:ZMod q)*(z.2:ZMod q) = a.val) →
        (P.card:ℝ) ≤ 340*C*(Δ*q/(d:ℝ)^2) := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 hyperbola
  filter_upwards [eventually_ge_atTop (Q:ℝ),eventually_ge_atTop (1:ℝ)]
    with L hh hl q d Δ C S T P a hq hd hu hΔ
  have ht := Nat.cast_le.mp ((hh.trans (le_self_pow₀ hl (by decide : (81:ℕ) ≠ 0))).trans hq)
  have := zero_lt_one.trans_le hl
  exact hQ q ht d Δ C S T P a hd (lt_of_lt_of_le (by positivity) hΔ) (sufficient hl hq hu hΔ)

end
end
end Collisions.Bezout

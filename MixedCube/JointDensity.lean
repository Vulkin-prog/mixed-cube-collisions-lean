module

public import MixedCube.JointCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Lemma 9.1 with the two factors from the same first column -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification Plane.Columns
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {A₁ A₂ Z₁ Z₂ : Point} {h h₁ h₂ : ℕ} {P : Finset Point}

variable {I₁ I₂ I₃ I₄ : Finset Pattern}

variable {D₂ : Finset (Pattern × Pattern)} {m₀ : Pattern × Pattern → ℕ}
    {F : (i : Pattern × Pattern) → Finset (Residue (m₀ i))}

def jointConstant (K : ℝ) := 4*(22032*K^6*(K+1))^2

theorem joint_power (hs : Scales K G L R J) (he : 0 ≤ ε)
    (hz : J/R ≤ K*L^(3*ε)) (c d : ℤ) :
    4*testBound K T G R J c d ^ 2 ≤
      jointConstant K*T^8*(volume G R J ^ 2 * L^(6*ε) * (c:ℝ)^2/d^2) := by
  obtain ⟨hk,_,hl,hr,hj⟩ := hs.positive
  have ha : 1+J/R ≤ (K+1)*L^(3*ε) := by
    linarith only [hz,Real.one_le_rpow hs.primes (by positivity : 0 ≤ 3*ε)]
  have heq : L^(6*ε) = (L^(3*ε))^2 := by
    rw [← Real.rpow_mul_natCast hl.le]
    congr 1
    push_cast
    ring
  have ha' := pow_le_pow_left₀ (by positivity) ha 2
  rw [heq,testBound,div_pow,sq_abs]
  refine le_trans (le_of_eq (by ring : _ =
    4*(22032*K^6*T^4*volume G R J)^2*(c:ℝ)^2/d^2*(1+J/R)^2)) ?_
  exact (mul_le_mul_of_nonneg_left ha' (by positivity)).trans_eq (by unfold jointConstant;ring)

theorem lemma_9_1 (K : ℝ) (he : 0 ≤ ε) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {G L R J : ℝ} {c d : ℤ} {D₂ : Finset (Pattern × Pattern)}
      {m₀ : Pattern × Pattern → ℕ} {F : (i : Pattern × Pattern) → Finset (Residue (m₀ i))},
      Scales K G L R J → J/R ≤ K*L^(3*ε) → d ≠ 0 → |(d:ℝ)| ≤ Y^20 →
      |(d:ℝ)| ≤ K*R*J/L → 0 < c → (c:ℝ) ≤ Y^2 → Retained Y K G L R J c d D₂ F →
      (∑ i ∈ D₂, density (F i)) ≤
        Y^δ*(volume G R J ^ 2 * L^(6*ε) * (c:ℝ)^2/d^2) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),budget_eventually (by positivity : 0 < δ/16),
    eventually_rpow_dominates (jointConstant K) (show δ/2 < δ by linarith)] with
    Y hy hb h G L R J c d D₂ m₀ F hs hz hd hh hu hc hl ht
  have hp : 0 < L := zero_lt_one.trans_le hs.primes
  refine (joint hy hs hb hd hh hu hc hl ht).trans ((joint_power hs he hz c d).trans ?_)
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hb.scale),
    show (δ/16)*(↑(8:ℕ):ℝ) = δ/2 by push_cast;ring]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end
end
end Collisions.Column

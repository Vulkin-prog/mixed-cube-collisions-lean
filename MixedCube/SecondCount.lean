module

public import MixedCube.OuterCodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Lemma 7.2 for the second square -/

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

variable {b₁ b₂ b₃ : Base} {F F₁ F₂ F₃ F₄ : Finset Base} {w₁ w₂ : Summand}
    {U₁ U₂ : Finset Summand}

def V₀ (Y L U T G : ℝ) := Y^2*L^3*U^4*G/T^2

theorem finite_V (hs : Bin K G L R J B₀) (hb : Budget Y W) (ht : 0 < T)
    (hu : J = L*G*U/T) (hq : B₀ = Y*T/G)
    (hi : ∀ i ∈ U₁, Member Y K G L R J B₀ a i) :
    (U₁.card:ℝ) ≤ 642453120*K^11*W^2*(1+J/R)*(V₀ Y L U T G*G) := by
  obtain ⟨_,hg,hl,hr,_⟩ := hs.toScales.positive
  refine (finite_count hs hb hi).trans_eq ?_
  unfold V₀
  rw [hu,hq]
  field_simp

theorem lemma_7_2 (K : ℝ) (he : 0 ≤ ε) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y G R U T J B₀ : ℝ} {a : ℤ} {U₁ : Finset Summand},
      L ≤ Y → Scales K G L R J → 1 ≤ B₀ → 1/L^3 ≤ J/R → J/R ≤ K*L^(3*ε) →
      0 < T → J = L*G*U/T → B₀ = Y*T/G →
      (∀ i ∈ U₁, Member Y K G L R J B₀ a i) →
      (U₁.card:ℝ) ≤ Y^δ*L^(3*ε)*(V₀ Y L U T G*G) := by
  obtain ⟨C,hC⟩ := eventually_atTop.1 (budget_eventually (by positivity : 0 < δ/4))
  obtain ⟨D,hD⟩ := eventually_atTop.1 (eventually_rpow_dominates (642453120*K^11*(K+1))
    (show δ/2 < δ by linarith))
  filter_upwards [ready_eventually,eventually_ge_atTop C,eventually_ge_atTop D] with
    L hr hc hd Y G R U T J B₀ a U₁ hy hs hl hj hz ht hu hq hi
  have hb := hC _ (hc.trans hy)
  have hw := hD _ (hd.trans hy)
  have hb' : Bin K G L R J B₀ := ⟨hs,hl,hj,hr⟩
  obtain ⟨hk,hg,hL,hR,hJ⟩ := hs.positive
  have hY := zero_lt_one.trans_le hb.scale
  refine (finite_V hb' hb ht hu hq hi).trans (mul_le_mul_of_nonneg_right ?_
    (by unfold V₀;positivity))
  rw [← Real.rpow_mul_natCast hY.le,show δ/4*(↑(2:ℕ):ℝ) = δ/2 by push_cast;ring]
  have ha : 1+J/R ≤ (K+1)*L^(3*ε) := by
    linarith only [hz,Real.one_le_rpow hs.primes (by positivity : 0 ≤ 3*ε)]
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hw (by positivity)))

end
end
end Collisions.Second

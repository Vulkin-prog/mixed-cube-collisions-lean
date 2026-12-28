module

public import MixedCube.WindowCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Postponing the choice of the common modulus factor -/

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

def baseCost (K L R J B₀ T : ℝ) :=
  340*(2*K)*((2*K*J/R)*(K*B₀)/(R^2*L^3))*(2*T)

theorem last_divisor (hb : Budget Y T) (hi : ∀ i ∈ U₁, Member Y K G L R J B₀ a i)
    (hj : w₁ ∈ U₁) (hf : ∀ i ∈ U₁, i.data = w₁.data) (hz : ∀ i ∈ U₁, i.z = w₁.z) :
    (U₁.card:ℝ) ≤ 2*T := by
  have hn := hi _ hj
  have hg := signed_ways (S := U₁) hb Summand.g hn.exclude hn.height (fun i hm => by
    rw [← hf i hm,← hz i hm]
    exact (hi i hm).gdiv)
  exact hg.finish fun i hm j hj hh => Summand.ext
    ((hf i hm).trans (hf j hj).symm) ((hz i hm).trans (hz j hj).symm) hh

theorem fixed_base (hs : Bin K G L R J B₀) (hb : Budget Y T)
    (hi : ∀ i ∈ U₁, Member Y K G L R J B₀ a i)
    (h₁ : Range Y K G L R J B₀ a b₁) (hf : ∀ i ∈ U₁, i.data = b₁) :
    (U₁.card:ℝ) ≤ b₁.common*baseCost K L R J B₀ T := by
  obtain ⟨hk,_,hl,hr,hj⟩ := hs.toScales.positive
  have ht := hb.pos
  have hz : Ways U₁ Summand.z (340*(2*K)*((2*K*J/R)*b₁.s/b₁.modulus)) := by
    refine side_count hs h₁ ?_
    intro z hz
    obtain ⟨i,hm,rfl⟩ := mem_image.mp hz
    rw [← hf i hm]
    exact (hi i hm).hit
  refine le_trans (by_fibres hz (by positivity : 0 ≤ 2*T) ?_) ?_
  · intro j hj S hS he
    rcases S.eq_empty_or_nonempty with h₀|⟨k,hk⟩
    · simp [h₀];positivity
    exact last_divisor hb (fun i hm => hi i (hS hm)) hk
      (fun i hm => (hf i (hS hm)).trans (hf k (hS hk)).symm)
      (fun i hm => (he i hm).trans (he k hk).symm)
  obtain ⟨hm,he⟩ := Range.modulus_pos hs h₁
  have hd : 0 < b₁.modulus := Nat.mul_pos hm he
  have hs' : (b₁.s:ℝ)/b₁.modulus ≤ K*B₀/(R^2*L^3)*b₁.common := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul h₁.sSmall (Range.modulus_bound hs h₁)
      (by positivity) (by have := zero_lt_one.trans_le hs.length;positivity)).trans_eq (by ring)
  refine le_trans (le_of_eq (by ring : _ = 340*(2*K)*(2*K*J/R)*(2*T)*(b₁.s/b₁.modulus))) ?_
  exact (mul_le_mul_of_nonneg_left hs' (by positivity)).trans_eq (by unfold baseCost;ring)

end
end
end Collisions.Second

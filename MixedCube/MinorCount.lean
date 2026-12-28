module

public import MixedCube.MinorOffsets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Cancellation of the common divisor in the second square -/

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

def multiplicity (K L R J : ℝ) (h : ℕ) :=
  ((6*R/h*(6*R/h))*(3*(K*R*J/L)/h)*(3*(K*J)*(3*(K*J))))*(3*K*h*(1+J/R))

theorem count_bases (hs : Bin K G L R J B₀) (hi : ∀ i ∈ F, Range Y K G L R J B₀ a i)
    (h₁ : Range Y K G L R J B₀ a b₁) (hm : ∀ i ∈ F, i.main = b₁.main)
    (hh : ∀ i ∈ F, i.common = b₁.common) :
    (F.card:ℝ) ≤ multiplicity K L R J b₁.common := by
  obtain ⟨hk,_,_,hr,hj⟩ := hs.toScales.positive
  have hc := ((ways_ratios hs hi h₁ hh).pair (ways_minor hs hi h₁ hh)).pair (ways_shifts hs hi)
  unfold multiplicity
  refine by_fibres hc (by positivity) ?_
  intro b hb S hS he
  simp only [Prod.mk.injEq] at he
  rw [← hh b hb]
  have hw := ways_offsets hs (fun i hx => hi i (hS hx)) (hi _ hb)
    (fun i hx => (hm i (hS hx)).trans (hm b hb).symm)
    (fun i hx => (he i hx).1.1) (fun i hx => (he i hx).1.2)
  refine hw.finish fun i hx j hy h =>
    Base.of_keys ((hm i (hS hx)).trans (hm j (hS hy)).symm) ?_ ?_ h ?_
  · exact (he i hx).1.1.trans (he j hy).1.1.symm
  · exact (he i hx).1.2.trans (he j hy).1.2.symm
  · exact (he i hx).2.trans (he j hy).2.symm

def mainCost (K L R J B₀ T : ℝ) := 7931520*K^7*T*B₀*(J/L)^4*(1+J/R)

theorem cancellation (hs : Bin K G L R J B₀) (hh : 0 < h) :
    multiplicity K L R J h * (h*baseCost K L R J B₀ T) * h = mainCost K L R J B₀ T := by
  obtain ⟨_,_,hl,hr,_⟩ := hs.toScales.positive
  unfold multiplicity baseCost mainCost
  field_simp
  ring

theorem count_common (hs : Bin K G L R J B₀) (hb : Budget Y T)
    (hi : ∀ i ∈ U₁, Member Y K G L R J B₀ a i) (h₁ : Range Y K G L R J B₀ a b₁)
    (hm : ∀ i ∈ U₁, i.data.main = b₁.main) (hh : ∀ i ∈ U₁, i.data.common = b₁.common) :
    (U₁.card:ℝ) ≤ mainCost K L R J B₀ T := by
  have hc : Ways U₁ Summand.data (multiplicity K L R J b₁.common) := by
    refine count_bases hs ?_ h₁ ?_ ?_
    · exact fun _ h => by obtain ⟨i,hi',rfl⟩ := mem_image.mp h;exact (hi i hi').range
    · exact fun _ h => by obtain ⟨i,hi',rfl⟩ := mem_image.mp h;exact hm i hi'
    · exact fun _ h => by obtain ⟨i,hi',rfl⟩ := mem_image.mp h;exact hh i hi'
  have ht := hb.pos
  have hu := zero_lt_one.trans_le hs.length
  obtain ⟨hk,_,hl,hr,hj⟩ := hs.toScales.positive
  rw [← cancellation hs (h₁.common_pos hs)]
  refine le_trans ?_ (le_mul_of_one_le_right (by unfold baseCost multiplicity; positivity) (by exact_mod_cast h₁.common_pos hs))
  refine by_fibres hc (by unfold baseCost;positivity) ?_
  intro j hj S hS he
  rw [← hh j hj]
  exact fixed_base hs hb (fun i hi' => hi i (hS hi')) (hi j hj).range he

end
end
end Collisions.Second

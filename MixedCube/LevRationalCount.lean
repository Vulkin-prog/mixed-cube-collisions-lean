module

public import MixedCube.LevSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The common residue and the divisor bound at a product scale -/

namespace Collisions.Levels
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)
open Complements.Central (tau)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g h e f : ℕ} {a a₁ a₂ k₁ k₂ o o' : ℤ}

variable {x₀ y₀ : (ZMod q)ˣ} {R₀ S₁ : Finset (ZMod q)ˣ}

structure Scope (X Z : ℝ) : Prop where
  one : 1 ≤ X
  big : 10^6 ≤ Z
  div : ∀ i : ℕ, (i:ℝ) ≤ X^20 → tau i ≤ Z
  dyads : ∀ A B : ℝ, 0 ≤ B → B ≤ X^20 → ((cover A B).card:ℝ) ≤ Z

theorem scope_of (h : Ambient X ε) : Scope X ((X^ε)^2) := by
  have hh : X^ε ≤ (X^ε)^2 := by nlinarith [h.two]
  exact ⟨h.one,h.big.trans hh,fun _ hi => (h.tau_bound hi).trans hh,fun _ _ hp he =>
    FreeNumerator.cover_card h.scale hp (he.trans (pow_le_pow_right₀ h.one (by decide)))⟩

theorem Scope.zp (h : Scope X Z) : 0 < Z := by linarith [h.big]

theorem signed_ways (hx : Scope X Z) (f : ι → ℤ)
    (hn : o ≠ 0) (hh : |(o:ℝ)| ≤ X^20) (hd : ∀ i ∈ S, f i ∣ o) :
    Ways S f (2*Z) := by
  have ht := hx.div o.natAbs (by simpa using hh)
  exact ways f (FreeNumerator.card_signs ht) fun i hi => (FreeNumerator.mem_signs hn).mpr (hd i hi)

theorem ways_residue (f : ι → ℤ) (hh : 0 ≤ H) (ho : o ≠ 0)
    (hf : ∀ i ∈ S, |(f i:ℝ)| ≤ H)
    (he : ∀ i ∈ S, ∀ j ∈ S, o ∣ f i - f j) :
    Ways S f (1+2*H/|(o:ℝ)|) := by
  apply packing (fun t : ℤ => (t:ℝ)) (by positivity) (by positivity)
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    linarith [(abs_le.mp (hf i hi)).2,(abs_le.mp (hf j hj)).1]
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  rw [← Int.cast_sub]
  exact Bilinear.step_bound (he i hi j hj) (sub_ne_zero.mpr hab)

variable [NeZero q]
theorem product_count (hx : Scope X Z) (hd : 0 < d) (ha : a₁ ≠ 0) (hV : 0 ≤ V)
    (hh : ∀ x ∈ S₁, prodGap q d a₁ a₂ k₁ k₂ x ≠ 0 ∧
       |(prodGap q d a₁ a₂ k₁ k₂ x:ℝ)| ≤ X^20 ∧ |(prodGap q d a₁ a₂ k₁ k₂ x:ℝ)| ≤ 2*V) :
    (S₁.card:ℝ) ≤ (1+4*V/(q*(d:ℝ)))*(2*Z*(2*|(a₁:ℝ)|)) := by
  have hq := NeZero.pos q
  have hz := hx.zp
  have hw := ways_residue (S:=S₁) (prodGap q d a₁ a₂ k₁ k₂) (H:=2*V)
    (by positivity) (by positivity : (q:ℤ)*d ≠ 0)
    (fun i hi => (hh i hi).2.2) (fun i _ j _ => prod_class ..)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,abs_of_pos (by positivity),
    show (2:ℝ)*(2*V) = 4*V by ring] at hw
  refine Column.by_fibres hw (by positivity) ?_
  intro x hxx S _ hs
  have hw' := signed_ways (S:=S) hx (fun i => gap q d a₁ k₁ (rep i))
    (hh x hxx).1 (hh x hxx).2.1 (fun i hi => by rw [← hs i hi];exact dvd_mul_right ..)
  exact Column.by_fibres hw' (by positivity) fun _ _ _ _ he => same_gap hd ha he

end
end
end Collisions.Levels

module

public import MixedCube.GcdExpansion
public import MixedCube.ProgressionCut
public import BilinearSampling.ArcComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Restricting a cyclic function to a prefix with a gcd bound -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {F₀ : ZMod p₀ → ℂ} {d₀ e₀ k₀ : ℕ}

def gcdPrefix (w : Stage) (l : ℕ) (f : ZMod p₀ → ℂ) (z : ZMod p₀) :=
  if z.val ≤ l ∧ (((z.val:ℤ).gcd w.a:ℝ) ≤ w.A) then f z else 0

def maskTerm (w : Stage) (l : ℕ) (f : ZMod p₀ → ℂ) (i : ℕ × ℕ) (z : ZMod p₀) :=
  (if (i.1*i.2:ℤ) ∣ w.a then mu i.2 else 0) *
    ((if z.val ≤ l ∧ i.1*i.2 ∣ z.val then (1:ℂ) else 0) * f z)

theorem sum_mask (w : Stage) (l : ℕ) (f : ZMod p₀ → ℂ) :
    gcdPrefix w l f = fun z => ∑ i ∈ selection w, maskTerm w l f i z := by
  funext z
  by_cases h : z.val ≤ l
  · have he := congrArg (fun y : ℂ => y*f z) (gcd_selected w z.val)
    rw [sum_mul] at he
    simp only [ite_mul,zero_mul,one_mul] at he
    simp only [gcdPrefix,h,true_and,he]
    refine sum_congr rfl fun i _ => ?_
    unfold maskTerm
    by_cases hp : (i.1*i.2:ℤ) ∣ w.a <;> by_cases hd : i.1*i.2 ∣ z.val <;>
      simp [hp,hd,h]
  simp [gcdPrefix,maskTerm,h]

theorem norm_sum_u [NeZero p₀] (s : Finset ι) (V : ι → ZMod p₀ → ℂ)
    (hv : ∀ i ∈ s, gowersNorm 3 (V i) ≤ H) :
    gowersNorm 3 (fun z => ∑ i ∈ s, V i z) ≤ (s.card:ℝ)*H := by
  have he := (gowersNorm_sum 2 (fun i : s => V i)).trans
    (sum_le_sum fun i _ => hv i i.property)
  have hi (x : ZMod p₀) := sum_attach s (fun i => V i x)
  simpa only [hi,univ_eq_attach,sum_const,card_attach,nsmul_eq_mul] using he

theorem gcd_prefix_norm [Fact p₀.Prime] (w : Stage) (hl : k₀ < p₀) (f : ZMod p₀ → ℂ) :
    gowersNorm 3 (gcdPrefix w k₀ f) ≤ w.x^2 * (Sampling.Arc.fee p₀ * gowersNorm 3 f) := by
  have hn := gowersNorm_nonneg 2 f
  have hp := zero_lt_one.trans_le (Sampling.Arc.fee_one p₀)
  rw [sum_mask]
  have hc : ((selection w).card:ℝ) ≤ w.x^2 := by
    rw [selection,card_product,Nat.cast_mul,sq]
    exact mul_le_mul ((Nat.cast_le.mpr (card_filter_le ..)).trans (ds_card _)) (ds_card _)
      (by positivity) w.xp.le
  refine le_trans (norm_sum_u _ _ ?_) (mul_le_mul_of_nonneg_right hc (by positivity))
  intro i hi
  obtain ⟨hl',hr⟩ := mem_product.mp hi
  have hd := Nat.mul_pos (ds_pos (mem_filter.mp hl').1) (ds_pos hr)
  have he : ‖(if (i.1*i.2:ℤ) ∣ w.a then mu i.2 else 0)‖ ≤ 1 := by
    split
    · exact mu_le _
    · simp
  unfold maskTerm
  rw [gowersNorm_const_mul 2]
  exact (mul_le_of_le_one_left (gowersNorm_nonneg 2 _) he).trans (prefix_norm hd hl f)

end
end
end Collisions.Bilinear

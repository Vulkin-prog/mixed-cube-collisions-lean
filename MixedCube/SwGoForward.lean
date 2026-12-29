module

public import MixedCube.SwGoFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Every retained pair defines a switched class -/

namespace Collisions.Switch
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
variable {A₀ : ℕ × ℕ → ℂ} {χ₀ : ℕ → ℕ → ℂ}
variable {E₀ L₁ : Finset ℕ}
variable {S₄ : ℕ → Finset (ℕ × ℕ)} {A₄ : ℕ → ℕ × ℕ → ℂ}
variable {J₄ : ℕ → ℕ → ℕ → Finset ℕ}
open Marked (invN invN_mul invN_coe spin spin_norm spin_crt spin_replace phase_motion)
open Progressions (Thin)
variable {σ₀ τ₀ a₀' η₀ : ℤ} {b₀' y₁ y₂ y₃ c₂ c₃ t₄ e₃ q₀ q₁ q₂ : ℕ}
variable {F₀ G₀ U₀ V₀ : ℕ → ℂ} {K₀ L₂ R₁ Y₁ N₂ : ℝ}
variable {p₃ p₄ : Badge}
variable {x₁ x₂ : Source} {z₃ z₄ : Destination}

theorem Live.forward (h : Live N K L D U E₀ e q n k₀ l₀) (hn : 0 ≤ N) :
    ∃ p : Badge, ∃ r c k l, Bridge N K L D U E₀ p q r c k e l ∧
      n = p.baseD*c ∧ k₀ = p.i*k ∧ l₀ = p.j*l := by
  have hp := (boxed hn h.large).1
  have hg := Nat.gcd_pos_of_pos_left (k₀*l₀) hp
  obtain ⟨i,j,k,l,hi,hj,ht,hk,hl,hu⟩ := factor_two hg (Nat.gcd_dvd_right ..)
  obtain ⟨b,c,hb,hc,hw,h₁,h₂⟩ := factor_extract hp (Nat.gcd_dvd_left ..) ht
  subst n k₀ l₀
  let w := i*j*b
  have hw' : 0 < w := by unfold w;positivity
  have he : i*k*(j*l) = i*j*(k*l) := by ring
  have h₃ : (i*j*(b*c)).gcd (i*j*(k*l)) = i*j := by rw [← mul_assoc,← he,ht]
  have hcop := reduced_pair h₃ (by positivity)
  have hc' : (i*j*b).Coprime (q*e) := (Nat.coprime_mul_iff_left.mp h.unit).1
  have hq := (Nat.coprime_mul_iff_right.mp hc').1.symm
  have hd : b*c ≡ k*l [MOD q*e] := by
    have hh := h.mod
    rw [he,mul_assoc (i*j) b] at hh
    exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_mul_iff_left.mp hc').1.symm hh
  have hn' : b*c ≠ k*l := fun hh => h.keep.1 (by rw [he,mul_assoc (i*j) b,hh])
  obtain ⟨σ,hs,r,hr,hf⟩ := signed_diff hn' hd
  obtain ⟨hy,hq'⟩ := ratio_spec hw' h₂.symm q
  let p := Badge.mk i j b (c%w) (ratioN q c w) σ
  have hx : p.OK U := ⟨hi,hj,hb,by
      change ((i*j*b:ℕ):ℝ) ≤ U
      rw [hw];exact h.keep.2,
    Nat.mod_lt c hw',hy,(ratio_unit h₂.symm hq').mp hq,hs⟩
  have hx' : p.outside c k := by
    refine ⟨?_,rfl,hu,(Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hcop).1).1.symm⟩
    rw [ht] at hw
    exact hw.symm
  exact ⟨p,r,c,k,l,⟨hx,h.lift,h.lane,(Nat.coprime_mul_iff_right.mp hc').2.symm,hr,
    h.large,h.first,h.last,hx',hcop,h₂,hf,hq'⟩,rfl,rfl,rfl⟩

end
end
end Collisions.Switch

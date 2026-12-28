module

public import MixedCube.SwBeamSum
public import MixedCube.SwTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Spectral estimates after the remaining coprimality projection -/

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
    {q r c d v u w p i j k l m n b g h e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}

structure Bundle (X s l z C : ℝ) (p r d u v : ℕ) (a b : ℤ) (I J : Finset ℕ) : Prop where
  pos : 0 < r
  small : (r:ℝ) ≤ X^20
  den : DenRange X s d
  cop : ∀ c ∈ arena C p r, d.Coprime c
  column : ∀ m ∈ r.divisors, p.Coprime m → Bench X s l z C p m u v a b I J

def nonzero (I J : Finset ℕ) (u v : ℕ) (a b : ℤ) :=
  (I ×ˢ J).filter fun z => chord u v a b z ≠ 0

def freqSum (C : ℝ) (p r d u v : ℕ) (a b : ℤ) (I J : Finset ℕ)
    (w t : ℕ) (k l : ℤ) (j : ℤ) :=
  ∑ z ∈ nonzero I J u v a b, duet w k l z * rays C p r d t (chord u v a b z) j

namespace Bundle
variable (h₁ : Bundle X s l' z' C p r d u v a₁ a₂ I₁ I₂)
include h₁

theorem basic : Bench X s l' z' C p 1 u v a₁ a₂ I₁ I₂ :=
  h₁.column _ (Nat.mem_divisors.mpr ⟨one_dvd _,h₁.pos.ne'⟩) (Nat.coprime_one_right _)

theorem signed_divisor (hm : m ∈ r.divisors) (ht : Row (X^jHigh s l') J)
    (hw : 0 < w) (hw' : (w:ℝ) ≤ X^ppm)
    (k k₁ k₂ : ℤ) (minus : Bool) :
    ‖∑ z ∈ nonzero I₁ I₂ u v a₁ a₂, duet w k₁ k₂ z * ∑ j ∈ J,
      rational k d j * kernel C p m (chord u v a₁ a₂ z) (freq minus j)‖ ≤
      X^(2*s+z'/2-392*ppm) := by
  by_cases hg : p.Coprime m
  · exact (h₁.column _ hm hg).price_signed h₁.den ht hw hw' k k₁ k₂ minus
  have he : active p m C = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun c hc => ?_
    obtain ⟨_,hd,hc,_⟩ := (active_iff h₁.basic.modpos).mp hc
    exact hg (hc.coprime_dvd_right hd)
  have := h₁.basic.xp
  simp only [kernel,he,sum_empty,mul_zero,sum_const_zero,norm_zero]
  positivity

theorem signed (ht : Row (X^jHigh s l') J) (hw : 0 < w) (hw' : (w:ℝ) ≤ X^ppm)
    (t : ℕ) (k₁ k₂ : ℤ) (minus : Bool) :
    ‖∑ j ∈ J, freqSum C p r d u v a₁ a₂ I₁ I₂ w t k₁ k₂ (freq minus j)‖ ≤
      X^(2*s+z'/2-391*ppm) := by
  let k := if minus then -(t:ℤ) else t
  have he (j : ℕ) : FreeNumerator.e d (freq minus j*t) = rational k d j := by
    unfold freq k rational FreeNumerator.e
    congr 1;split <;> push_cast <;> ring
  have hx := h₁.basic
  have ht' := hx.tau_bound h₁.small
  let S := nonzero I₁ I₂ u v a₁ a₂
  let f (z : ℕ × ℕ) (j m : ℕ) := rational k d j*kernel C p m (chord u v a₁ a₂ z) (freq minus j)
  have hh : ∑ j ∈ J, freqSum C p r d u v a₁ a₂ I₁ I₂ w t k₁ k₂ (freq minus j) =
      ∑ m ∈ r.divisors, Bilinear.mu m * ∑ z ∈ S, duet w k₁ k₂ z * ∑ j ∈ J, f z j m := by
    simp only [freqSum,rays,he,radial_eq hx.modpos h₁.pos,mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => by unfold f;ring
  rw [hh,show 2*s+z'/2-391*ppm = ppm+(2*s+z'/2-392*ppm) by ring]
  refine sum_price hx.xp ht' fun m hm => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Bilinear.mu_le _)).trans
    (h₁.signed_divisor hm ht hw hw' k k₁ k₂ minus)

end Bundle

end
end
end Collisions.Switch

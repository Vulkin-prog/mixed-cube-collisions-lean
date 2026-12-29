module

public import MixedCube.SwGoReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Opening the second coefficient with the greatest common divisor fixed -/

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

theorem factor_two (hg : 0 < g) (hd : g ∣ k*l) :
    ∃ i j u v, 0 < i ∧ 0 < j ∧ g = i*j ∧ k = i*u ∧ l = j*v ∧ u.Coprime j := by
  let i := k.gcd g
  have hi : 0 < i := Nat.gcd_pos_of_pos_right _ hg
  have ht := Nat.mul_div_cancel' (Nat.gcd_dvd_right k g)
  have hk := Nat.mul_div_cancel' (Nat.gcd_dvd_left k g)
  have hu := Nat.coprime_div_gcd_div_gcd hi
  have hh : i*(g/i) ∣ i*(k/i*l) := by rw [← mul_assoc,hk,ht];exact hd
  have he := hu.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hi.ne').mp hh)
  exact ⟨i,g/i,k/i,l/(g/i),hi,Nat.pos_of_mul_pos_left (hg.trans_eq ht.symm),
    ht.symm,hk.symm,(Nat.mul_div_cancel' he).symm,hu⟩

theorem signed_diff (hne : b*c ≠ k*l) (hd : b*c ≡ k*l [MOD q*e]) :
    ∃ σ ∈ polarity, ∃ r, 0 < r ∧ Differs b c k l q r e σ := by
  obtain ⟨z,hz⟩ := hd.symm.dvd
  have hn : z ≠ 0 := by
    intro he
    rw [he,mul_zero,sub_eq_zero] at hz
    exact hne (Int.natCast_inj.mp hz)
  push_cast at hz
  rcases lt_or_gt_of_ne hn with h|h
  · refine ⟨-1,by simp [polarity],z.natAbs,Int.natAbs_pos.mpr hn,?_⟩
    rw [Differs,hz,Int.natCast_natAbs,abs_of_neg h];ring
  refine ⟨1,by simp [polarity],z.natAbs,Int.natAbs_pos.mpr hn,?_⟩
  rw [Differs,hz,Int.natAbs_of_nonneg h.le];ring

theorem reduced_pair (hg : (g*(b*c)).gcd (g*(k*l)) = g) (hp : 0 < g) :
    (b*c).Coprime (k*l) := by
  rw [Nat.gcd_mul_left] at hg
  exact Nat.eq_of_mul_eq_mul_left hp (hg.trans (mul_one g).symm)

end
end
end Collisions.Switch

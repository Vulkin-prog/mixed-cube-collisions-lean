module

public import MixedCube.SwGramPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting the equal products before separating the two rows -/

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
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
variable {A₀ : ℕ × ℕ → ℂ} {χ₀ : ℕ → ℕ → ℂ}
variable {E₀ L₁ : Finset ℕ}

def triples (E L I : Finset ℕ) (n : ℕ) :=
  (E ×ˢ I ×ˢ L).filter fun z => z.1*z.2.1*z.2.2 = n

theorem triples_card (hn : 0 < n) (E L I : Finset ℕ) :
    ((triples E L I n).card:ℝ) ≤ tau n ^2 := by
  rw [tau,← Nat.cast_pow]
  apply Nat.cast_le.mpr
  rw [sq,← card_product]
  refine card_le_card_of_injOn (fun z => (z.1,z.2.1)) ?_ ?_
  · intro z hz
    have he := (mem_filter.mp hz).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_of_dvd_left (dvd_mul_right ..) _,hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_of_dvd_left (dvd_mul_left ..) _,hn.ne'⟩⟩
  rintro ⟨e,i,l⟩ h₁ ⟨e',i',l'⟩ h₂ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  have he : e*i*l = n := (mem_filter.mp h₁).2
  have hh : e*i*l' = n := (mem_filter.mp h₂).2
  have hp := Nat.pos_of_mul_pos_right (show 0 < e*i*l by rw [he];exact hn)
  rw [Nat.eq_of_mul_eq_mul_left hp (he.trans hh.symm)]

theorem count_eq (E L I : Finset ℕ) :
    ∑ p ∈ E ×ˢ L, ∑ q ∈ E ×ˢ L, ((hits I p q).card:ℝ) =
    ∑ p ∈ E ×ˢ I ×ˢ L, ((triples E L I (p.1*p.2.1*p.2.2)).card:ℝ) := by
  have he {A : Type} (S : Finset A) : (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
  simp only [hits,triples,he,sum_filter,sum_product]
  refine sum_congr rfl fun e _ => ?_
  conv_lhs =>
    enter [2,l,2,e']
    rw [sum_comm (s:=L) (t:=I)]
  conv_lhs =>
    enter [2,l]
    rw [sum_comm (s:=E) (t:=I)]
  rw [sum_comm (s:=L) (t:=I)]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    enter [2,l]
    rw [sum_comm (s:=E) (t:=L)]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e' _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by simp only [eq_comm (a:=e*i*m)]

end
end
end Collisions.Switch

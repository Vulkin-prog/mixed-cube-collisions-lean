module

public import MixedCube.RiTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Restricting a complete transform to a progression -/

namespace Collisions.Rise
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
open Levels (ppm ppm_pos pulse Regime)
open Progressions (Near)
open Switch (Badge lanes mem_lanes lane_pos spin_ch)
variable {n₀' q₃ : ℕ} {u₄ : ℕ → ℂ}
variable {p₃ : Badge}
open Progressions (mult joined fibers fibers_card joined_le)
open Switch (partOf extracted_le retained)
variable {P₁ P₂ : ℕ → ℕ → Finset ℕ} {u₅ v₅ : ℕ → ℕ → ℂ}
open FreeNumerator (recPhase recPhase_std ng AP)
open FreeNumerator.Kl (coeff coeff_nonneg)
open Progressions (rawTest)
open FreeNumerator.Conduct (chiDelta)
variable {v₁ v₂ v₃ : ℕ × ℕ}

theorem raw_symmetric (d n b : ℕ) : rawTest d n b = rawTest d b n := by
  simp only [rawTest,eq_comm (a:=(b:ZMod d)) (b:=n)]

theorem FourierBound.restrict (h : FourierBound d F₀ A) (hd : 0 < d) (hc : 0 < c)
    (hu : c ∣ d) (n : ℕ) :
    FourierBound d (fun b => rawTest c b n * F₀ b) A := by
  have : NeZero c := ⟨hc.ne'⟩
  intro r
  let t := d/c
  have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hd hu) hc
  have hz : t*c = d := Nat.div_mul_cancel hu
  have hs (b : ℕ) (_ : b ∈ units d) :
      FreeNumerator.e d (r*b) * (rawTest c b n * F₀ b) =
      (c:ℂ)⁻¹ * ∑ s ∈ Marked.reps c, FreeNumerator.e c (s*n) *
        (FreeNumerator.e d ((r-t*s)*b) * F₀ b) := by
    rw [← raw_symmetric,Marked.raw_inversion]
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,mul_assoc,mul_sum,sum_mul]
    refine sum_congr rfl fun s _ => ?_
    have hw : Marked.wave c s b = FreeNumerator.e d (t*(-(s*b))) := by
      rw [Marked.wave_eq,← FreeNumerator.e_reduce (q:=c) ht (-(s*b)),hz]
    have ht' : (r-t*s)*(b:ℤ) = r*b+t*(-(s*b)) := by ring
    rw [hw,ht',e_add]
    ring
  refine le_trans (le_of_eq <| congrArg norm (sum_congr rfl hs)) ?_
  rw [← mul_sum,sum_comm,norm_mul,norm_inv,Complex.norm_natCast]
  simp only [← mul_sum]
  rw [inv_mul_le_iff₀ (by positivity : 0 < (c:ℝ))]
  refine (norm_sum_le ..).trans ?_
  conv_rhs => lhs;rw [← Marked.card_reps (q:=c)]
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun s _ => by rw [norm_mul,norm_e,one_mul];exact h _

end
end
end Collisions.Rise

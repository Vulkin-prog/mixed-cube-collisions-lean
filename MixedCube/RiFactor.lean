module

public import MixedCube.RiSieved
public import PrimeVariance.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Expansion of the varying totient with summable coefficients -/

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

def localFactor (d : ℕ) : ℂ := if Squarefree d then (d.totient:ℂ)⁻¹ else 0

theorem totient_split (hd : 0 < D) (hq : q ∈ lanes D e) :
    ((q*e).totient:ℂ)⁻¹ =
      ((((q:ℝ)*e)⁻¹:ℝ):ℂ) * ∑ d ∈ upto (4*D), if d ∣ q*e then localFactor d else 0 := by
  obtain ⟨hl,hu⟩ := (mem_lanes hd.le).mp hq
  have hp : 0 < q*e := by exact_mod_cast hd.trans hl
  have : NeZero (q*e) := ⟨hp.ne'⟩
  have he : ∑ d ∈ upto (4*D), (if d ∣ q*e then localFactor d else 0) =
      (PrimeVariance.bandMass (PrimeVariance.locals (q*e)):ℂ) := by
    have hh : (upto (4*D)).filter (· ∣ q*e) = (q*e).divisors := by
      ext d;rw [mem_filter,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h => ⟨(FreeNumerator.mem_upto (by positivity)).mpr
        ⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.cast_le.mpr <| Nat.le_of_dvd hp h.1).trans
          (by simpa using hu)⟩,h.1⟩⟩
    rw [← sum_filter,hh,PrimeVariance.bandMass,PrimeVariance.locals,Complex.ofReal_sum,sum_filter]
    simp only [localFactor,one_div,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [he,PrimeVariance.local_mass,← Nat.cast_mul,Complex.ofReal_inv,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_natCast,div_eq_mul_inv,inv_mul_cancel_left₀ (by positivity)]

theorem local_total (hx : Ambient X ε) (hd : 0 ≤ D) (hu : 4*D ≤ 2*X) :
    ∑ d ∈ upto (4*D), ‖localFactor d‖ ≤ (X^ε)^2 * X^ε := by
  have hp := hx.xp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hx.logs.harmonic hu) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hh => ?_
  obtain ⟨hl,hr⟩ := (FreeNumerator.mem_upto (by positivity)).mp hh
  rw [localFactor]
  split
  · rw [norm_inv,Complex.norm_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    simpa [div_eq_mul_inv] using hx.logs.phi hl (hr.trans hu)
  rw [norm_zero];positivity

end
end
end Collisions.Rise

module

public import MixedCube.RiGain
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Supplying primes on the exact dyadic auxiliary interval -/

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
variable {A₅ B₅ C₅ : ℕ → ℕ → ℂ} {π₁ π₂ : ℕ → ℕ → ℕ → ℂ}
open PrimeVariance (DC)
open Progressions (Test point point_read readChar onSet onSet_apply sum_high error)
open FreeNumerator.Conduct (twistI chare chare_nn pool mem_pool)
variable {χ ψ : DC d} {Ω : Finset (DC d)}
open Switch (lamp lamp_nn lamp_near triangle triangle_norm init_row)
open Progressions (delta_high delta_zero)
open FreeNumerator.Conduct (zeta lifted)
open DirichletCharacter (changeLevel conductor_changeLevel)
open Complements.Central (target target_coe target_unit in_box)
variable {Q₀' : Finset ℕ}

def auxiliaries (E : ℝ) := (box E).filter Nat.Prime

theorem aux_sub (E : ℝ) : auxiliaries E ⊆ box E := filter_subset ..

theorem theta_aux (he : 0 ≤ E) :
    Chebyshev.theta (2*E) - Chebyshev.theta E =
      ∑ e ∈ auxiliaries E, Real.log e := by
  have hh : auxiliaries E = (⌊2*E⌋₊).primesLE \ (⌊E⌋₊).primesLE := by
    ext e
    simp only [auxiliaries,FreeNumerator.box,mem_filter,mem_Ioc,Finset.mem_sdiff,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩;exact ⟨⟨hu,hp⟩,fun h => hl.not_ge h.1⟩
    rintro ⟨⟨hu,hp⟩,hl⟩
    exact ⟨⟨lt_of_not_ge fun h => hl ⟨h,hp⟩,hu⟩,hp⟩
  rw [hh,Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE,
    sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono (by linarith : E ≤ 2*E)))]

theorem aux_eventually : ∀ᶠ E : ℝ in atTop,
    E ≤ 2*((auxiliaries E).card:ℝ)*Real.log (2*E) := by
  have h₀ := Chebyshev.tendsto_theta_div_atTop
  have h₂ := h₀.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventually_gt_atTop (0:ℝ),h₀.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 9/8)),
    h₂.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1))] with E he hl hh
  change Chebyshev.theta E/E < 9/8 at hl
  change 7/8 < Chebyshev.theta (2*E)/(2*E) at hh
  rw [div_lt_iff₀ he] at hl
  rw [lt_div_iff₀ (by positivity)] at hh
  have ht (e : ℕ) (he' : e ∈ auxiliaries E) :
      Real.log e ≤ Real.log (2*E) := by
    obtain ⟨hl,hu⟩ := (mem_box he.le).mp (aux_sub E he')
    exact Real.log_le_log (he.trans hl) hu
  have hu := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,← theta_aux he.le] at hu
  linarith

end
end
end Collisions.Rise

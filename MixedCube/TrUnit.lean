module

public import MixedCube.TrSmallTwist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The divisor function on units, including real endpoint maxima -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}
open FreeNumerator (sum_pos_bound sieve_identity mu_bound split_factors sum_upto_mul upto_pos)
open FreeNumerator.Conduct (lift_sum twistI)

theorem tuple_saving (hl : 0 < η) (hu : η < 1/19200) (j : ℕ) :
    Saving η (response (divisor j) 1) := by
  obtain ⟨ξ,hx,h⟩ := plain_products hl hu
  let t : ℝ := 1/(4*(j+1:ℝ))
  have ht : 0 < t := by unfold t;positivity
  have ht' : t ≤ 1/4 := by
    unfold t
    gcongr;linarith [Nat.cast_nonneg (α:=ℝ) j]
  have ht'' : t*(j:ℝ) ≤ 1/2 := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  let ν := min ξ (t/10)
  have hn : 0 < ν := by unfold ν;positivity
  have hn' : ν ≤ t/10 := min_le_right ..
  obtain ⟨γ,hg,hh⟩ := h ν hn (min_le_left ..)
  obtain ⟨σ,hs,hh'⟩ := hh j
  let δ := min (σ/2) (t/10)
  have hd : 0 < δ := by unfold δ;positivity
  have hd' : δ ≤ σ/2 := min_le_left ..
  have hd'' : δ ≤ t/10 := min_le_right ..
  let ε := min (δ/(2*j+10:ℝ)) (1/10^6)
  have he : 0 < ε := by unfold ε;positivity
  have he' : (2*(j:ℝ)+10)*ε ≤ δ :=
    (le_div_iff₀' (by positivity)).mp (min_le_left ..)
  have hf : 10*ε ≤ δ := by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  refine ⟨γ,δ,hg,hd,?_⟩
  filter_upwards [hh',ambient_eventually he (min_le_right ..),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (j:ℝ))] with X hz ha hj
  have hp := ha.xp
  have hy := (level_range ha.one hl hu).2
  have h₀ := hz (Fin j) (by simp) (fun _ => ones) (fun _ => ones_plain X)
  rw [prod_const,card_univ,Fintype.card_fin] at h₀
  refine (h₀.restore ha (by linarith) (Real.one_le_rpow ha.one hn.le) (by positivity)
    (tuple_twists ha hy hj ht ht'' ht' hn' (he'.trans hd''))).mono le_rfl ?_
  have h₁ := ((ha.pow ε).nat 2 hp).mul (ha.pow ε) hp
  have h₂ := ((ha.pow ν).nat 2 hp).mul (ha.pow (1-t/2)) hp
  exact ((ha.pair (ha.pow (1-σ)) (h₁.mul h₂ hp)).weaken ha.one (by
    push_cast
    rw [← le_sub_iff_add_le,max_le_iff]
    constructor <;> linarith)).le

end
end
end Collisions.Transfer

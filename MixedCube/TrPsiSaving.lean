module

public import MixedCube.TrPsi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A power saving before normalization for every positive prefix -/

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

def Saving (η : ℝ) (φ : ℝ → ℕ → ℕ → ℂ) : Prop :=
  ∃ γ σ : ℝ, 0 < γ ∧ 0 < σ ∧
    ∀ᶠ X : ℝ in atTop, Control X (level X η) (X^γ) (X^(1-σ)) φ

theorem psi_saving (hl : 0 < η) (hu : η < 1/19200) : Saving η psiError := by
  obtain ⟨ν,γ,σ,hn,hn',hg,hs,h⟩ := mangoldt_high hl hu
  let δ := min (σ/2) (1/10)
  let ε := min (δ/10) (1/10^6)
  have he : 0 < δ := by unfold δ;positivity
  have he' : 0 < ε := by unfold ε;positivity
  refine ⟨γ,δ,hg,he,?_⟩
  filter_upwards [h,signals,ambient_eventually he' (min_le_right ..)] with X hh ht hx
  have hy := (level_range hx.one hl hu).2
  have hp := hx.xp
  have h₁ := hh.restore hx (by linarith) (Real.one_le_rpow hx.one hn.le) ht.nonneg
    (small_twists ht hx.one hy _)
  refine (h₁.toPsi hx hy ht).mono le_rfl ?_
  have hd : δ ≤ σ/2 := min_le_left ..
  have hd' : δ ≤ 1/10 := min_le_right ..
  have he'' : ε ≤ δ/10 := min_le_left ..
  have hz := ((hx.pow ε).nat 2 hp).mul (hx.pow ε) hp
  exact ((hx.pair (hx.pair (hx.pow (1-σ)) (hz.mul (((hx.pow ν).nat 2 hp).mul
    (hx.pow 0.6) hp) hp)) (hz.mul (hx.pair (hx.pow 0.6) hx.c1) hp)).weaken hx.one
      (by
        push_cast
        rw [← le_sub_iff_add_le,max_le_iff,← le_sub_iff_add_le,max_le_iff,
          max_eq_left (by norm_num : (0:ℝ) ≤ 0.6)]
        exact ⟨⟨by linarith, by linarith⟩,by linarith⟩)).le

end
end
end Collisions.Transfer

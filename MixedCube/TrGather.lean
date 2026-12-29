module

public import MixedCube.TrBins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing nonnegative prices over all positive moduli up to the level -/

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

def level (X η : ℝ) := X^(1/2+η)

theorem gather (hx : Ambient X ε) (hy : 1 ≤ Y) (hu : Y ≤ 2*X) (ha : 0 ≤ A)
    (hf : ∀ q, 0 ≤ F₀ q) (hb : ∀ Q : ℝ, 0 < Q → Q ≤ Y → ∑ q ∈ box Q, F₀ q ≤ A) :
    ∑ q ∈ upto Y, F₀ q ≤ X^ε * A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hx.logs.cover_size 1 hy hu) ha)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum (fun Q hQ => hb Q (cover_pos hQ) (mem_filter.mp hQ).2.2.le))
  refine le_trans ?_ (sum_le_sum (fun Q _ =>
    sum_le_sum_of_subset_of_nonneg (show (upto Y).filter (· ∈ box Q) ⊆ box Q from fun _ h => (mem_filter.mp h).2)
      (fun q _ _ => hf q)))
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hl,hh⟩ := (mem_upto (zero_le_one.trans hy)).mp hq
  obtain ⟨Q,hQ,hq'⟩ := cover_mem hl (by exact_mod_cast hl : (1:ℝ) ≤ q) hh
  exact le_trans (le_of_eq (ite_eq_left hq').symm)
    (single_le_sum (f:=fun r => if q ∈ box r then F₀ q else 0)
      (fun _ _ => by split <;> first | exact hf _ | exact le_rfl) hQ)

theorem level_range (hx : 1 ≤ X) (hl : 0 < η) (hu : η < 1/19200) :
    1 ≤ level X η ∧ level X η ≤ X := by
  exact ⟨Real.one_le_rpow hx (by linarith),(Real.rpow_le_rpow_of_exponent_le hx (by linarith : 1/2+η ≤ 1)).trans_eq (Real.rpow_one X)⟩

namespace SetUp
variable (h₀ : SetUp X ε η μ ν ω z ρ u k)
include h₀
theorem all_whole [Fintype ι] (hi : Fintype.card ι ≤ k)
    (hw : X^ν ≤ W) (hW : W ≤ X^(2*ν)) (ha : ∀ i, Plain X (a₀ i)) :
    ∑ q ∈ upto (level X η), wholePrice X (X^(ω/2)) W ρ (steps X u) a₀ q ≤ X^(1-u) := by
  have hp := h₀.xp
  obtain ⟨hl,hu⟩ := level_range h₀.one h₀.lo h₀.hi
  have hh := gather h₀.toAmbient hl (by linarith) (by positivity : 0 ≤ X^(1-2*u))
    (fun q => whole_nn _ _ _ _ _ _ q) (fun _ hq hQ => h₀.dyad_cost hi hq hQ hw hW ha)
  exact hh.trans (((h₀.pow ε).mul (h₀.pow _) hp).weaken h₀.one (by linarith [h₀.tiny,h₀.pos])).le
end SetUp

end
end
end Collisions.Transfer

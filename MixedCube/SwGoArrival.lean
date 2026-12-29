module

public import MixedCube.SwGoBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Equivalence of the modulus conditions, including both endpoints -/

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

theorem Bridge.arrives (h : Bridge N K L D U E₀ p₃ q r c k e l)
    (hs : Scales N K L D R U E₀) : Arrives N K L D R E₀ p₃ r c k e l := by
  obtain ⟨hg,hc,hb,hl⟩ := h.differs.gate h.cop h.tag.sign h.step (hs.lifts _ h.aux) h.quotient
  have hh := (divide_box hs.ln h.tag.jp).mpr h.last
  have ht := Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp h.cop).2
  exact ⟨(FreeNumerator.mem_upto hs.nonneg).mpr ⟨h.step,gap_le hs h⟩,
    (mem_sheet _).mpr ⟨⟨(divide_box hs.nn h.tag.wp).mpr h.big,h.split,hc⟩,
      (divide_box hs.kn h.tag.ip).mpr h.first⟩,h.pick,mem_filter.mpr
      ⟨mem_product.mpr ⟨h.aux,hh⟩,h.coaux,hb,ht.1.symm,hl⟩,
    (h.differs.openingL h.tag.sign h.step hs.dp.le hh).mpr h.lane,hg⟩

theorem Arrives.bridge (h : Arrives N K L D R E₀ p₃ r c k e l)
    (hs : Scales N K L D R U E₀) (hp : p₃.OK U) :
    ∃ q, Bridge N K L D U E₀ p₃ q r c k e l := by
  obtain ⟨⟨hc,hu,_⟩,hk⟩ := (mem_sheet _).mp h.loc
  obtain ⟨he,h₀⟩ := mem_filter.mp h.col
  obtain ⟨ha,hl⟩ := mem_product.mp he
  obtain ⟨hf,_,hl',_⟩ := h₀
  have hr := ((FreeNumerator.mem_upto hs.nonneg).mp h.step).1
  obtain ⟨_,hg,hk',hm⟩ := h.gate
  have hj : 0 < (jump p₃.b c k l p₃.dir:ℝ) :=
    (mul_pos hs.dp (by positivity : 0 < (r:ℝ))).trans (mem_filter.mp h.cut).2.1
  obtain ⟨q,hq⟩ := exists_differs hp.sign (by exact_mod_cast hj) hm
  have hi := (hq.openingL hp.sign hr hs.dp.le hl).mp h.cut
  have hb := h.out.2.2.2
  exact ⟨q,hp,ha,hi,hf,hr,(divide_box hs.nn hp.wp).mp hc,(divide_box hs.kn hp.ip).mp hk,
    (divide_box hs.ln hp.jp).mp hl,h.out,(hb.symm.mul_right hl'.symm).mul_left
      (hk'.symm.mul_right hg),hu,hq,(hq.meets_iff hp.sign hr (hs.lifts _ ha)).mp hm⟩

end
end
end Collisions.Switch

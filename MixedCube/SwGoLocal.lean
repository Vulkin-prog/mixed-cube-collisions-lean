module

public import MixedCube.SwGoTerms
public import MixedCube.SwGoOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # One fixed common part and residue data -/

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

def selected (p : Badge) (V : ℕ → ℂ) (_r : ℕ) (y : ℕ × ℕ) := V (p.j*y.2)

theorem local_eq (p : Badge) (E₀ : Finset ℕ) (L D : ℝ) (r c k : ℕ) (I : Finset ℕ) (a : ℤ)
    (F G V : ℕ → ℂ) :
    (∑ y ∈ p.eligible E₀ L r, if p.outside c k ∧
        y.2 ∈ openingL (L/p.j) D p.b p.dir r c k ∧ Gate p.b p.baseD r y.1 y.2 c k (p.dir*p.y)
        then output I a F G V p (r,(c,k),y) else 0) =
    (if p.outside c k then F (p.baseD*c)*G (p.i*k) else 0) *
      clipped I (openingL (L/p.j) D p.b p.dir r c k) (p.eligible E₀ L r)
        (selected p V r) p.b p.baseD r (p.dir*p.y) (p.dir*a) (rate p.baseD p.seed p.y a) c k := by
  rw [clipped,mul_sum]
  refine sum_congr rfl ?_
  rintro ⟨e,l⟩ _
  simp only [output,selected,ite_and]
  by_cases hh : Gate p.b p.baseD r e l c k (p.dir*p.y)
  · simp only [hh,ite_true];split_ifs <;> simp
  simp [hh,row,gateTone]

theorem local_price (hp : p₃.OK U) (hn : 0 ≤ N) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hs : E₀ ⊆ box E) (hd : Deck X ε ξ s l' (N/p₃.baseD) (K/p₃.i) (L/p₃.j)
      R H E p₃.baseD p₃.j (p₃.dir*a₁)) (hi : Row H I)
    (hf : ∀ n ∈ box N, ‖F₀ n‖ ≤ (X^ε)^3) (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε)
    (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1) (D : ℝ) :
    ‖∑ z ∈ destinations N K L D R E₀ p₃, output I a₁ F₀ G₀ V₀ p₃ z‖ ≤
      ((X^ε)^3*X^ε) * X^(2*s-1490*ξ) := by
  have hx := hd.xp
  have he (r : ℕ) (_hr : r ∈ upto R) (y : ℕ × ℕ) (hy : y ∈ p₃.eligible E₀ L r) :
      Allowed E (L/p₃.j) p₃.b r y := by
    obtain ⟨hi',_,hb,_,ht⟩ := mem_filter.mp hy
    exact ⟨mem_product.mpr ⟨hs (mem_product.mp hi').1,(mem_product.mp hi').2⟩,hb,ht⟩
  have ha (r : ℕ) (_hr : r ∈ upto R) (y : ℕ × ℕ) (hy : y ∈ p₃.eligible E₀ L r) :
      ‖selected p₃ V₀ r y‖ ≤ 1 :=
    hv _ ((divide_box hl hp.jp).mp (mem_product.mp (mem_filter.mp hy).1).2)
  have hu := hd.top (hd.c2.mul hd.lSize.high hx) (by unfold ppm;linarith [hd.toRegime.width])
  have hm := hd.moving hi he ha (J₄:=openingL (L/p₃.j) D p₃.b p₃.dir)
    (fun r _ z _ => openingL_row hd.lp.le hu ..) (p₃.dir*p₃.y) (rate p₃.baseD p₃.seed p₃.y a₁)
  rw [ordered]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun r _ => (norm_sum_le ..).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨⟨hc,_,_⟩,hk'⟩ := (mem_sheet _).mp hz
  rw [local_eq,norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  split
  · rw [norm_mul]
    exact mul_le_mul (hf _ ((divide_box hn hp.wp).mp hc)) (hg _ ((divide_box hk hp.ip).mp hk'))
      (norm_nonneg _) (by positivity)
  rw [norm_zero];positivity

end
end
end Collisions.Switch

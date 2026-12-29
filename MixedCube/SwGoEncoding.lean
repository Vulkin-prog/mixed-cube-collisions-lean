module

public import MixedCube.SwGoSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Explicit maps in both directions for the change of variables -/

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

abbrev Records := Σ _ : Badge, Destination

def encode : Source → Records
  | (e,q,n,k',l') =>
    let g := n.gcd (k'*l')
    let i := k'.gcd g
    let j := g/i
    let w := partOf n g
    let b := w/g
    let c := n/w
    let k := k'/i
    let l := l'/j
    ⟨⟨i,j,b,c%w,ratioN q c w,orientation b c k l⟩,indexR b c k l q e,(c,k),e,l⟩

def recover : Records → Source
  | ⟨p,r,(c,k),e,l⟩ => (e,indexQ p r c k e l,p.baseD*c,p.i*k,p.j*l)

namespace Bridge
variable (h : Bridge N K L D U E₀ p₃ q r c k e l)
include h


theorem encoding (hd : 0 ≤ D) (he : 0 < e) :
    encode (e,q,p₃.baseD*c,p₃.i*k,p₃.j*l) = ⟨p₃,r,(c,k),e,l⟩ := by
  have hw : p₃.baseD/(p₃.i*p₃.j) = p₃.b := Nat.mul_div_cancel_left _ (Nat.mul_pos h.tag.ip h.tag.jp)
  have hy := ratio_eq h.tag.wp h.split.symm h.tag.right h.quotient
  simp only [encode,h.common,h.subcommon,h.pick.1,hw,Nat.mul_div_cancel_left _ h.tag.wp,
    Nat.mul_div_cancel_left _ h.tag.ip,Nat.mul_div_cancel_left _ h.tag.jp,h.dir_eq hd he,h.r_eq hd he,
    hy,h.pick.2.1]

theorem recovery (he : 0 < e) :
    recover ⟨p₃,r,(c,k),e,l⟩ = (e,q,p₃.baseD*c,p₃.i*k,p₃.j*l) := by
  rw [recover,h.q_eq he]

end Bridge

def records (N K L D U R : ℝ) (E₀ : Finset ℕ) :=
  (labelsAt U).sigma (destinations N K L D R E₀)

end
end
end Collisions.Switch

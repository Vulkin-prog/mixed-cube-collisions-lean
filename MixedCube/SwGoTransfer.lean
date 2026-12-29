module

public import MixedCube.SwGoEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Bijection of the retained and switched sums -/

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
namespace Scales
variable (hs : Scales N K L D R U E₀)
include hs
theorem outgoing (x : Source) (hx : x ∈ sources N K L D U E₀) :
    encode x ∈ records N K L D U R E₀ ∧ recover (encode x) = x := by
  obtain ⟨e,q,n,k,l⟩ := x
  have hh := mem_sources.mp hx
  obtain ⟨p,r,c,k',l',h,rfl,rfl,rfl⟩ := hh.forward hs.nn
  have he := hs.lifts _ h.aux
  rw [h.encoding hs.dp.le he]
  exact ⟨mem_sigma.mpr ⟨(label_iff hs.un).mpr h.tag,mem_dest.mpr (h.arrives hs)⟩,h.recovery he⟩

theorem incoming (y : Records) (hy : y ∈ records N K L D U R E₀) :
    recover y ∈ sources N K L D U E₀ ∧ encode (recover y) = y := by
  obtain ⟨p,r,⟨c,k⟩,e,l⟩ := y
  obtain ⟨hp,hh⟩ := mem_sigma.mp hy
  obtain ⟨q,h⟩ := (mem_dest.mp hh).bridge hs ((label_iff hs.un).mp hp)
  have he := hs.lifts _ h.aux
  rw [h.recovery he]
  exact ⟨mem_sources.mpr (h.live hs.dp.le he),h.encoding hs.dp.le he⟩

theorem transport {M : Type*} [AddCommMonoid M] (f : Source → M) (g : Badge → Destination → M)
    (hu : ∀ (p : Badge) q r c k e l, Bridge N K L D U E₀ p q r c k e l →
      f (e,q,p.baseD*c,p.i*k,p.j*l) = g p (r,(c,k),e,l)) :
    ∑ x ∈ sources N K L D U E₀, f x =
      ∑ p ∈ labelsAt U, ∑ z ∈ destinations N K L D R E₀ p, g p z := by
  rw [sum_sigma']
  refine sum_nbij' encode recover (fun x hx => (hs.outgoing x hx).1)
    (fun y hy => (hs.incoming y hy).1) (fun x hx => (hs.outgoing x hx).2)
    (fun y hy => (hs.incoming y hy).2) ?_
  rintro ⟨e,q,n,k,l⟩ hx
  obtain ⟨p,r,c,k',l',h,rfl,rfl,rfl⟩ := (mem_sources.mp hx).forward hs.nn
  rw [h.encoding hs.dp.le (hs.lifts _ h.aux)]
  exact hu p q r c k' e l' h

end Scales

end
end
end Collisions.Switch

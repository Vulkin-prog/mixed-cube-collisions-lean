module

public import MixedCube.SwGoBadge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Index sets on the two sides of the modulus switch -/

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

abbrev Source := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Destination := ℕ × (ℕ × ℕ) × ℕ × ℕ

def retained (U : ℝ) (n k l : ℕ) : Prop :=
  n ≠ k*l ∧ (partOf n (n.gcd (k*l)):ℝ) ≤ U

structure Live (N K L D U : ℝ) (E₀ : Finset ℕ) (e q n k l : ℕ) : Prop where
  lift : e ∈ E₀
  lane : q ∈ lanes D e
  large : n ∈ box N
  first : k ∈ box K
  last : l ∈ box L
  unit : n.Coprime (q*e)
  mod : n ≡ k*l [MOD q*e]
  keep : retained U n k l

def sources (N K L D U : ℝ) (E₀ : Finset ℕ) :=
  (E₀ ×ˢ upto (4*D) ×ˢ box N ×ˢ box K ×ˢ box L).filter fun z =>
    z.2.1 ∈ lanes D z.1 ∧ z.2.2.1.Coprime (z.2.1*z.1) ∧
    z.2.2.1 ≡ z.2.2.2.1*z.2.2.2.2 [MOD z.2.1*z.1] ∧ retained U z.2.2.1 z.2.2.2.1 z.2.2.2.2

theorem mem_sources : (e,q,n,k,l) ∈ sources N K L D U E₀ ↔ Live N K L D U E₀ e q n k l := by
  simp only [sources,mem_filter,mem_product]
  exact ⟨fun ⟨⟨he,_,hn,hk,hl⟩,hq,hu,hm,h⟩ => ⟨he,hq,hn,hk,hl,hu,hm,h⟩,fun h =>
    ⟨⟨h.lift,(mem_filter.mp h.lane).1,h.large,h.first,h.last⟩,h.lane,h.unit,h.mod,h.keep⟩⟩

def Badge.outside (p : Badge) (c k : ℕ) :=
  partOf (p.baseD*c) (p.i*p.j) = p.baseD ∧ c%p.baseD = p.seed ∧ k.Coprime p.j ∧ k.Coprime p.b

def Badge.inside (p : Badge) (e r l : ℕ) :=
  e.Coprime p.baseD ∧ p.b.Coprime r ∧ l.Coprime p.b ∧ l.Coprime (r*e)

def Badge.eligible (p : Badge) (E₀ : Finset ℕ) (L : ℝ) (r : ℕ) :=
  (E₀ ×ˢ box (L/p.j)).filter fun z => p.inside z.1 r z.2

structure Arrives (N K L D R : ℝ) (E₀ : Finset ℕ) (p : Badge) (r c k e l : ℕ) : Prop where
  step : r ∈ upto R
  loc : (c,k) ∈ sheet (N/p.baseD) (K/p.i) p.baseD r
  out : p.outside c k
  col : (e,l) ∈ p.eligible E₀ L r
  cut : l ∈ openingL (L/p.j) D p.b p.dir r c k
  gate : Gate p.b p.baseD r e l c k (p.dir*p.y)

def destinations (N K L D R : ℝ) (E₀ : Finset ℕ) (p : Badge) :=
  ((upto R) ×ˢ (box (N/p.baseD) ×ˢ box (K/p.i)) ×ˢ E₀ ×ˢ box (L/p.j)).filter
    fun z => Arrives N K L D R E₀ p z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2

theorem mem_dest : (r,(c,k),e,l) ∈ destinations N K L D R E₀ p₃ ↔
    Arrives N K L D R E₀ p₃ r c k e l := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨mem_product.mpr ⟨h.step,mem_product.mpr ⟨mem_product.mpr
      ⟨((mem_sheet _).mp h.loc).1.1,((mem_sheet _).mp h.loc).2⟩,(mem_filter.mp h.col).1⟩⟩,h⟩⟩

theorem divide_box (hn : 0 ≤ N) (hw : 0 < w) : c ∈ box (N/w) ↔ w*c ∈ box N := by
  rw [mem_box (by positivity),mem_box hn,Nat.cast_mul,mul_comm (w:ℝ),
    div_lt_iff₀ (by positivity : 0 < (w:ℝ)),← mul_div_assoc,le_div_iff₀ (by positivity)]

end
end
end Collisions.Switch

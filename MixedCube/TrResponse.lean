module

public import MixedCube.TrLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Exact decomposition at an endpoint chosen after the class and modulus -/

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

def response (f : Fn) (W y : ℝ) (q c : ℕ) :=
  error (probe (upto y) f) W q c

theorem response_eq (f : Fn) (W y : ℝ) (q c : ℕ) :
    response f W y q c = ∑ n ∈ upto y, (f n:ℂ)*chiDelta W q c n := rfl

variable [Fintype ι]

def complete (ι : Type*) [Fintype ι] (X ρ y : ℝ) (h : ℕ) :=
  (grid ι X h).filter (Whole X ρ y h)

theorem complete_mono (hy : y ≤ X) : complete ι X ρ y h ⊆ complete ι X ρ X h := by
  intro t ht
  obtain ⟨ht,hl,hr,hu⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,hl,hr,hu.trans hy⟩

theorem mesh_split (h₀ : Mesh X H ρ k h) (hl : 0 ≤ y) (hy : y ≤ X)
    (a : ι → Fn) (W : ℝ) (q c : ℕ) :
    response (∏ i, a i) W y q c =
      (∑ t ∈ complete ι X ρ y h, response (tile h t a) W X q c) +
      error (onSet (upto y) (fun n => (scrap X ρ y h a n:ℂ))) W q c := by
  have he (t : ι → ℝ × ℕ) (ht : t ∈ complete ι X ρ y h) :
      response (tile h t a) W X q c = response (tile h t a) W y q c := by
    have hs : upto y ⊆ upto X := Ioc_subset_Ioc_right (Nat.floor_mono hy)
    symm
    refine sum_subset hs fun n hn hi => ?_
    have hz : tile h t a n = 0 := by
      by_contra hu
      exact hi ((mem_upto hl).mpr ⟨((mem_upto h₀.xp.le).mp hn).1,
        (tile_support h₀.hp (mem_filter.mp ht).1 hu).2.1.trans (mem_filter.mp ht).2.2.2⟩)
    simp only [hz,Complex.ofReal_zero,zero_mul]
  rw [sum_congr rfl he]
  simp only [response_eq,error,onSet_apply]
  rw [sum_comm (s:=complete ι X ρ y h),← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hu := ((mem_upto hl).mp hn).2.trans hy
  rw [← sum_mul,← add_mul,← Complex.ofReal_sum,← Complex.ofReal_add,exact_tiles h a hu,
    scrap,complete,sum_filter_add_sum_filter_not]

end
end
end Collisions.Transfer

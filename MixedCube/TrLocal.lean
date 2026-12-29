module

public import MixedCube.TrEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform cost of the two incomplete ends -/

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

def edgeCost (H A : ℝ) (q : ℕ) := (1+tau q^2)*((1+H/q)*A)

theorem edge_nn (hh : 0 ≤ H) (ha : 0 ≤ A) (q : ℕ) : 0 ≤ edgeCost H A q := by
  unfold edgeCost;positivity

theorem ends_price (hq : 0 < q) (hc : c.Coprime q) (hy : 0 ≤ y) (hh : 0 ≤ H) (ha : 0 ≤ A)
    (hu : ∀ i ∈ upto y, ‖α i‖ ≤ A)
    (hv : ∀ i ∈ upto y, α i ≠ 0 → (i:ℝ) ≤ H ∨ y-(i:ℝ) ≤ H) (W : ℝ) :
    ‖error (onSet (upto y) α) W q c‖ ≤ 2*edgeCost H A q := by
  let J := (upto y).filter fun i => α i ≠ 0
  have he : onSet (upto y) α = onSet J α := by
    ext g
    simp only [onSet_apply]
    symm
    exact sum_subset (filter_subset ..) fun i hi ho => by
      rw [not_not.mp (fun h => ho (mem_filter.mpr ⟨hi,h⟩)),zero_mul]
  let I₁ := J.filter fun (i:ℕ) => (i:ℝ) ≤ H
  let I₂ := J.filter fun (i:ℕ) => ¬(i:ℝ) ≤ H
  have hs : span I₁ H := by
    intro i hi j _
    exact (sub_le_self _ (by positivity)).trans (mem_filter.mp hi).2
  have ht : span I₂ H := by
    intro i hi j hj
    obtain ⟨hj',hl⟩ := mem_filter.mp hj
    have hh := (hv _ (mem_filter.mp hj').1 (mem_filter.mp hj').2).resolve_left hl
    have hv' := ((mem_upto hy).mp (mem_filter.mp (mem_filter.mp hi).1).1).2
    linarith
  have hz : error (onSet J α) W q c =
      error (onSet I₁ α) W q c + error (onSet I₂ α) W q c :=
    (sum_filter_add_sum_filter_not J (fun i => (i:ℝ) ≤ H) (fun i => α i*chiDelta W q c i)).symm
  rw [he,hz,two_mul]
  exact (norm_add_le ..).trans (add_le_add
    (local_price hq hc hh hs ha (fun _ hi => hu _ (mem_filter.mp (mem_filter.mp hi).1).1) W)
    (local_price hq hc hh ht ha (fun _ hi => hu _ (mem_filter.mp (mem_filter.mp hi).1).1) W))

end
end
end Collisions.Transfer

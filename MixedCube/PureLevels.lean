module

public import MixedCube.OrientedBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Exact orders survive either orientation and control all nonzero terms -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {P : α → ι → ZMod p} {Q : β → ι → ZMod q} {e : Equiv.Perm α}
    {U : ι → ZMod p → ℂ} {V : ι → ZMod q → ℂ} {ν : ι → ZMod q}
    {s : ι → ℕ} {u₀ : ℕ → ℝ}

variable {E₀ : Set (ZMod p → ℂ)} {atoms : ι → Set (ZMod p → ℂ)} {price : ι → ℝ}
    {z : α → ZMod p} {orientation : ι → ℕ}
    {U₀ : ℕ → ZMod p → ℂ} {atomSet : ℕ → Set (ZMod p → ℂ)}
    {price₀ : ℕ → ℝ}

variable [NeZero q] {V₀ : ZMod q → ℂ}


structure Pure (B : ℝ) (l k : ℕ) (V : ZMod q → ℂ) : Prop extends Thin B V where
  level : ∀ ξ, ft V ξ ≠ 0 → addOrderOf (l • ξ) = k

theorem cost_star (V : ZMod q → ℂ) : cost (star V) = cost V := by
  simp only [cost,ft_conjugate,norm_star]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl

theorem Pure.starred (hv : Pure B l k V₀) : Pure B l k (star V₀) := by
  constructor
  · constructor
    · exact (cost_star _).trans_le hv.mass
    intro ξ he
    rw [ft_conjugate,star_ne_zero] at he
    simpa only [addOrderOf_neg] using hv.order _ he
  intro ξ he
  rw [ft_conjugate,star_ne_zero] at he
  simpa only [smul_neg,addOrderOf_neg] using hv.level _ he

theorem Pure.oriented (hv : Pure B l k V₀) (j : ℕ) :
    Pure B l k (fun x => conjugationPower j (V₀ x)) := by
  induction j with
  | zero => exact hv
  | succ j ih => exact ih.starred

theorem diagonal_levels {s : Fin 4 → ℕ} {V : Fin 4 → ZMod q → ℂ}
    (hv : ∀ i, Pure B l (s i) (V i)) {o : Fin 4 → ℕ} (he : mixed (diagonal q) o V ≠ 0) :
    Repeated 2 s := by
  obtain ⟨ν,hν,h⟩ := (diagonal_bridge 1 q 0).resonant he
  apply order_two (ξ := fun i => l • ν i)
  · rw [← smul_sum,hν,smul_zero]
  exact fun i => ((hv i).oriented (o i)).level _ (h i)

theorem corner_levels {s : Vertex → ℕ} {V : Vertex → ZMod q → ℂ}
    (hv : ∀ i, Pure B 1 (s i) (V i)) {o : Vertex → ℕ} (he : mixed (cornerAt q) o V ≠ 0) :
    Repeated 4 s := by
  obtain ⟨ν,hν,h⟩ := (cube_bridge (p := 1) (q := q) (X := 0)
    (by norm_num) le_rfl).resonant he
  exact hν.four fun i => by simpa only [one_smul] using ((hv i).oriented (o i)).level _ (h i)

end
end
end Collisions.Separate

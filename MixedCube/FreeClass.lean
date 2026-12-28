module

public import MixedCube.ConductorAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The bound with arbitrary free numerator survives conductor projection -/

namespace Collisions.Projection
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

variable [NeZero q]

def line (G : ℕ → ℂ) (I : Finset ℕ) (c k : ℕ) (χ : DC q) :=
  ∑ n ∈ I, G n * (zeta c n χ * coef χ k)

omit [NeZero q] in
theorem line_sum (G : ℕ → ℂ) (I : Finset ℕ) (c k : ℕ) (S : Finset (DC q)) :
    ∑ χ ∈ S, line G I c k χ = ∑ n ∈ I, G n * project S (zeta c n) k := by
  simp only [line,project,mul_sum]
  exact sum_comm

theorem line_all (hc : c.Coprime q) (G : ℕ → ℂ) (I : Finset ℕ) (k : ℕ) :
    ∑ χ : DC q, line G I c k χ = Ksum G q ((c:ℤ)*k) I := by
  rw [line_sum]
  simp only [complete hc,Ksum,Int.cast_mul,Int.cast_natCast]

theorem line_bound (hc : c.Coprime q) (hk : k ∈ highSet D q) (hi : Segment N I)
    (G : ℕ → ℂ) : Bounded (line (q := q) G I c k) (freeMax G N D q) := by
  intro y
  let t := (c:ZMod q)*y.val⁻¹
  have ht : t.val.Coprime q := (ZMod.isUnit_iff_coprime ..).mp (by
    rw [ZMod.natCast_zmod_val]
    exact (FreeNumerator.unit_nat hc).mul (FreeNumerator.unit_inv y.isUnit))
  have he (χ : DC q) : line G I c k χ * χ y.val = line G I t.val k χ := by
    rw [line,line,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [zeta,zeta,ZMod.natCast_zmod_val]
    unfold t
    rw [map_mul,PrimeVariance.char_inv _ _ y.isUnit,map_mul,starRingEnd_self_apply]
    ring
  simp_rw [he,line_all ht]
  exact FreeNumerator.Bands.free_at (NeZero.pos _) ht hk hi G

def remainder (q c k : ℕ) (D : ℝ) (I : Finset ℕ) (G : ℕ → ℂ) :=
  (∑ χ : DC q, line G I c k χ) - ∑ χ ∈ pool (upto D) q, line G I c k χ

theorem high_line (hc : c.Coprime q) (hk : k ∈ highSet D q) (hi : Segment N I)
    (G : ℕ → ℂ) :
    ‖remainder q c k D I G‖ ≤ (1+(q.divisors.card:ℝ)^2)*freeMax G N D q := by
  have hh := (line_bound hc hk hi G).pool_bound (upto D)
  rw [remainder,add_mul,one_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ hh)
  rw [line_all hc]
  exact FreeNumerator.Bands.free_at (NeZero.pos _) hc hk hi G

theorem low_line (h : (denom q k:ℝ) ≤ D) (I : Finset ℕ) (c : ℕ) (G : ℕ → ℂ) :
    remainder q c k D I G = 0 := by
  rw [remainder,sub_eq_zero]
  symm
  refine sum_subset (subset_univ _) ?_
  intro χ _ hn
  have he : coef χ k = 0 := by
    by_contra ht
    apply hn
    rw [mem_pool,mem_pos (Nat.pos_of_ne_zero χ.conductor_ne_zero)]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd (den_pos (NeZero.pos _) _) (FreeNumerator.Conduct.support ht))).trans h
  simp [line,he]

end
end
end Collisions.Projection

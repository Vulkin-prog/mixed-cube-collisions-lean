module

public import MixedCube.LargePairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The two moduli and the two short arguments of a square -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def grid (I : Finset ℕ) (N : ℝ) : Finset Quad := (I ×ˢ I) ×ˢ (box N ×ˢ box N)

def off (I : Finset ℕ) (N W : ℝ) := (grid I N).filter
    (fun z => W < (z.1.1.gcd z.1.2:ℝ))

def onGrid (I : Finset ℕ) (N W : ℝ) := (grid I N).filter
    (fun z => (z.1.1.gcd z.1.2:ℝ) ≤ W)

def del (a : ℤ) (W : ℝ) (z : Quad) := shift z.2.1 (chiDelta W z.1.1 (target a z.1.1)) *
  shift z.2.2 (chiDelta W z.1.2 (target a z.1.2))

def detect (a : ℤ) (z : Quad) := shift z.2.1 (rawTest z.1.1 (target a z.1.1)) *
  shift z.2.2 (rawTest z.1.2 (target a z.1.2))

def core (P : Test) (a : ℤ) (z : Quad) := centre P (z.1.1*z.1.2) (detect a z)

variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}

theorem mem_grid : w₀ ∈ grid I N ↔ (w₀.1.1 ∈ I ∧ w₀.1.2 ∈ I) ∧
    w₀.2.1 ∈ box N ∧ w₀.2.2 ∈ box N := by simp only [grid,mem_product]

theorem off_sum {K : Type*} [AddCommMonoid K] (I : Finset ℕ) (N W : ℝ) (f : Quad → K) :
    ∑ z ∈ off I N W, f z =
      ∑ q ∈ I, ∑ u ∈ box N, ∑ d ∈ big W q I, ∑ v ∈ box N, f ((q,d),u,v) := by
  simp only [off,grid,sum_filter,sum_product,big]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp_all

theorem norm_delta (a : ℤ) (W : ℝ) (m u q : ℕ) :
    ‖chiDelta W q (target a q) (u*m)‖ ≤ ind a m u q + proj a W m u q := by
  unfold ind proj low
  simpa only [sub_sub_cancel] using norm_sub_le (rawTest q (target a q) (u*m))
    (rawTest q (target a q) (u*m) - chiDelta W q (target a q) (u*m))

theorem Dyad.off (h : Dyad a I Q N W Z) (hm : At a m N Z) :
    ∑ z ∈ Marked.off I N W, ‖del a W z m‖ ≤ 36 * Z^7 * N^2 / W := by
  rw [off_sum]
  refine le_trans ?_ (h.large_sum hm)
  refine sum_le_sum fun q _ => sum_le_sum fun u _ => sum_le_sum fun d _ =>
    sum_le_sum fun v _ => ?_
  rw [del,Pi.mul_apply,norm_mul]
  exact mul_le_mul (norm_delta a W m u q) (norm_delta a W m v d) (norm_nonneg _)
    (add_nonneg ind_nonneg proj_nonneg)

end
end
end Collisions.Marked

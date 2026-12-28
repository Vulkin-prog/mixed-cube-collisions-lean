module

public import MixedCube.SquareTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Testing a finitely supported weight against discrepancies and dilations -/

namespace Collisions.Progressions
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

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

abbrev Test := (ℕ → ℂ) →ₗ[ℂ] ℂ

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

def test (s : Finset ι) (u : ι → ℕ) (v : ι → ℂ) : Test where
  toFun g := ∑ i ∈ s, v i * g (u i)
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem test_apply (g : ℕ → ℂ) : test s u₀ v₁ g = ∑ i ∈ s, v₁ i * g (u₀ i) := rfl

def weighted (P : Test) (F : ℕ → ℂ) : Test where
  toFun g := P (F*g)
  map_add' _ _ := by rw [mul_add,map_add]
  map_smul' r G := by rw [mul_smul_comm,map_smul];rfl

theorem weighted_apply (g : ℕ → ℂ) : weighted P F g = P (fun n => F n * g n) := rfl

def error (P : Test) (W : ℝ) (q c : ℕ) := P (chiDelta W q c)

def common (P : Test) (a : ℤ) (b : ℕ) (W : ℝ) (m : ℕ) :=
  if IsCoprime (m:ℤ) a ∧ b.Coprime m then
    ‖P (fun n => chiDelta W m (target a m) (b*n))‖ else 0

def part (P : Test) (W : ℝ) (q : ℕ) (r : Finset ℕ) :=
  ⨆ c : ℕ, if c ∈ r then ‖error P W q c‖ else 0

def price (P : Test) (U W : ℝ) (q : ℕ) :=
  part P W q (Classes q U)

def cost (P : Test) (U W Q : ℝ) := ∑ q ∈ box Q, price P U W q

theorem common_nn (P : Test) (a : ℤ) (b : ℕ) (W : ℝ) (m : ℕ) :
    0 ≤ common P a b W m := by unfold common;split <;> positivity

theorem part_le (hA : 0 ≤ A) (he : ∀ c ∈ I, ‖error P W q c‖ ≤ A) : part P W q I ≤ A := by
  refine ciSup_le fun i => ?_
  split
  next h => exact he _ h
  exact hA

theorem part_bdd (P : Test) (W : ℝ) (q : ℕ) (I : Finset ℕ) :
    BddAbove (Set.range (fun i => if i ∈ I then ‖error P W q i‖ else 0)) := by
  refine ⟨∑ i ∈ I, ‖error P W q i‖,?_⟩
  rintro _ ⟨i,rfl⟩
  dsimp only
  split
  next h => exact single_le_sum (f:=fun i => ‖error P W q i‖) (fun _ _ => norm_nonneg _) h
  exact sum_nonneg fun _ _ => norm_nonneg _

theorem le_part (hc : c ∈ I) : ‖error P W q c‖ ≤ part P W q I := by
  simpa only [part,ite_eq_left hc] using le_ciSup (part_bdd P W q I) c

theorem part_nn (P : Test) (W : ℝ) (q : ℕ) (I : Finset ℕ) : 0 ≤ part P W q I :=
  (show 0 ≤ if 0 ∈ I then ‖error P W q 0‖ else 0 by split <;> positivity).trans
    (le_ciSup (part_bdd P W q I) 0)

theorem price_mono (h : U ≤ V) : price P U W q ≤ price P V W q :=
  part_le (part_nn ..) fun _ hc => le_part (class_mono h hc)

end
end
end Collisions.Progressions

module

public import MixedCube.RectangleTheorem
public import FreeNumerator.BoxBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Finite tests for arithmetic functions -/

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

def probe (I : Finset ℕ) (f : Fn) := onSet I (fun i => (f i:ℂ))

theorem probe_apply (I : Finset ℕ) (f : Fn) (u : ℕ → ℂ) :
    probe I f u = ∑ n ∈ I, (f n:ℂ)*u n := rfl

def Holds (I : Finset ℕ) (f : Fn) : Prop :=
  (∀ n ∈ I, 0 < n) ∧ ∀ n : ℕ, f n ≠ 0 → n ∈ I

def Realizes (T : Test) (f : Fn) := ∃ I, Holds I f ∧ T = probe I f

theorem one_realizes : Realizes atOne 1 := by
  refine ⟨{1},⟨by simp,fun n hn => ?_⟩,?_⟩
  · rw [ArithmeticFunction.one_apply] at hn
    split at hn <;> simp_all
  ext u
  simp [probe_apply]

theorem Holds.outside (h : Holds I f) (hn : n ∉ I) : f n = 0 := not_not.mp (mt (h.2 n) hn)

theorem Realizes.eval (ht : Realizes T f) (hI : ∀ n : ℕ, f n ≠ 0 → n ∈ I) :
    T = probe I f := by
  obtain ⟨J,hJ,rfl⟩ := ht
  ext u
  rw [probe_apply,probe_apply]
  refine Eq.trans (sum_subset (subset_union_left (s₂:=I)) ?_)
    (sum_subset (subset_union_right (s₁:=J)) ?_).symm
  · exact fun n _ hn => by rw [hJ.outside hn,Complex.ofReal_zero,zero_mul]
  exact fun n _ hn => by rw [not_not.mp (mt (hI n) hn),Complex.ofReal_zero,zero_mul]

end
end
end Collisions.Transfer

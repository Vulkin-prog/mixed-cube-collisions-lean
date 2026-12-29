module

public import MixedCube.TrRealize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Multiplication of represented arithmetic functions -/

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

theorem nz_factor (hn : (f*g) n ≠ 0) : ∃ a b : ℕ, a*b = n ∧ f a ≠ 0 ∧ g b ≠ 0 := by
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨⟨a,b⟩,hp,hh⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact ⟨a,b,(Nat.mem_divisorsAntidiagonal.mp hp).1,left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩

theorem joined_fn (hf : Holds I f) (hg : Holds J g) (hn : 0 < n) :
    joined I J (fun i => (f i:ℂ)) (fun j => (g j:ℂ)) n = ((f*g) n:ℂ) := by
  rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,joined]
  simp only [Complex.ofReal_mul]
  have hs : fibers I J n ⊆ n.divisorsAntidiagonal :=
    fun p hp => Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,hn.ne'⟩
  refine sum_subset hs fun z hz hn' => ?_
  by_cases ha : f z.1 = 0
  · rw [ha,Complex.ofReal_zero,zero_mul]
  have hb : g z.2 = 0 := by
    by_contra hb
    exact hn' (mem_filter.mpr ⟨mem_product.mpr ⟨hf.2 _ ha,hg.2 _ hb⟩,
      (Nat.mem_divisorsAntidiagonal.mp hz).1⟩)
  rw [hb,Complex.ofReal_zero,mul_zero]

theorem Realizes.mul (ht : Realizes T₁ f) (hu : Realizes T₂ g) :
    Realizes (combine T₁ T₂) (f*g) := by
  obtain ⟨I,hf,rfl⟩ := ht
  obtain ⟨J,hg,rfl⟩ := hu
  have hp (n : ℕ) (hn : n ∈ (I ×ˢ J).image mult) : 0 < n := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    exact Nat.mul_pos (hf.1 _ (mem_product.mp hz).1) (hg.1 _ (mem_product.mp hz).2)
  refine ⟨_,⟨hp,?_⟩,?_⟩
  · intro n hn
    obtain ⟨a,b,he,ha,hb⟩ := nz_factor hn
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨hf.2 _ ha,hg.2 _ hb⟩,he⟩
  unfold probe
  rw [joined_eq]
  exact onSet_congr fun n hn => joined_fn hf hg (hp n hn)

end
end
end Collisions.Transfer

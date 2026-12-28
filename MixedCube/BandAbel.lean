module

public import MixedCube.StepVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Removing a two-parameter Fourier multiplier by summation by parts -/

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
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}
open Progressions (Thin large_squares)
open Progressions (pair pair_apply common)
variable {Λ : ℕ → ℂ}
open FreeNumerator (e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e phase_add phase_sub phase_neg
  phase_norm phase_nat_mul)
variable {s₁ s₂ : ℤ} {T₁ T₂ : Finset ℤ} {n₀ j₀ j₁ k₀ l₀ a₀ t₀' : ℕ}

def slice (n i : ℕ) := (band n).filter (fun s : ℤ => i < (s+n).toNat)

def inc (g : ℤ → ℂ) (n i : ℕ) := g (i-n+1) - g (i-n)

theorem telescope (g : ℤ → ℂ) (hs : s ∈ band n) :
    g s = g (-n) + ∑ i ∈ range (2*n), if i < (s+n).toNat then inc g n i else 0 := by
  rw [← sum_filter]
  rw [mem_band] at hs
  have he : (range (2*n)).filter (fun i => i < (s+n).toNat) = range (s+n).toNat := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he]
  have hh := sum_range_sub (fun i : ℕ => g ((i:ℤ)-n)) (s+n).toNat
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_sub,
    show (((s+n).toNat:ℤ)-n) = s by omega,add_sub_right_comm] at hh
  unfold inc
  rw [hh]
  ring

theorem by_parts (f g : ℤ → ℂ) (n : ℕ) :
    ∑ s ∈ band n, g s * f s =
      g (-n) * ∑ s ∈ band n, f s + ∑ i ∈ range (2*n), inc g n i * ∑ s ∈ slice n i, f s := by
  simp only [slice,sum_filter,mul_sum]
  rw [sum_comm (s:=range (2*n)),← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  conv_lhs => lhs;rw [telescope g hs]
  simp only [add_mul,sum_mul,ite_mul,zero_mul,mul_ite,mul_zero]

def PartialBound (S : Finset ι) (p : ι → κ) (n : ℕ) (f : ι → ℤ → ℂ) (B : ℝ) :=
  ∀ (T : Finset ℤ), T ⊆ band n → ∀ b : κ → ℂ, (∀ z ∈ S, ‖b (p z)‖ ≤ 1) →
    ‖∑ z ∈ S, b (p z) * ∑ s ∈ T, f z s‖ ≤ B

variable {p₀ : ι → κ} {f₀ : ι → ℤ → ℂ}

theorem PartialBound.scale (hb : PartialBound E p₀ n f₀ B)
    (ht : T₁ ⊆ band n) (b : κ → ℂ) (ha : 0 < A) (h : ∀ z ∈ E, ‖b (p₀ z)‖ ≤ A) :
    ‖∑ z ∈ E, b (p₀ z) * ∑ s ∈ T₁, f₀ z s‖ ≤ A * B := by
  have hi := hb T₁ ht (fun i => b i / A) (fun z hz => by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ha.le,div_le_one ha]
    exact h z hz)
  simp only [div_mul_eq_mul_div,← sum_div,norm_div,Complex.norm_real,Real.norm_of_nonneg ha.le] at hi
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp hi

theorem PartialBound.variation (hb : PartialBound E p₀ n f₀ B)
    (g : κ → ℤ → ℂ) (ha : 0 < A) (hc : 0 < C)
    (hg : ∀ z ∈ E, ‖g (p₀ z) (-n)‖ ≤ A)
    (hd : ∀ z ∈ E, ∀ i, ‖inc (g (p₀ z)) n i‖ ≤ C) :
    ‖∑ z ∈ E, ∑ s ∈ band n, g (p₀ z) s * f₀ z s‖ ≤ (A + 2*n*C)*B := by
  simp only [by_parts,sum_add_distrib]
  rw [sum_comm (t:=range (2*n)),add_mul,mul_assoc]
  refine (norm_add_le ..).trans (add_le_add (hb.scale (Subset.refl _) (fun i => g i (-n))
    ha hg) ?_)
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => C*B) (fun i _ =>
    hb.scale (T₁:=slice n i) (filter_subset _ _) (fun v => inc (g v) n i)
      hc (fun z hz => hd z hz i))).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,Nat.cast_ofNat]

end
end
end Collisions.Marked

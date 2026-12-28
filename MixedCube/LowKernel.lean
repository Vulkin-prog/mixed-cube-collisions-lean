module

public import MixedCube.LevelPair
public import MixedCube.ClassSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Inverting the short conductor sum -/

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
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n h g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)

variable [NeZero q]

theorem sum_lifts [NeZero d] (hd : d ∣ q) (f : DC q → ℂ) :
    ∑ χ : DC q with χ.conductor ∣ d, f χ =
      ∑ ψ : DC d, f (changeLevel hd ψ) := by
  symm
  refine sum_bij (fun ψ _ => changeLevel hd ψ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ψ _
    exact mem_filter.mpr ⟨mem_univ _,(ψ.conductor_changeLevel hd).symm ▸
      ψ.conductor_dvd_level⟩
  · intro ψ _ ψ' _ he
    exact changeLevel_injective hd he
  intro χ hχ
  obtain ⟨_,ψ,h⟩ := (χ.mem_conductorSet_iff_conductor_dvd hd).mpr (mem_filter.mp hχ).2
  exact ⟨ψ,mem_univ _,h.symm⟩

def cut (q d c n : ℕ) := if n.Coprime q then rawTest d c n else 0

theorem sum_kernel (hd : d ∣ q) (hc : c.Coprime q) (n : ℕ) :
    ∑ χ : DC q with χ.conductor ∣ d, zeta c n χ =
      (d.totient:ℂ) * cut q d c n := by
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos _)).ne'⟩
  rw [sum_lifts hd]
  by_cases hn : n.Coprime q
  · simp only [zeta,lifted,ite_eq_left hc,ite_eq_left hn,cut,rawTest,
      FreeNumerator.Conduct.all_char (hc.of_dvd_right hd),mul_ite,mul_one,mul_zero]
  simp only [zeta,lifted,ite_eq_right hn,cut,mul_zero,sum_const_zero]

def low (W : ℝ) (q c n : ℕ) := rawTest q c n - chiDelta W q c n

theorem low_eq (hc : c.Coprime q) (W : ℝ) (n : ℕ) :
    low W q c n = (q.totient:ℂ)⁻¹ *
      ∑ f ∈ q.divisors.filter (fun f : ℕ => (f:ℝ) ≤ W),
        ∑ i ∈ f.divisors, Bilinear.mu i * ((f/i).totient:ℂ) * cut q (f/i) c n := by
  have hh (χ : DC q) (_ : χ ∈ univ) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩
  unfold low chiDelta rawTest
  rw [sub_sub_cancel,sum_filter,← sum_fiberwise_of_maps_to hh,sum_filter]
  refine congrArg _ (sum_congr rfl fun f hf => ?_)
  by_cases h : (f:ℝ) ≤ W
  · rw [ite_eq_left h]
    refine Eq.trans (b := ∑ χ : DC q with χ.conductor = f, zeta c n χ)
      (sum_congr rfl fun χ hχ => ite_eq_left (by rw [(mem_filter.mp hχ).2];exact h)) ?_
    have he : (∑ χ : DC q with χ.conductor = f, zeta c n χ) =
        ∑ i ∈ f.divisors, Bilinear.mu i * ∑ χ : DC q with χ.conductor ∣ f/i, zeta c n χ := by
      simp only [sum_filter,mul_sum]
      rw [sum_comm (s := f.divisors)]
      refine sum_congr rfl fun χ _ => ?_
      have hi := congrArg (fun y : ℂ => y*zeta c n χ) (Projection.exact_kernel hf χ)
      simpa only [sum_mul,ite_mul,zero_mul,one_mul,mul_ite,mul_zero] using hi
    rw [he]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_kernel (dvd_trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hi))
      (Nat.dvd_of_mem_divisors hf)) hc,mul_assoc]
  rw [ite_eq_right h]
  exact sum_eq_zero fun χ hχ => ite_eq_right (by rw [(mem_filter.mp hχ).2];exact h)

end
end
end Collisions.Marked

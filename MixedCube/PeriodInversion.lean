module

public import MixedCube.DiscreteWeight
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Discrete inversion on a centred set of integer representatives -/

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

def reps (q : ℕ) [NeZero q] := (univ : Finset (ZMod q)).image ZMod.valMinAbs

def wave (q : ℕ) (s : ℤ) := tone (-(s:ℝ)/q)

def step (P : Test) (q : ℕ) (s : ℤ) := P (wave q s) / q

def harmonic (P : Test) (q c : ℕ) (s : ℤ) :=
  step P q s * FreeNumerator.e q (s*c)

theorem wave_eq (q : ℕ) (s : ℤ) (m : ℕ) : wave q s m = FreeNumerator.e q (-(s*m)) := by
  simp only [wave,tone,FreeNumerator.e,Int.cast_neg,Int.cast_mul,Int.cast_natCast]
  congr 1
  ring

theorem wave_zero (q : ℕ) : wave q 0 = 1 := by ext m;simp [wave_eq]

variable [NeZero q]

theorem card_reps : (reps q).card = q := by
  rw [reps,card_image_of_injective _ ZMod.injective_valMinAbs,card_univ,ZMod.card]

theorem mem_reps : s ∈ reps q ↔ s*2 ∈ Set.Ioc (-(q:ℤ)) q := by
  simp only [reps,mem_image,mem_univ,true_and,ZMod.valMinAbs_spec,exists_eq_left]

theorem raw_inversion (c : ℕ) :
    rawTest q c = (q:ℂ)⁻¹ • ∑ s ∈ reps q, FreeNumerator.e q (s*c) • wave q s := by
  ext m
  have hp := NeZero.pos q
  have he (z : ZMod q) :
      FreeNumerator.e q (z.valMinAbs*c) * wave q z.valMinAbs m =
        ZMod.stdAddChar (z*((c:ZMod q)-(m:ZMod q))) := by
    rw [wave_eq,← e_add,e_std hp,Int.cast_add,Int.cast_neg,Int.cast_mul,Int.cast_mul,
      Int.cast_natCast,Int.cast_natCast,ZMod.coe_valMinAbs,mul_sub,sub_eq_add_neg]
  simp only [reps,sum_image ZMod.injective_valMinAbs.injOn,Pi.smul_apply,
    Finset.sum_apply,smul_eq_mul,he,FreeNumerator.char_orthogonal,rawTest,sub_eq_zero]
  by_cases h : (m:ZMod q) = c
  · simp [h,hp.ne']
  simp [h,Ne.symm h]

theorem residue_sum (P : Test) (c : ℕ) :
    P (rawTest q c) = ∑ s ∈ reps q, harmonic P q c s := by
  rw [raw_inversion,map_smul,map_sum,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_smul,smul_eq_mul,harmonic,step]
  ring

theorem centred_sum [NeZero d] (hq : q ∣ d) (P : Test) (c : ℕ) :
    centre P d (rawTest q c) = ∑ s ∈ (reps q).erase 0, harmonic P q c s := by
  have hz : (0:ℤ) ∈ reps q := mem_image.mpr ⟨0,mem_univ _,ZMod.valMinAbs_zero _⟩
  rw [centre_raw hq,residue_sum,← add_sum_erase _ _ hz]
  simp [harmonic,step,wave_zero]

end
end
end Collisions.Marked

module

public import MixedCube.TriplePrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # An interval multiplier with a common majorant independent of both endpoints -/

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

open Bilinear Central
open FreeNumerator (freeRate primary)

variable {M₀ E : ℝ} {a₁ a₂ : ℕ → ℂ}

open PrimeVariance.Sift (modulus bucket bucket_upper below_modulus bucket_iff modulus_le)
open Sampling.Arc (mode mode_add mode_norm coef_le)
open FreeNumerator.Cut (weight weight_sum weight_pos)
variable {ξ₀ : ZMod (modulus T)} {I₀ : ℕ × ℕ}

def intervalWeight (T : ℝ) (I : ℕ × ℕ) (s : ZMod (modulus T)) :=
  initialWeight T I.2 s - initialWeight T (min I.1 I.2) s

def factor (T : ℝ) (s : ZMod (modulus T)) (u : ℕ → ℂ) (i : ℕ) :=
  tick T s i * u i

theorem factor_norm (T : ℝ) (s : ZMod (modulus T)) (u : ℕ → ℂ) (i : ℕ) :
    ‖factor T s u i‖ = ‖u i‖ := by rw [factor,norm_mul,tick_norm,one_mul]

theorem interval_weight (ht : 1 ≤ T) (I : ℕ × ℕ) (s : ZMod (modulus T)) :
    ‖intervalWeight T I s‖ ≤ 2*weight s :=
  (norm_sub_le ..).trans ((add_le_add (prefix_bound ht _ _) (prefix_bound ht _ _)).trans_eq
    (two_mul _).symm)

theorem interval_expansion (hi : 0 < i) (hl : 0 < l) (hn : 0 < n)
    (hu : ((i*l*n:ℕ):ℝ) ≤ T) (I : ℕ × ℕ) :
    (if i*l*n ∈ Ioc I.1 I.2 then (1:ℂ) else 0) = ∑ s : ZMod (modulus T),
      intervalWeight T I s * (tick T s i * tick T s l * tick T s n) := by
  simp only [intervalWeight,sub_mul,sum_sub_distrib,← prefix_expansion hi hl hn hu]
  simp only [mem_Ioc]
  split_ifs <;> first | omega | simp

def single (q : ℕ) (a : ℤ) (W U V N : ℝ) (u v G : ℕ → ℂ) :=
  ∑ n ∈ box N, G n * ∑ i ∈ box U, ∑ j ∈ box V,
    u i * v j * chiDelta W q (target a q) (i*j*n)

def restricted (q : ℕ) (a : ℤ) (W U V N : ℝ) (u v G : ℕ → ℂ) (I : ℕ × ℕ) :=
  ∑ n ∈ box N, G n * ∑ i ∈ box U, ∑ j ∈ box V,
    (if i*j*n ∈ Ioc I.1 I.2 then (1:ℂ) else 0) *
      (u i * v j * chiDelta W q (target a q) (i*j*n))

def maximum (q : ℕ) (a : ℤ) (W U V N : ℝ) (u v G : ℕ → ℂ) :=
  ⨆ I : ℕ × ℕ, ‖restricted q a W U V N u v G I‖

def support (T U V N : ℝ) := ∀ i ∈ box U, ∀ j ∈ box V, ∀ n ∈ box N, ((i*j*n:ℕ):ℝ) ≤ T

theorem separate (hs : support T U V N) (q : ℕ) (a : ℤ) (W : ℝ) (u v G : ℕ → ℂ)
    (I : ℕ × ℕ) :
    restricted q a W U V N u v G I = ∑ s : ZMod (modulus T), intervalWeight T I s *
      single q a W U V N (factor T s u) (factor T s v) (factor T s G) := by
  simp only [restricted,single,mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun j hj => ?_
  rw [interval_expansion (in_box hi) (in_box hj) (in_box hn) (hs i hi j hj n hn),sum_mul,mul_sum]
  exact sum_congr rfl fun s _ => by unfold factor;ring

end
end
end Collisions.Projection

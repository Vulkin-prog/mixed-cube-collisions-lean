module

public import MixedCube.BlockMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Discarding projections after subtracting the common mean -/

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
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}

def corr (P : Test) (W : ℝ) (q d c b u v : ℕ) :=
  P (shift u (chiDelta W q c) * shift v (chiDelta W d b))

def main (P : Test) (q d c b u v : ℕ) :=
  centre P (q*d) (shift u (rawTest q c) * shift v (rawTest d b))

variable [NeZero q] [NeZero d]

theorem centred_corr (hc : c.Coprime q) (hb : b.Coprime d) (hg : (q.gcd d:ℝ) ≤ W) :
    corr (centre P (q*d)) W q d c b u v = corr P W q d c b u v := by
  have he := kernel_orthogonal hc hb hg u v
  simp only [delta_real hb] at he
  simp only [corr,centre_apply,Pi.mul_apply,shift,he,mul_zero,sub_zero]

theorem pair_remainder (hP : Budget (q*d) (centre P (q*d)) 1)
    (hc : c.Coprime q) (hb : b.Coprime d) (hg : (q.gcd d:ℝ) ≤ W) :
    ‖corr P W q d c b u v - main P q d c b u v‖ ≤
      tau d^4 * W / d + tau q^4 * W / q + tau d^4 * W * (tau q^4 * W / q) / d := by
  have hw : 0 ≤ W := le_trans (by positivity) hg
  rw [← centred_corr hc hb hg]
  let R := centre P (q*d)
  let A := shift u (rawTest q c)
  let B := shift v (rawTest d b)
  let L := shift u (low W q c)
  let T := shift v (low W d b)
  have he : corr R W q d c b u v - main P q d c b u v =
      -(R (A*T) + R (B*L)) + R (L*T) := by
    change R (shift u (chiDelta W q c) * shift v (chiDelta W d b)) - R (A*B) = _
    rw [← map_add,← map_neg,← map_add,← map_sub]
    refine congrArg R (funext fun n => ?_)
    simp only [Pi.mul_apply,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,A,B,T,L,shift,low]
    ring
  have h₁ : ‖R (A*T)‖ ≤ tau d^4 * W / d := by
    simpa only [mul_one] using! (hP.weight (Line.times hc u)).low hb hw v
  have h₂ : ‖R (B*L)‖ ≤ tau q^4 * W / q := by
    simpa only [mul_one] using! (hP.flip.weight (Line.times hb v)).low hc hw u
  have h₃ : ‖R (L*T)‖ ≤ tau d^4 * W * (tau q^4 * W / q) / d := by
    simpa only [mul_one] using! (hP.low_weight hc hw u).low hb hw v
  rw [he]
  refine (norm_add_le ..).trans (add_le_add ?_ h₃)
  rw [norm_neg]
  exact (norm_add_le ..).trans (add_le_add h₁ h₂)

end
end
end Collisions.Marked

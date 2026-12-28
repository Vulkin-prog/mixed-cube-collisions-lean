module

public import MixedCube.VisibilityCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A uniform bound on the visible points of a quadratic region -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Fact p.Prime] {F G : ZMod p → ℂ} {Q : Quad p} {s : Finset Point}
  {t : ℝ × ℝ} {u v w l : Residue p} {A : Form} {a₁ a₂ a₃ : Point}

variable {V : Point → ℂ} {i : Fin 4} {A₀ : ℝ × ℝ × ℝ} {h₃ h₄ : ZMod p → ℂ}

variable {q : ℕ} [NeZero d] {A : Table d q} {t₀ : ℤ} {j₀ : ZMod d}


def bill (Q : Quad p) (n k j : ℕ) (R U : ℝ) :=
  overhead n^k * (cost Q n R * (8*√((Q.a 3).den:ℝ)*U*harmonicMass j)) + 18*R^2/j

theorem bill_nn (Q : Quad p) (n k j : ℕ) (R : ℝ) (hu : 0 ≤ U) : 0 ≤ bill Q n k j R U := by
  have := cost_nn Q n R
  have := harmonic_nn j
  have : 0 ≤ overhead n := zero_le_one.trans (one_le_overhead n)
  unfold bill;positivity

theorem Table.primitive_sum (A : Table d q) (hq : Chart Q H) (hr : 0 ≤ R) (hj : 0 < j)
    (hp : j*d ≤ p) (hn : R+2*p ≤ n) (hu : 4*H*R ≤ n)
    (ht : ((Q.a 2).den.divisors.card:ℝ) ≤ U) (hv : (q.divisors.card:ℝ) ≤ U)
    (hs : Piece R n k s) (hz : ∀ x ∈ s, x ≠ 0) (he : ∀ x, ‖A.effect Q x‖ ≤ 1) :
    Tests (visible s) (sharp Q (A.effect Q)) (bill Q n k j R U) := by
  intro t
  let c (i : ℕ) := pairCost i (Q.a 2).den (Q.a 3).den q
  let u (i : ℕ) := overhead n^k * (cost Q n R * c i)
  have hc : 0 ≤ overhead n ^ k := pow_nonneg (zero_le_one.trans (one_le_overhead n)) _
  have hnn (i : ℕ) : 0 ≤ u i :=
    mul_nonneg hc (mul_nonneg (cost_nn _ _ _) (pairCost_nn _ _ _ _))
  refine le_trans (visible_bound hs.inside hr hz ?_ hj hnn ?_) (add_le_add_left ?_ _)
  · intro x
    rw [sharp,norm_mul,wave_norm,one_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (he _)).trans (Q.bound _)
  · intro i hi
    have hh : i.lcm q ≤ p :=
      (Nat.lcm_le_mul (mem_Icc.mp hi).1 A.pos).trans ((Nat.mul_le_mul (mem_Icc.mp hi).2 A.upper).trans hp)
    exact (hs.price _ i (A.survey hq hr (mem_Icc.mp hi).1 hh hn hu)).linear t
  · unfold u c
    rw [← mul_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pair_total (Q.a 2).positive A.pos ht hv _ _) (cost_nn _ _ _)) hc

end
end
end Collisions.Zero

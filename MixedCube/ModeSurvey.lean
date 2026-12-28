module

public import MixedCube.ModeEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Summing the tested coefficient in the second coordinate -/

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


def Table.effect (A : Table d q) (Q : Quad p) (x : Point) :=
  ∑ j : ZMod d, A.slot Q j x * Spectrum.wave j (dot A.aux x:ℤ)

def pairCost (m r D q : ℕ) := spread m r * √(3*D*dens m q)

theorem pairCost_nn (m r D q : ℕ) : 0 ≤ pairCost m r D q :=
  mul_nonneg (spread_nn _ _) (sqrt_nonneg _)

theorem Table.survey (A : Table d q) (hq : Chart Q H) (hr : 0 ≤ R) (hm : 0 < m)
    (hp : m.lcm q ≤ p) (hn : R+2*p ≤ n) (hu : 4*H*R ≤ n) :
    Survey hq.triple (divisible (square R) m) (sharp Q (A.effect Q))
      (cost Q n R * pairCost m (Q.a 2).den (Q.a 3).den q) := by
  intro P hP
  have hm' := (Nat.le_of_dvd (Nat.lcm_pos hm A.pos) (Nat.dvd_lcm_left m q)).trans hp
  let L (j : ZMod d) := fun x => P x + ((j.val:ℝ)/d)*lin A.aux x
  have hl (j : ZMod d) : Split hq.triple (L j) := hP.add ((Split.linear _ _).smul _)
  have he (x : Point) : additive (P x) * sharp Q (A.effect Q) x =
      ∑ j : ZMod d, additive (L j x) * sharp Q (A.slot Q j) x := by
    rw [sharp,effect,sum_mul,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hw : Spectrum.wave j (dot A.aux x:ℤ) = additive ((j.val:ℝ)/d * lin A.aux x) := by
      rw [Spectrum.wave,show ((dot A.aux x:ℤ):ZMod d)*j =
        ((dot A.aux x*(j.val:ℤ):ℤ):ZMod d) by simp,additive_iff_char,lin]
      push_cast;congr 1;ring
    unfold L sharp
    rw [hw,additive_add];ring
  simp_rw [he]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ =>
    hq.attached hr hm hm' hn hu (A.attached hq m j) (L j) (hl j))).trans ?_)
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (A.last_sum Q hm hp) (spread_nn _ _)) (cost_nn _ _ _)

end
end
end Collisions.Zero

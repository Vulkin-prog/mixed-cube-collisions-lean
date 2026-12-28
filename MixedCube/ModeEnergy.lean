module

public import MixedCube.ModeTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The sum of L² norms of the restricted fourth factor -/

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


theorem density_lcm (hm : 0 < m) (hq : 0 < q) (hk : 0 < k) :
    dens (m.lcm q) k * q ≤ (k:ℝ) * dens m q := by
  have hp := Nat.lcm_pos hm hq
  have ht := Nat.le_of_dvd hk (Nat.gcd_dvd_right (m.lcm q) k)
  have he : (m.gcd q:ℝ)*m.lcm q = (m:ℝ)*q := by exact_mod_cast Nat.gcd_mul_lcm m q
  rw [dens,dens]
  calc
    _ ≤ (k:ℝ)/m.lcm q*q :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht)
        (by positivity)) (by positivity)
    _ = _ := by field_simp;linear_combination - he

theorem Table.square_sum (A : Table d q) (Q : Quad p) (hm : 0 < m) (hp : m.lcm q ≤ p) :
    ∑ j, l2 (A.last Q m j)^2 ≤ 3 * dens (m.lcm q) (Q.a 3).den * (q:ℝ)/d := by
  simp_rw [l2_sq]
  rw [← expect_sum_comm]
  refine (supported_expect (Nat.lcm_pos hm A.pos) hp (Q.a 3).den le_rfl (by positivity)
    (A.pointwise Q m) ?_).trans_eq (by ring)
  intro z hz
  exact ⟨_,rep_cast _,by rw [one_mul];exact rep_le _,A.support Q m hz⟩

theorem Table.last_sum (A : Table d q) (Q : Quad p) (hm : 0 < m) (hp : m.lcm q ≤ p) :
    ∑ j, l2 (A.last Q m j) ≤ √(3*(Q.a 3).den*dens m q) := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod d => (1:ℝ)) (fun j => l2 (A.last Q m j))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,ZMod.card] at hh
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos _
  apply Real.le_sqrt_of_sq_le
  refine hh.trans ((mul_le_mul_of_nonneg_left (A.square_sum Q hm hp) hd.le).trans ?_)
  rw [mul_div_cancel₀ _ hd.ne',mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (density_lcm hm A.pos (Q.a 3).positive) (by norm_num)

end
end
end Collisions.Zero

module

public import MixedCube.AdditionalLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # One small L² factor from a common divisor -/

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


def keep (p m d : ℕ) (z : ZMod p) : ℂ :=
  if ∃ t : ℤ, (t:ZMod p) = z ∧ |(t:ℝ)| ≤ 5*p ∧ (m:ℤ) ∣ d*t then 1 else 0

def spread (m d : ℕ) := √(15 * dens m d)

theorem spread_nn (m d : ℕ) : 0 ≤ spread m d := sqrt_nonneg _

theorem keep_norm (hm : 0 < m) (hp : m ≤ p) (d : ℕ) :
    l2 (keep p m d) ≤ spread m d := by
  rw [spread,show (15:ℝ) = 3*5 by norm_num]
  refine l2_short hm hp d (by norm_num : (1:ℝ) ≤ 5) (fun z => ?_) ?_
  · unfold keep;split <;> simp
  intro z hz
  exact by_contra (fun he => hz (ite_eq_right he))

theorem restrict_l2 (hm : 0 < m) (hp : m ≤ p) (d : ℕ) {g : ZMod p → ℂ}
    (hg : ∀ z, ‖g z‖ ≤ 1) :
    l2 (fun z => keep p m d z * g z) ≤ spread m d :=
  (l2_le (g := keep p m d) (fun z => (norm_mul _ _).le.trans
    (mul_le_of_le_one_right (norm_nonneg _) (hg z)))).trans (keep_norm hm hp _)

theorem l2_offset (F : ZMod p → ℂ) (z : ZMod p) : l2 (fun x => F (x-z)) = l2 F := by
  unfold l2
  exact congrArg Real.sqrt (Fintype.expect_equiv (Equiv.subRight z) _ _ (fun _ => rfl))

omit [Fact p.Prime] in
theorem divides_dot (hm : m ∣ content x) (v : Point) : (m:ℤ) ∣ dot v x := by
  obtain ⟨hl,hr⟩ := divides_iff.mp hm
  exact dvd_add (dvd_mul_of_dvd_right hl _) (dvd_mul_of_dvd_right hr _)

theorem Chart.divides (hq : Chart Q H) (hx : permitted Q x) (hm : m ∣ content x)
    (i : Fin 4) : ((m:ℤ) ∣ ((Q.a i).den:ℤ)*representative (dot (line Q i) (red p x))) := by
  rw [line,form_rep (hq.den_ne i) (hx i (mem_univ i)).1 (hx i (mem_univ i)).2]
  exact divides_dot hm _

theorem rep_le (z : ZMod p) : |(representative z:ℝ)| ≤ p := by
  have hh : |representative z| ≤ (p:ℤ) := by have := rep_size z; omega
  exact_mod_cast hh

theorem Chart.kept (hq : Chart Q H) (hx : permitted Q x) (hm : m ∣ content x)
    (i : Fin 4) : keep p m (Q.a i).den (dot (line Q i) (red p x)) = 1 :=
  ite_eq_left ⟨_,rep_cast _,(rep_le _).trans (by linarith [Nat.cast_nonneg (α := ℝ) p]),
    hq.divides hx hm i⟩

end
end
end Collisions.Zero

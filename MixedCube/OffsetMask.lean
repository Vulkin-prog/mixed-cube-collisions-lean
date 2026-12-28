module

public import MixedCube.SupportMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Recovering the saving when the last two rows agree -/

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


def offset (p m j : ℕ) (y : Point) : ℤ :=
  let v : ℤ := dot (1,(j:ℤ)) (origin p y)
  v - v%m

omit [Fact p.Prime] in
theorem offset_size (hx : x ∈ tile p y) (hj : j < 4) (hm : 0 < m) (hp : m ≤ p) :
    |((dot (1,(j:ℤ)) x - offset p m j y:ℤ):ℝ)| ≤ 5*p := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  let v := dot ((1,(j:ℤ)) : Point) (origin p y)
  have he : |((v%(m:ℤ):ℤ):ℝ)| ≤ p := by
    have hh := Int.emod_nonneg v (by positivity : (m:ℤ) ≠ 0)
    have h' : |v%(m:ℤ)| ≤ (p:ℤ) := by
      rw [abs_of_nonneg hh]
      exact (Int.emod_lt_of_pos v (by positivity)).le.trans (by omega)
    exact_mod_cast h'
  rw [offset,dot_add]
  change |((v+dot (1,(j:ℤ)) z - (v-v%(m:ℤ)):ℤ):ℝ)| ≤ _
  rw [show v+dot (1,(j:ℤ)) z - (v-v%(m:ℤ)) = dot (1,(j:ℤ)) z + v%m by ring,
    Int.cast_add]
  refine (abs_add_le _ _).trans ?_
  have h₁ := (mem_square.mp hz).1.trans (radius_upper _)
  have h₂ := (mem_square.mp hz).2.trans (radius_upper _)
  have h₃ : (j:ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
  have h₄ : |((dot (1,(j:ℤ)) z:ℤ):ℝ)| ≤ 4*p := by
    simp only [dot,one_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,Nat.abs_cast]
    linarith [mul_le_mul h₃ h₂ (abs_nonneg _) (by norm_num)]
  linarith

theorem auxiliary (hj : j < 4) (hm : 0 < m) (hp : m ≤ p) (d : ℕ) (y : Point) (R : ℝ) :
    ∃ h : ZMod p → ℂ, l2 h ≤ spread m d ∧
      ∀ x ∈ block p m R y, h (dot (1,(j:ZMod p)) (red p x)) = 1 := by
  let a := offset p m j y
  refine ⟨fun z => keep p m d (z-a), (l2_offset _ _).trans_le (keep_norm hm hp _), ?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  have ha : (m:ℤ) ∣ a := Int.dvd_self_sub_emod
  refine ite_eq_left ⟨dot (1,(j:ℤ)) x - a,by simp [red,dot],
    offset_size (mem_inter.mp h₁).1 hj hm hp,?_⟩
  exact dvd_mul_of_dvd_right (dvd_sub (divides_dot h₂ _) ha) _

end
end
end Collisions.Zero

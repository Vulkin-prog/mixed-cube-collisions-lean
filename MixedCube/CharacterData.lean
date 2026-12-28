module

public import MixedCube.ActiveMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Data of the nonzero-mode theorem for an individual character -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}

variable {f : ℝ} {a₁ a₂ : ℝ} {i : Fin F.levels}

variable [NeZero m] {R₀ : Finset (Residue m)} {I₀ : Finset ℤ}
  {j₀ : ZMod m} {τ : Residue m} {v₀ : (ZMod m)ˣ}


def first (m : ℕ) [NeZero m] (α x : Point) :=
  ZMod.stdAddChar ((dot α x:ℤ):ZMod m)

def tone (m : ℕ) [NeZero m] (α β x w : Point) := first m α x * first m β w

def base (m : ℕ) [NeZero m] (D₀ : ℤ) :=
  (full_rule (d := m) (fun _ hx => rule_det D₀ (0 : Residue m → Residue m) hx)).choose

theorem base_eq (hx : primitive x) (m : ℕ) [NeZero m] (D₀ : ℤ) :
    det x (base m D₀ x) = D₀ ∧ red m (base m D₀ x) = completeRule D₀ 0 (red m x) :=
  (full_rule (d := m) (fun _ hx => rule_det D₀ (0 : Residue m → Residue m) hx)).choose_spec x hx

theorem base_coherent (m : ℕ) [NeZero m] (D₀ : ℤ) : Coherent m D₀ (base m D₀) := by
  refine ⟨fun _ h => (base_eq h _ _).1,fun x y hx hy he => ?_⟩
  rw [(base_eq hx _ _).2,(base_eq hy _ _).2,he]

def coefficient (R : Finset (Residue m)) (D₀ h : ℤ) (α β : Point) (v : Residue m) :=
  if v ∈ R ∧ activate m h (dot (red m β) v) then
    ZMod.stdAddChar (dot (red m α) v) * ZMod.stdAddChar (dot (red m β) (completeRule D₀ 0 v))
  else 0

theorem coeff_norm (R : Finset (Residue m)) (D₀ h : ℤ) (α β : Point) (v : Residue m) :
    ‖coefficient R D₀ h α β v‖ ≤ 1 := by
  unfold coefficient;split <;> simp [AddChar.norm_apply]

def modeData (R : Finset (Residue m)) (D₀ h : ℤ) (α β : Point) (Q : Quad p) (c : ℕ) : Data m 4 where
  D := D₀
  k := h
  w := base m D₀
  o := id
  l := Q.nums
  f i z := Q.weights i (c*z)
  A := coefficient R D₀ h α β
  coherent := base_coherent m D₀
  hf := fun i _ => Q.small i _
  ha := coeff_norm R D₀ h α β

theorem mode_mass (R : Finset (Residue m)) (D₀ h : ℤ) (α β : Point) (Q : Quad p) (c : ℕ) :
    Axes.mass (modeData R D₀ h α β Q c) = sliceMass R h (red m β) := by
  have he (v : Residue m) : ‖coefficient R D₀ h α β v‖ =
      if v ∈ R ∧ activate m h (dot (red m β) v) then (1:ℝ) else 0 := by
    unfold coefficient; split <;> simp [AddChar.norm_apply]
  have hs : (univ.filter fun v => v ∈ R ∧ activate m h (dot (red m β) v)) =
      R.filter (fun v => activate m h (dot (red m β) v)) := by ext;simp
  simp only [Axes.mass,modeData,he,← sum_filter,hs,sum_const,nsmul_eq_mul,mul_one,sliceMass]

end
end
end Collisions.Determinant

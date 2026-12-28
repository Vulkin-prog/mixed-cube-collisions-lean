module

public import MixedCube.ZeroChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Inserting the phases in three legal arguments -/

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


def insertPhase (Q : Quad p) (i : Fin 4) (t : ℝ) (F : ZMod p → ℂ) :=
  twisted (t*((Q.a i).den:ℝ)^2) F

def rows (Q : Quad p) (w : Residue p) (h k : ZMod p → ℂ) (A : ℝ × ℝ × ℝ) :=
  atRows (line Q 0) (line Q 1) w (line Q 3)
    (insertPhase Q 0 A.1 (Q.f 0)) (insertPhase Q 1 A.2.1 (Q.f 1))
    h (insertPhase Q 3 A.2.2 k)

def realization (Q : Quad p) (w : Residue p) (h k : ZMod p → ℂ) :=
  atRows (line Q 0) (line Q 1) w (line Q 3) (Q.f 0) (Q.f 1) h k

def two (Q : Quad p) := gowersNorm 3 (Q.f 0) * gowersNorm 3 (Q.f 1)

theorem two_nn (Q : Quad p) : 0 ≤ two Q :=
  mul_nonneg (gowersNorm_nonneg 2 _) (gowersNorm_nonneg 2 _)

theorem Chart.insert (hq : Chart Q H) (hx : permitted Q x) (t : ℝ) (i : Fin 4) (f : ZMod p → ℂ) :
    insertPhase Q i t f (dot (line Q i) (red p x)) =
      additive (t*(lin (Q.nums i) x)^2)*f (dot (line Q i) (red p x)) :=
  twist_form (hq.den_ne i) (hx i (mem_univ i)).1 (hx i (mem_univ i)).2 _ _

theorem Chart.rows_eq (hq : Chart Q H) (hx : permitted Q x) (w : Residue p)
    (h k : ZMod p → ℂ) (A : ℝ × ℝ × ℝ) :
    rows Q w h k A (red p x) =
      additive (powers hq.triple A x)*realization Q w h k (red p x) := by
  simp only [rows,realization,atRows,hq.insert hx,powers,Chart.triple,additive_add]
  ring

theorem Chart.chunk (hq : Chart Q H) (hy : y ∈ square (R/p+1)) (hn : R+2*p ≤ n)
    (hw : Independent (line Q 0) (line Q 1) w (line Q 3))
    (h k : ZMod p → ℂ) (A : ℝ × ℝ × ℝ) :
    Tests (tile p y ∩ square R) (fun x => rows Q w h k A (red p x))
      (overhead n^4*(ticket p*(two Q*(l2 h*l2 k)))) := by
  have he := Zero.chunk (by have := hq.prime;omega) hw (insertPhase Q 0 A.1 (Q.f 0))
    (insertPhase Q 1 A.2.1 (Q.f 1)) h (insertPhase Q 3 A.2.2 k) hy hn
  have hl (t : ℝ) : l2 (twisted t k) = l2 k := l2_eq (norm_twisted _ _)
  unfold mass insertPhase at he
  rw [twist_norm (hq.arc 0 (by decide)),twist_norm (hq.arc 1 (by decide)),hl,
    mul_assoc (gowersNorm _ _ * _)] at he
  exact he

end
end
end Collisions.Zero

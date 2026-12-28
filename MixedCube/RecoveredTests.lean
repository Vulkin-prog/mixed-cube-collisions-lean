module

public import MixedCube.ReverseCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Separating linear inequalities from congruences and four coprimalities -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}


def orient (b : Bool) (x y : ℤ) := if b then y < x else x < y
def bearing (w : Stage) (z : Double) :=
  (decide (z.1.b w < z.1.p*z.1.m),decide (z.2.b w < z.2.p*z.2.m))

theorem orient_iff {x y : ℤ} :
    orient b₃ x y ↔ x ≠ y ∧ decide (y < x) = b₃ := by
  cases b₃ <;> simp [orient] <;> omega

def copair (a : ℤ) (v : Values) := IsCoprime v.s a ∧ IsCoprime v.t a
def passes (a : ℤ) (v : Values) := ¬ a ∣ v.s ∧ ¬ a ∣ v.t

def lifts (g l : ℤ) (h : Arm) (v : Values) (n : ℤ) :=
  g*l ∣ lifting l h.p v.u v.v h.j n ∧ g*h.p ∣ lifting l h.p v.u v.v h.k n

structure Arithmetic (p : Pattern) (v : Values) : Prop where
  middle : passes p.ell v
  left : passes p.left.p v
  right : passes p.right.p v
  lift : lifts p.g p.ell p.left v v.n.1
  lift' : lifts p.g p.ell p.right v v.n.2

structure Windows (w : Stage) (p : Pattern) (η : Bool × Bool) (Z X : Point) (v : Values) : Prop where
  m : X.1 ∈ dyad w.M
  m' : X.2 ∈ dyad w.M
  b : Row.band w Z.1
  b' : Row.band w Z.2
  q : p.g*v.s ∈ dyad w.Q
  q' : p.g*v.t ∈ dyad w.Q
  lower : 1 ≤ v.u
  upper : v.u ≤ v.t
  n : v.n.1 ∈ dyad w.N
  n' : v.n.2 ∈ dyad w.N
  side : orient η.1 (p.left.p*X.1) Z.1
  side' : orient η.2 (p.right.p*X.2) Z.2

def supportedY (w : Stage) (v : Values) := v.y.1 ∈ dyad w.M ∧ v.y.2 ∈ dyad w.M

structure Determined (w : Stage) (p : Pattern) (d : ℤ) (η : Bool × Bool)
    (Z X : Point) (v : Values) : Prop where
  read : Reads p d Z X v
  det_eq : det X Z = w.a*d
  arith : Arithmetic p v
  window : Windows w p η Z X v
  cop : copair w.a v
  support : supportedY w v

namespace Live
variable (h₁ : Live w G R z₃)
include h₁

theorem seen_tag : seen w G R (minor z₃) (pairTag w z₃) := ⟨_,h₁,rfl,rfl⟩

theorem exact_read : readout (pairTag w z₃) (minor z₃) (Zcol w z₃) (Xcol z₃) = mark z₃ w :=
  h₁.reads.exact h₁.seen_tag

theorem arith : Arithmetic (pairTag w z₃) (mark z₃ w) := by
  have hh (o : Row) (h : o.Valid w) : ¬ o.p ∣ o.s ∧ ¬ o.p ∣ o.t :=
    ⟨h.prime.coprime_iff_not_dvd.mp h.ps,h.prime.coprime_iff_not_dvd.mp h.pt⟩
  have h₂ := hh _ h₁.snd
  have hl := h₁.snd.lift_one
  have hr := h₁.snd.lift_two
  rw [h₁.s_eq,h₁.t_eq] at h₂
  rw [h₁.l_eq,h₁.g_eq,h₁.u_eq,h₁.v_eq] at hl hr
  exact ⟨⟨h₁.fst.lprime.coprime_iff_not_dvd.mp h₁.fst.sl.symm,
    h₁.fst.lprime.coprime_iff_not_dvd.mp h₁.fst.tl.symm⟩,hh _ h₁.fst,h₂,
    ⟨h₁.fst.lift_one,h₁.fst.lift_two⟩,⟨hl,hr⟩⟩

theorem window : Windows w (pairTag w z₃) (bearing w z₃) (Zcol w z₃) (Xcol z₃)
    (mark z₃ w) :=
  ⟨h₁.fst.m,h₁.snd.m,h₁.fst.band,h₁.snd.band,h₁.fst.q,h₁.fst.q',
    h₁.fst.u_bounds.1,h₁.fst.u_bounds.2,h₁.fst.n,h₁.snd.n,
    orient_iff.mpr ⟨h₁.fst.exclude,rfl⟩,orient_iff.mpr ⟨h₁.snd.exclude,rfl⟩⟩

theorem determined : Determined w (pairTag w z₃) (minor z₃) (bearing w z₃)
    (Zcol w z₃) (Xcol z₃) (mark z₃ w) :=
  ⟨h₁.reads,h₁.determinant,h₁.arith,h₁.window,⟨h₁.fst.sa,h₁.fst.ta⟩,
    ⟨h₁.fst.y,h₁.snd.y⟩⟩

end Live

end
end
end Collisions.Bilinear

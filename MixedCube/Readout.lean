module

public import MixedCube.RepeatSavings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Linear numerators and the eight recovered integers -/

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


structure Values where
  s : ℤ
  v : ℤ
  t : ℤ
  u : ℤ
  n : Point
  y : Point
  deriving DecidableEq

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}


def seen (w : Stage) (G R : ℝ) (d : ℤ) (p : Pattern) :=
  ∃ z, Live w G R z ∧ minor z = d ∧ pairTag w z = p

def mark (z : Double) (w : Stage) : Values :=
  ⟨z.1.s,z.1.v w,z.1.t,z.1.u w,(z.1.n,z.2.n),(z.1.y,z.2.y)⟩

def diffAt (p : Pattern) (h : Arm) (Z X : Point) :=
  h.p*p.cross X - p.cross Z

def readout (p : Pattern) (d : ℤ) (Z X : Point) : Values :=
  ⟨p.cross X / d,det p.offsets X / d,p.cross Z / p.minor,
    det p.offsets Z / p.minor,
    (diffAt p p.left Z X / (d*p.left.r),diffAt p p.right Z X / (d*p.right.r)),
    (dot p.first Z / (p.minor*p.left.p),dot p.last Z / (p.minor*p.right.p))⟩

structure Reads (p : Pattern) (d : ℤ) (Z X : Point) (v : Values) : Prop where
  s : p.cross X = d*v.s
  vEq : det p.offsets X = d*v.v
  t : p.cross Z = p.minor*v.t
  u : det p.offsets Z = p.minor*v.u
  n : diffAt p p.left Z X = d*p.left.r*v.n.1
  n' : diffAt p p.right Z X = d*p.right.r*v.n.2
  y : dot p.first Z = p.minor*p.left.p*v.y.1
  y' : dot p.last Z = p.minor*p.right.p*v.y.2

structure Integral (p : Pattern) (d : ℤ) (Z X : Point) : Prop where
  s : d ∣ p.cross X
  v : d ∣ det p.offsets X
  t : p.minor ∣ p.cross Z
  u : p.minor ∣ det p.offsets Z
  n : d*p.left.r ∣ diffAt p p.left Z X
  n' : d*p.right.r ∣ diffAt p p.right Z X
  y : p.minor*p.left.p ∣ dot p.first Z
  y' : p.minor*p.right.p ∣ dot p.last Z

theorem Integral.reads (h : Integral π₁ d Z X) :
    Reads π₁ d Z X (readout π₁ d Z X) :=
  ⟨(Int.mul_ediv_cancel' h.s).symm,(Int.mul_ediv_cancel' h.v).symm,
    (Int.mul_ediv_cancel' h.t).symm,(Int.mul_ediv_cancel' h.u).symm,
    (Int.mul_ediv_cancel' h.n).symm,(Int.mul_ediv_cancel' h.n').symm,
    (Int.mul_ediv_cancel' h.y).symm,(Int.mul_ediv_cancel' h.y').symm⟩

theorem Reads.integral (h : Reads π₁ d Z X v₄) : Integral π₁ d Z X :=
  ⟨⟨_,h.s⟩,⟨_,h.vEq⟩,⟨_,h.t⟩,⟨_,h.u⟩,⟨_,h.n⟩,⟨_,h.n'⟩,⟨_,h.y⟩,⟨_,h.y'⟩⟩

theorem Live.reads (h : Live w G R z₃) :
    Reads (pairTag w z₃) (minor z₃) (Zcol w z₃) (Xcol z₃) (mark z₃ w) := by
  refine ⟨h.col_one,h.solve_v,h.col_two,h.solve_u,?_,?_,?_,?_⟩
  · rw [diffAt,h.col_one,h.col_two,h.minor_eq.2]
    simp only [mark,pairTag,Row.arm]
    linear_combination minor z₃*h.fst.line
  · rw [diffAt,h.col_one,h.col_two,h.minor_eq.2]
    simp only [mark,pairTag,Row.arm]
    linear_combination minor z₃*h.line_snd
  · rw [mul_assoc];exact h.actual_rows.1
  rw [mul_assoc];exact h.actual_rows.2

theorem Reads.exact (h : Reads π₁ d Z X v₄) (hp : seen w G R d π₁) :
    readout π₁ d Z X = v₄ := by
  obtain ⟨z,hz,rfl,rfl⟩ := hp
  have ha : (pairTag w z).left.r ≠ 0 := hz.fst.rn
  have hb : (pairTag w z).right.r ≠ 0 := hz.snd.rn
  have hc : (pairTag w z).left.p ≠ 0 := hz.fst.pp.ne'
  have he : (pairTag w z).right.p ≠ 0 := hz.snd.pp.ne'
  rw [readout,h.s,h.vEq,h.t,h.u,h.n,h.n',h.y,h.y',
    Int.mul_ediv_cancel_left _ hz.dne,Int.mul_ediv_cancel_left _ hz.dne,
    Int.mul_ediv_cancel_left _ hz.den,Int.mul_ediv_cancel_left _ hz.den,
    Int.mul_ediv_cancel_left _ (mul_ne_zero hz.dne ha),
    Int.mul_ediv_cancel_left _ (mul_ne_zero hz.dne hb),
    Int.mul_ediv_cancel_left _ (mul_ne_zero hz.den hc),
    Int.mul_ediv_cancel_left _ (mul_ne_zero hz.den he)]

end
end
end Collisions.Bilinear

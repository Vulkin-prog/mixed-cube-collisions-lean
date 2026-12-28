module

public import MixedCube.RecoveredTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Reconstruction of a single admissible row from the matrix tests -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j : ℤ} {X Z A B C D : Point}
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


def restore (g l : ℤ) (h : Arm) (v : Values) (m n y : ℤ) : Row :=
  ⟨g,v.s,v.t,l,h.p,h.r,n,m,y⟩

def source (w : Stage) (G R : ℝ) (g l : ℤ) (h : Arm) :=
  ∃ o ∈ part w G R, o.g = g ∧ o.l = l ∧ o.arm w = h

variable {y : ℤ}

structure Rebuild (w : Stage) (G R : ℝ) (g l : ℤ) (h : Arm) (v : Values) (b m n y : ℤ) :
    Prop where
  src : source w G R g l h
  cop : copair w.a v
  mid : passes l v
  prime : passes h.p v
  q : g*v.s ∈ dyad w.Q
  q' : g*v.t ∈ dyad w.Q
  u : 1 ≤ v.u ∧ v.u ≤ v.t
  bez : v.s*v.u-v.t*v.v = w.a
  line : v.s*h.p-v.t*l = h.r*n
  nRange : n ∈ dyad w.N
  mRange : m ∈ dyad w.M
  yRange : y ∈ dyad w.M
  entry : l*m = h.j*v.s+h.r*v.v
  exit : h.p*y = h.k*v.t+h.r*v.u
  col : b = h.j*v.t+h.r*v.u
  span : Row.band w b
  exclude : h.p*m ≠ b
  lift : lifts g l h v n

theorem passes.cop (h : passes p v₄) (hp : Prime p) (hg : IsCoprime p g) :
    IsCoprime p (g*v₄.s*v₄.t) :=
  (hg.mul_right (hp.coprime_iff_not_dvd.mpr h.1)).mul_right
    (hp.coprime_iff_not_dvd.mpr h.2)

namespace Rebuild
variable (h : Rebuild w G R g l v₁ v₄ b m n y)
include h

theorem sp : 0 < v₄.s := by
  obtain ⟨o,ho,rfl,_,_⟩ := h.src
  exact pos_of_mul_pos_right (pos_dyad h.q) (mem_part.mp ho).1.gp.le

theorem tp : 0 < v₄.t := h.u.1.trans h.u.2

theorem st : IsCoprime v₄.s v₄.t := by
  obtain ⟨i,j,hij⟩ := h.cop.1
  refine ⟨i+j*v₄.u,-j*v₄.v,?_⟩
  linear_combination hij + j*h.bez

theorem col_eq : v₄.s*b = v₄.t*l*m+w.a*v₁.r := by
  rw [h.col]
  linear_combination v₁.r*h.bez - v₄.t*h.entry

theorem off : m*n ≠ w.a := by
  intro he
  apply h.exclude
  apply mul_left_cancel₀ h.sp.ne'
  rw [h.col_eq]
  linear_combination m*h.line + v₁.r*he

theorem result : restore g l v₁ v₄ m n y ∈ part w G R := by
  obtain ⟨o,ho,rfl,rfl,rfl⟩ := h.src
  obtain ⟨hv,hr,hg,hd⟩ := mem_part.mp ho
  refine mem_part.mpr ⟨⟨hv.gp,h.sp,h.tp,h.st,h.q,h.q',hv.ga,h.cop.1,h.cop.2,
    hv.p,hv.l,hv.pl,h.prime.cop hv.prime hv.pc.of_mul_right_left.of_mul_right_left,
    h.mid.cop hv.lprime hv.lc.of_mul_right_left.of_mul_right_left,
    hv.same,hv.rn,h.line,h.nRange,h.mRange,h.yRange,
    (lift_fst h.sp.ne' hv.lp.ne' h.bez h.line h.entry).mp h.lift.1,
    (lift_snd h.tp.ne' hv.pp.ne' h.bez h.line h.exit).mp h.lift.2,h.off,?_⟩,hr,hg,hd⟩
  intro b' hb'
  have he : b' = b := mul_left_cancel₀ h.sp.ne' (hb'.trans h.col_eq.symm)
  exact he.symm ▸ h.span

theorem uv : (restore g l v₁ v₄ m n y).u w = v₄.u ∧
    (restore g l v₁ v₄ m n y).v w = v₄.v :=
  choose_unique h.st h.u.1 h.u.2 h.bez

theorem arm : (restore g l v₁ v₄ m n y).arm w = v₁ := by
  have hh := (mem_part.mp h.result).1
  have hj := hh.j_eq
  have hk := hh.k_eq
  rw [h.uv.2] at hj
  rw [h.uv.1] at hk
  simp only [restore] at hj hk
  refine Arm.ext rfl rfl ?_ ?_
  · apply mul_right_cancel₀ h.sp.ne'
    change (restore g l v₁ v₄ m n y).j w*v₄.s = v₁.j*v₄.s
    unfold restore
    linear_combination h.entry - hj
  apply mul_right_cancel₀ h.tp.ne'
  change (restore g l v₁ v₄ m n y).k w*v₄.t = v₁.k*v₄.t
  unfold restore
  linear_combination h.exit - hk

theorem b_eq : (restore g l v₁ v₄ m n y).b w = b := by
  have hj : (restore g l v₁ v₄ m n y).j w = v₁.j := congrArg Arm.j h.arm
  rw [Row.b,hj,h.uv.1];exact h.col.symm

end Rebuild

end
end
end Collisions.Bilinear

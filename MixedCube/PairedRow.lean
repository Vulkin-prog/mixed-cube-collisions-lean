module

public import MixedCube.FirstTrim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The arithmetic data retained after the first square -/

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


@[ext] structure Row where
  g : ℤ
  s : ℤ
  t : ℤ
  l : ℤ
  p : ℤ
  r : ℤ
  n : ℤ
  m : ℤ
  y : ℤ
deriving DecidableEq

namespace Row

def back (o : Row) : Link := (⟨o.g*o.s,o.n,o.m,o.p⟩,⟨o.g*o.t,o.n,o.y,o.l⟩)
def diff (o : Row) := o.s*o.p-o.t*o.l
def key (o : Row) := (o.g,o.s,o.t,o.l)
def height (o : Row) := o.m.gcd o.r
def value (F : ℤ → ℂ) (o : Row) := F o.m * conj (F o.y)

def band (w : Stage) (b : ℤ) := w.L*w.M/4 ≤ (b:ℝ) ∧ (b:ℝ) ≤ 512*w.L*w.M

structure Valid (w : Stage) (o : Row) : Prop where
  gp : 0 < o.g
  sp : 0 < o.s
  tp : 0 < o.t
  st : IsCoprime o.s o.t
  q : o.g*o.s ∈ dyad w.Q
  q' : o.g*o.t ∈ dyad w.Q
  ga : IsCoprime o.g w.a
  sa : IsCoprime o.s w.a
  ta : IsCoprime o.t w.a
  p : o.p ∈ w.pool
  l : o.l ∈ w.pool
  pl : IsCoprime o.p o.l
  pc : IsCoprime o.p (o.g*o.s*o.t)
  lc : IsCoprime o.l (o.g*o.s*o.t)
  same : piece w.x w.L o.p = piece w.x w.L o.l
  rn : o.r ≠ 0
  rel : o.diff = o.r*o.n
  n : o.n ∈ dyad w.N
  m : o.m ∈ dyad w.M
  y : o.y ∈ dyad w.M
  fst : o.g*o.s ∣ o.m*o.n-w.a
  snd : o.g*o.t ∣ o.y*o.n-w.a
  off : o.m*o.n ≠ w.a
  span : ∀ b : ℤ, o.s*b = o.t*o.l*o.m+w.a*o.r → band w b

def reduce (e : Link) : Row :=
  let g := (e.1.q.gcd e.2.q:ℤ)
  let s := e.1.q/g
  let t := e.2.q/g
  ⟨g,s,t,e.2.p,e.1.p,(s*e.1.p-t*e.2.p)/e.1.n,e.1.n,e.1.m,e.2.m⟩

theorem Valid.reduce_back {o : Row} (h : Valid w o) : reduce o.back = o := by
  have hn := pos_dyad h.n
  have he : (((o.g*o.s).gcd (o.g*o.t):ℕ):ℤ) = o.g := by
    rw [Int.gcd_mul_left,Int.isCoprime_iff_gcd_eq_one.mp h.st,mul_one,
      Int.natCast_natAbs,abs_of_pos h.gp]
  have hr : o.s*o.p-o.t*o.l = o.r*o.n := h.rel
  simp only [reduce,back,he,Int.mul_ediv_cancel_left _ h.gp.ne',hr,Int.mul_ediv_cancel _ hn.ne']
theorem back_reduce (h : Match w e₁) : (reduce e₁).back = e₁ := by
  simp only [reduce,back,Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _),
    Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)]
  exact Prod.ext rfl (Atom.ext rfl h.same rfl rfl)

theorem coords (h : Match w e₁) :
    0 < (reduce e₁).g ∧ 0 < (reduce e₁).s ∧ 0 < (reduce e₁).t ∧
    IsCoprime (reduce e₁).s (reduce e₁).t := by
  let a := e₁.1.q
  let b := e₁.2.q
  let d : ℤ := a.gcd b
  have hp : 0 < d := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left b h.left.qpos.ne')
  have ha : d ∣ a := Int.gcd_dvd_left ..
  have hb : d ∣ b := Int.gcd_dvd_right ..
  refine ⟨hp,Int.ediv_pos_of_pos_of_dvd h.left.qpos hp.le ha,
    Int.ediv_pos_of_pos_of_dvd h.right.qpos hp.le hb,?_⟩
  refine ⟨a.gcdA b,a.gcdB b,?_⟩
  change a.gcdA b*(a/d)+a.gcdB b*(b/d) = 1
  apply mul_left_cancel₀ hp.ne'
  rw [mul_add,mul_left_comm d,Int.mul_ediv_cancel' ha,mul_left_comm d,
    Int.mul_ediv_cancel' hb,mul_one]
  rw [mul_comm (a.gcdA _),mul_comm (a.gcdB _)]
  exact (Int.gcd_eq_gcd_ab a b).symm

end Row

end
end
end Collisions.Bilinear

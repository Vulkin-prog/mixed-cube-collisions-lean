module

public import MixedCube.PairRootCount
public import MixedCube.CostBounds
public import MixedCube.SmoothCount
public import MixedCube.OpeningConclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # One product fraction and one smooth part of the denominator -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

structure Parameters (M N A B T : ℝ) (p : ℕ) : Prop where
  m : 1 ≤ M
  n : 1 ≤ N
  a : 1 ≤ A
  ax : A ≤ M*N
  small : 32*B < M*N
  b : 1 ≤ B
  big : 10^24 ≤ T
  pos : 0 < p
  upper : (p:ℝ) ≤ T*(M*N)
  lower : M*N ≤ T*p
  log : 1 + Real.log p ≤ T
  powers : (p:ℝ) ≤ (M*N)^20
  budget : Budget (M*N) T
  layers : LayerBound (M*N) T

/-- A fixed layer of the selected graph. The row and column coordinates
remain signed throughout. -/
structure Sheet (d : ℕ) where
  M : ℝ
  N : ℝ
  A : ℝ
  B : ℝ
  T : ℝ
  p : ℕ
  D : ℕ
  c : ℤ
  β : ℝ
  f : ℤ → ℝ
  g : ℤ → ℝ
  S : Finset ℤ
  E : Finset Edge
  x : Edge → ℚ
  k : Edge → ℕ
  a : Edge → (ZMod d)ˣ
  par : Parameters M N A B T p
  pos : 0 < D
  lim : ((d*D:ℕ):ℝ) ≤ A
  smooth : Smooth d D
  cop : c.natAbs.Coprime d
  geo : Geometry M E
  right : ∀ e ∈ E, e.2 ∈ S
  box : Box M S
  grid : Grid S p g
  coord : ∀ e ∈ E, Coord d D c (diff e) (x e) (k e) (a e)
  den : ∀ e ∈ E, ((x e).den:ℝ) ≤ A
  bound : ∀ e ∈ E, ((x e).den:ℝ)*(1+N*|β|) ≤ B
  lift : ∀ e ∈ E, |g e.2-f e.1-x e-β/diff e| ≤ 4/(M*N)

namespace Sheet

variable {d : ℕ} (C : Sheet d)

def P := d*C.D
def X := C.M*C.N
def J := 1+C.N*|C.β|
def I (s t : ℤ) := 1+C.N*|C.β*((t:ℝ)-s)|/C.M
def K := ⌊C.A^2/(C.P:ℝ)^2⌋₊
def paths (s t : ℤ) := column C.E s ∩ column C.E t
def angle (s t r : ℤ) := C.x (r,s) - C.x (r,t)
def units (s t r : ℤ) := (C.a (r,s),C.a (r,t))
def key (s t r : ℤ) := (C.angle s t r,C.units s t r)
def groups (s t : ℤ) := (C.paths s t).image (C.key s t)
def angles (s t : ℤ) := (C.paths s t).image (C.angle s t)

theorem mp : 0 < C.M := zero_lt_one.trans_le C.par.m
theorem np : 0 < C.N := zero_lt_one.trans_le C.par.n
theorem ap : 0 < C.A := zero_lt_one.trans_le C.par.a
theorem bp : 0 < C.B := zero_lt_one.trans_le C.par.b
theorem xp : 0 < C.X := mul_pos C.mp C.np
theorem tp : 0 < C.T := C.par.budget.pos
theorem pp : (0:ℝ) < C.p := by exact_mod_cast C.par.pos

theorem j1 : 1 ≤ C.J := by unfold J; have := C.np; simp [show 0 ≤ C.N*|C.β| by positivity]
theorem i1 (s t : ℤ) : 1 ≤ C.I s t := by
  have := C.mp;have := C.np
  unfold I
  exact le_add_of_nonneg_right (by positivity)

theorem ip (s t : ℤ) : 0 < C.I s t := zero_lt_one.trans_le (C.i1 s t)

theorem dl : (d:ℝ) ≤ C.P := Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ C.pos)

theorem tau : (d.divisors.card:ℝ) ≤ C.T :=
  C.par.budget.tau d ((C.dl.trans C.lim).trans
    (C.par.ax.trans (le_self_pow₀ C.par.budget.scale (by decide))))

theorem data : Data d C.D C.p C.c C.T :=
  ⟨C.par.budget.one,C.pos,C.par.pos,C.cop,C.par.log,C.tau,fun i hi =>
    C.par.budget.tau i ((Nat.cast_le.mpr hi.le).trans C.par.powers)⟩

theorem mem_paths {s t r : ℤ} :
    r ∈ C.paths s t ↔ (r,s) ∈ C.E ∧ (r,t) ∈ C.E := by
  simp [paths]

theorem sides {s t r : ℤ} (hr : r ∈ C.paths s t) : s ∈ C.S ∧ t ∈ C.S :=
  ⟨C.right _ ((C.mem_paths).mp hr).1,C.right _ ((C.mem_paths).mp hr).2⟩

variable [NeZero d]
theorem Ppos : 0 < C.P := C.data.pp
theorem p1 : 1 ≤ (C.P:ℝ) := by exact_mod_cast C.Ppos
theorem prec : 0 < (C.P:ℝ) := zero_lt_one.trans_le C.p1

end Sheet

end
end
end Collisions.Pairs

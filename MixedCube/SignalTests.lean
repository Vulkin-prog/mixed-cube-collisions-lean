module

public import MixedCube.ZeroSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Cancellation for the primitive determinant fibre at frequency zero -/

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

variable [NeZero m] {β : Point} {D₀ : ℤ} {ω : Point → Point}


def signalAt (Q : Quad p) (m : ℕ) [NeZero m] (β : Point) (ω : Point → Point) (x : Point) :=
  raw m β x (ω x) * Q.weight x

structure Ready (Q : Quad p) (H R U : ℝ) (m n j : ℕ) : Prop where
  chart : Chart Q H
  rad : 0 ≤ R
  step : 0 < j
  period : j*m ≤ p
  size : R+2*p ≤ n
  forms : 4*H*R ≤ n
  third : ((Q.a 2).den.divisors.card:ℝ) ≤ U
  counts : ∀ q : ℕ, q ≤ m → (q.divisors.card:ℝ) ≤ U

omit [Fact p.Prime] [NeZero m] in
theorem Ready.nn (h : Ready Q H R U m n j) : 0 ≤ U :=
  (Nat.cast_nonneg _).trans h.third

theorem Ready.zero (h : Ready Q H R U m n j) (hs : Piece R n k s)
    (hz : ∀ x ∈ s, x ≠ 0) (hw : ∀ x, primitive x → det x (ω x) = D₀) (β : Point) :
    Tests (visible s) (signalAt Q m β ω) (bill Q n k j R U) := by
  let B := reduceAxis m β
  let _ : NeZero B.d := ⟨B.hd.ne'⟩
  let G := B.band D₀
  have hn : Q.nums 3 ≠ 0 := by
    intro he
    have hh := h.chart.distinct 0 3 (by decide) (by decide)
    simp [he,det] at hh
  let C := reader hn
  have he (x : Point) : (G.table C).effect Q x = G.value (red B.d x) :=
    G.table_eq B.prim Q C x
  have ht := (G.table C).primitive_sum h.chart h.rad h.step
    ((Nat.mul_le_mul_left j B.le).trans h.period) h.size h.forms h.third
    (h.counts _ ((G.table C).upper.trans B.le)) hs hz
    (fun x => by rw [he];exact G.unit _)
  intro t
  refine le_trans (le_of_eq ?_) (ht t)
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have hv := (mem_visible.mp hx).2
  rw [sharp,he,signalAt]
  exact congrArg (fun z => wave t x * (z * Q.weight x)) (B.band_eq hv (hw x hv)).symm

end
end
end Collisions.Zero

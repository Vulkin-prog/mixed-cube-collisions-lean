module

public import MixedCube.AspectScale
public import MixedCube.GateHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Arithmetic and geometric inputs at the scales of Section 10 -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks Axes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}

variable {f : ℝ} {a₁ a₂ : ℝ} {i : Fin F.levels}

variable [NeZero m] {R₀ : Finset (Residue m)} {I₀ : Finset ℤ}
  {j₀ : ZMod m} {τ : Residue m} {v₀ : (ZMod m)ˣ}

variable {W₀ : Point → Point → ℂ} {χ : Point → ℂ}

variable [Fact p.Prime]


structure RowsReady (Q : Quad p) (L U : ℝ) : Prop where
  rows : ∀ i, size (Q.nums i) ≤ L^4
  den : ∀ i, ((Q.a i).den:ℝ) ≤ L^4
  distinct : ∀ i j : Fin 4, i < 2 → i < j → det (Q.nums i) (Q.nums j) ≠ 0
  arc : ∀ i : Fin 4, i < 2 → Zero.smallArc (Q.f i)
  small : Zero.two Q ≤ U^2/L^20

structure Feasible (F : Tube) (Q : Quad p) (L Y M U : ℝ) (m c : ℕ) : Prop where
  aspect : Aspect F L Y M U p c
  rows : RowsReady Q L U
  smooth : Smooth F L
  bound : Boundary F Y (L^4802) (U*L^4782)
  few : F.gates.card+2 ≤ 1024
  levels : (F.levels:ℝ) ≤ Y^4
  normal : ∀ b ∈ F.gates, |(b.level:ℝ)| ≤ Y^4
  prime : L^4798 ≤ (p:ℝ)
  upper : (p:ℝ) ≤ Y^2
  period : (m:ℝ) ≤ L^98

omit [NeZero m] in
theorem RowsReady.ne (hf : RowsReady Q L U) (i : Fin 4) : Q.nums i ≠ 0 := by
  intro hi
  by_cases h : i = 0
  · have he := hf.distinct i 1 (by rw [h];decide) (by rw [h];decide)
    simp [hi,det] at he
  have he := hf.distinct 0 i (by decide) (by omega)
  simp [hi,det] at he

namespace Feasible

variable (r : Reserve L Y U) (a : Feasible F Q L Y M U m c)
include r a

omit [NeZero m] in
theorem height : Height F (horizon Y) := by
  have hs := a.bound.side
  have ht := a.smooth.box.trans hs
  refine ⟨ht.trans ((pow_le_pow_right₀ r.counts.scale (by decide)).trans r.horizon_bounds.1),?_⟩
  intro u hu i b hb x hx
  refine test_height r ((mem_axis.mp hu).trans ?_) ((size_le.mpr hx).trans ht)
    (a.bound.normals _ hb).2 (a.normal _ hb) ?_ a.bound.height
  · exact a.smooth.tall.trans ((pow_le_pow_right₀ r.one (by decide)).trans hs)
  rw [Int.cast_natCast,Nat.abs_cast]
  exact (Nat.cast_le.mpr i.isLt.le).trans a.levels

omit [NeZero m] in
theorem chart : Zero.Chart (Q.multiple c) (L^6) := by
  have ht := r.pos
  have hh : 2*L^6*L^6 < (p:ℝ) := by
    refine lt_of_lt_of_le ?_ a.prime
    calc
      _ < L*L^6*L^6 := by gcongr;linarith [r.large]
      _ ≤ _ := by rw [← pow_succ',← pow_add];exact pow_le_pow_right₀ r.one (by decide)
  refine ⟨?_,?_,?_,hh,?_,a.rows.arc⟩
  · exact_mod_cast (by linarith [r.large] : (5:ℝ) ≤ L).trans
      ((le_self_pow₀ r.one (by decide)).trans a.prime)
  · intro i
    change size ((c:ℤ) • Q.nums i) ≤ L^6
    have hc (z : ℤ) (hz : |(z:ℝ)| ≤ L^4) : |((↑c*z:ℤ):ℝ)| ≤ L^6 := by
      rw [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
      exact (mul_le_mul a.aspect.low hz (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    simp only [size,zsmul_eq_mul]
    exact max_le (hc _ ((size_fst _).trans (a.rows.rows i)))
      (hc _ ((size_snd _).trans (a.rows.rows i)))
  · intro i
    change (Q.a i).den < p
    exact Nat.cast_lt.mp ((a.rows.den i).trans_lt ((pow_lt_pow_right₀
      (show 1 < L by linarith [r.large]) (by decide : 4 < 4798)).trans_le a.prime))
  exact fun i j hi hij => scaled_det (u := Q.a i) (v := Q.a j)
    (a.rows.distinct i j hi hij) a.aspect.content

end Feasible

end
end
end Collisions.Determinant

module

public import MixedCube.ReadPeriod
public import MixedCube.ModeSurvey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Fourier expansion in only the second coordinate -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e : ℕ} {u v w l α β γ : Point} {D₀ : ℤ}


structure Band (d : ℕ) (v : Point) where
  value : Residue d → ℂ
  unit : ∀ a, ‖value a‖ ≤ 1
  support : ∀ a, value a ≠ 0 → dot (red d v) a = 0

namespace Band
variable (G : Band d v) (C : Reader u)

def sectionAt (t : ℤ) (i : ZMod d) :=
  if (spacing d C.row v:ℤ) ∣ t then G.value (C.decode t i) else 0

theorem section_unit (t : ℤ) (i : ZMod d) : ‖G.sectionAt C t i‖ ≤ 1 := by
  unfold sectionAt;split;exact G.unit _;simp

variable [NeZero d]

theorem section_energy (t : ℤ) :
    ∑ j, ‖Spectrum.ft (G.sectionAt C t) j‖^2 ≤ (spacing d C.row v:ℝ) / d := by
  rw [Spectrum.parseval,Fintype.expect_eq_sum_div_card,ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let s := univ.filter (fun i => G.sectionAt C t i ≠ 0)
  have he : ∑ i, ‖G.sectionAt C t i‖^2 = ∑ i ∈ s, ‖G.sectionAt C t i‖^2 := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro z hz h
    have hh : G.sectionAt C t z = 0 := by_contra fun he => h (mem_filter.mpr ⟨hz,he⟩)
    simp [hh]
  rw [he]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ =>
    pow_le_one₀ (by positivity) (G.section_unit C t i))).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  refine Nat.cast_le.mpr (C.support v t s ?_)
  intro i hi
  apply G.support
  have hh := (mem_filter.mp hi).2
  exact fun he => hh (by simp [sectionAt,he])

def table : Table d (spacing d C.row v) where
  entry t := Spectrum.ft (G.sectionAt C t)
  aux := C.aux
  pos := spacing_pos _ _
  upper := spacing_le _ _
  live t j h := by
    by_contra he
    exact h (by simp [Spectrum.ft,sectionAt,he])
  energy := G.section_energy C

theorem table_eq (hv : primitive v) (Q : Quad p) (C : Reader (Q.nums 3)) (x : Point) :
    (G.table C).effect Q x = G.value (red d x) := by
  rw [Table.effect]
  simp only [Table.slot,table,Spectrum.inversion,sectionAt,C.read]
  split
  · rfl
  · next h =>
    exact Eq.symm (by_contra fun he => h (C.divides hv (G.support _ he)))

end Band

end
end
end Collisions.Zero

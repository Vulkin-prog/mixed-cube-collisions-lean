module

public import MixedCube.AngleCount
public import MixedCube.AngleRanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Number of possible rational differences and unit pairs per pair of vertices -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

namespace Sheet

variable {d : ℕ} (C : Sheet d) {r r' s t : ℤ} {θ φ : ℚ}

abbrev Label (d : ℕ) := ℚ × (ZMod d)ˣ × (ZMod d)ˣ

def weight (s t : ℤ) := (Nat.gcd ((t-s)/(C.D:ℤ)).natAbs d:ℝ)

theorem angle_mem (hr : r ∈ C.paths s t) : C.angle s t r ∈ C.angles s t :=
  mem_image_of_mem _ hr

theorem classes (hr : r ∈ C.paths s t) :
    (C.D:ℤ) ∣ t-s ∧ Valid C.D C.c ((t-s)/C.D) (C.angle s t r) (C.units s t r) := by
  obtain ⟨hs,ht⟩ := C.mem_paths.mp hr
  exact pair_codes C.pos (C.coord _ hs) (C.coord _ ht)

theorem coords_cop (h : θ ∈ C.angles s t) : (idx C.P θ).Coprime C.P := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  obtain ⟨hs,ht⟩ := C.mem_paths.mp hr
  exact idx_cop (C.coord _ hs) (C.coord _ ht) C.smooth

theorem breadth_pos : 0 < C.breadth := by
  have := C.ap; have := C.bp; have := C.xp
  unfold breadth; positivity

variable [NeZero d]

theorem tau_idx (ht : θ ∈ C.angles s t) : ((idx C.P θ).divisors.card:ℝ) ≤ C.T := by
  have hz : (1:ℝ) ≤ (C.P:ℝ)^2 := one_le_pow₀ C.p1
  apply C.par.budget.tau
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hz).trans
    ((C.index_prod ht).1.trans ((pow_le_pow_left₀ C.ap.le C.par.ax 2).trans
      (pow_le_pow_right₀ C.par.budget.scale (by decide))))

theorem count_units (hθ : θ ∈ C.angles s t) :
    (((C.groups s t).filter fun z => z.1 = θ).card:ℝ) ≤
      C.T*(2*Real.sqrt d*C.weight s t) := by
  let W := (C.groups s t).filter fun z => z.1 = θ
  have hh : Set.InjOn Prod.snd (↑W : Set (Label d)) := by
    intro i hi j hj he
    exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he
  have hv : ∀ z ∈ W.image Prod.snd, Valid C.D C.c ((t-s)/C.D) θ z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
    rw [← he]
    exact (C.classes hr).2
  rw [← card_image_of_injOn hh]
  refine (pair_root_count ((C.coords_cop hθ).of_dvd_right (dvd_mul_right ..)) C.cop hv).trans ?_
  have h1 := C.tp
  refine mul_le_mul C.tau (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity) h1.le
  unfold weight
  rw [Real.sqrt_le_left (by positivity)]
  exact le_self_pow₀ (by exact_mod_cast Nat.gcd_pos_of_pos_right _ (NeZero.pos d)) (by decide)

theorem groups_count (s t : ℤ) :
    ((C.groups s t).card:ℝ) ≤ C.breadth*(C.T*(2*Real.sqrt d*C.weight s t)) := by
  have ht := C.tp
  have hw : 0 ≤ C.weight s t := Nat.cast_nonneg _
  refine (fibre_sum Prod.fst ?_ (fun _ h => C.count_units h)).trans
    (mul_le_mul_of_nonneg_right (C.angles_bound s t) (by positivity))
  intro i hi
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  exact C.angle_mem hr

end Sheet

end
end
end Collisions.Pairs

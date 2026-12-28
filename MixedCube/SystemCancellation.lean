module

public import MixedCube.SystemShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Nonzero face frequency gives a saving to arbitrary order -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {P : α → ι → ZMod p} {Q : β → ι → ZMod q} {e : Equiv.Perm α}
    {U : ι → ZMod p → ℂ} {V : ι → ZMod q → ℂ} {ν : ι → ZMod q}
    {s : ι → ℕ} {u₀ : ℕ → ℝ}

variable [Fintype ι] [NeZero p] [NeZero q]


omit [NeZero p] in
theorem plane_norm (ν y : ι → ZMod q) : ‖planeWave ν y‖ = 1 := by
  simp [planeWave,norm_prod,wave_norm]

theorem Moves.phase (he : Moves P e S) (ν : ι → ZMod q) {a : α}
    (hn : ∀ i ∈ S, P (e a) i ≠ 0) :
    planeWave ν (reduced q P (e a)) = wave (∑ i ∈ S, ν i) 1 * planeWave ν (reduced q P a) := by
  refine wave_translate ν (fun i => ?_)
  by_cases hi : i ∈ S
  · have hh : (P a i).val + 1 < p := by
      by_contra! h
      have hk : (P a i).val+1 = p := by have := (P a i).val_lt;omega
      apply hn i hi
      rw [he,ite_eq_left hi,← ZMod.natCast_zmod_val (P a i),← Nat.cast_one,← Nat.cast_add,hk]
      simp
    rw [reduced,reduced,he,ite_eq_left hi,ite_eq_left hi]
    simpa only [Nat.cast_one,Nat.cast_add] using
      congrArg (fun z : ℕ => (z:ZMod q)) ((val_shift_one (P a i) 1).trans (Nat.mod_eq_of_lt hh))
  rw [reduced,reduced,he,ite_eq_right hi,ite_eq_right hi,add_zero,add_zero]

theorem Moves.transition (he : Moves P e S) (hu : ∀ i, Sample X C δ n (U i))
    (hn : (n:ℝ) < X/2) (ν : ι → ZMod q) :
    Transition e n (amplitudeAt P U) (fun a => planeWave ν (reduced q P a))
      (wave (∑ i ∈ S, ν i) 1) := by
  intro a ha k hk
  have hh : ¬∀ i ∈ S, P (e a) i ≠ 0 := fun h => ha (he.phase ν h)
  push Not at hh
  obtain ⟨i,hi,hh⟩ := hh
  refine prod_eq_zero (mem_univ i) ?_
  by_contra hg
  have ht := ((hu i).support _ hg).1
  rw [he.iterate _ hi,hh,zero_add,ZMod.val_natCast] at ht
  exact not_lt.mpr ht (lt_of_le_of_lt (by exact_mod_cast (Nat.mod_le k p).trans hk) hn)

def saving (n b : ℕ) (B C δ : ℝ) := C^b*(B^4*(2^b*δ))^n

theorem Moves.saving_le [Fintype α] [Nonempty α] (he : Moves P e S) (hs : #S = 4)
    (hu : ∀ i, Sample X C δ n (U i)) (hn : (n:ℝ) < X/2) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hb : ∀ i, (addOrderOf (ν i):ℝ) ≤ B) (hz : ∑ i ∈ S, ν i ≠ 0) :
    ‖𝔼 a, amplitudeAt P U a * planeWave ν (reduced q P a)‖ ≤
      saving n (Fintype.card ι) B C δ := by
  exact cancellation (he.transition hu hn ν) (wave_norm ..) (fun a => plane_norm ..)
    (by positivity : 0 ≤ B^4) ((chord hz).trans (mul_le_mul_of_nonneg_right
      (face_order hs hb) (norm_nonneg _))) (he.control hC hδ hu)

end
end
end Collisions.Separate

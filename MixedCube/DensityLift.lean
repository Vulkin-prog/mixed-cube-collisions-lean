module

public import MixedCube.TiledSurvey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Density of multiples in a short interval of representatives -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [NeZero p] {F G : ZMod p → ℂ} {t : ℝ}


def dens (m d : ℕ) := (m.gcd d:ℝ)/m

theorem dens_nn (m d : ℕ) : 0 ≤ dens m d := by unfold dens;positivity

theorem shrink (h : (m:ℤ) ∣ (d:ℤ)*a) : (m:ℤ) ∣ (m.gcd d:ℤ)*a := by
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at h ⊢
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (dvd_mul_right ..) h

omit [NeZero p] in
theorem dens_min (hm : 0 < m) (hp : m ≤ p) (d : ℕ) : 1 ≤ (p:ℝ) * dens m d := by
  have hg : (1:ℝ) ≤ m.gcd d := by exact_mod_cast Nat.gcd_pos_of_pos_left d hm
  rw [dens,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (m:ℝ)),one_mul]
  exact (Nat.cast_le.mpr hp).trans (le_mul_of_one_le_right (by positivity) hg)

omit [NeZero p] in
theorem lift_count {s : Finset (ZMod p)} (hm : 0 < m) (hp : m ≤ p) (hd : ℕ)
    (hu : 1 ≤ U) (hs : ∀ z ∈ s, ∃ t : ℤ,
      (t:ZMod p) = z ∧ |(t:ℝ)| ≤ U*p ∧ (m:ℤ) ∣ (hd:ℤ)*t) :
    (s.card:ℝ) ≤ 3 * (U*(p*dens m hd)) := by
  have hh : 1 ≤ U * (p*dens m hd) := one_le_mul_of_one_le_of_one_le hu (dens_min hm hp _)
  let g := m.gcd hd
  refine le_trans (Nat.cast_le.mpr ?_) (axis_size hh)
  refine card_le_card_of_surjOn (fun i : ℤ => ((i*m/g:ℤ):ZMod p)) ?_
  intro z hz
  obtain ⟨t,rfl,ht,hdv⟩ := hs z hz
  let i := (g:ℤ)*t / m
  have he : i*m = (g:ℤ)*t := Int.ediv_mul_cancel (shrink hdv)
  refine ⟨i,mem_axis.mpr ?_,?_⟩
  · have hn : (0:ℝ) < m := by positivity
    have hir : (i:ℝ)*m = (g:ℝ)*t := by exact_mod_cast he
    rw [dens,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hn]
    rw [show |(i:ℝ)| * m = |(i:ℝ)*m| by rw [abs_mul,abs_of_pos hn],hir,abs_mul,Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ g)).trans_eq (by unfold g;ring)
  · have hgp : 0 < (g:ℤ) := Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_left hd hm)
    dsimp only
    rw [he,Int.mul_ediv_cancel_left _ hgp.ne']

theorem supported_expect {g : ZMod p → ℝ} (hm : 0 < m) (hp : m ≤ p) (hd : ℕ)
    (hu : 1 ≤ U) (hb : 0 ≤ B) (hg : ∀ z, g z ≤ B)
    (he : ∀ z, g z ≠ 0 → ∃ t : ℤ,
      (t:ZMod p) = z ∧ |(t:ℝ)| ≤ U*p ∧ (m:ℤ) ∣ (hd:ℤ)*t) :
    (𝔼 z, g z) ≤ 3 * U * dens m hd * B := by
  let s := univ.filter (fun z => g z ≠ 0)
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,div_le_iff₀ (by exact_mod_cast hm.trans_le hp : 0 < (p:ℝ))]
  have hs : ∑ z, g z = ∑ z ∈ s, g z := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro z hz h
    exact by_contra fun hne => h (mem_filter.mpr ⟨hz,hne⟩)
  rw [hs]
  refine (sum_le_sum (fun z _ => hg z)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hx := lift_count (s := s) hm hp hd hu (fun z hz => he z (mem_filter.mp hz).2)
  exact (mul_le_mul_of_nonneg_right hx hb).trans_eq (by ring)

theorem l2_short (hm : 0 < m) (hp : m ≤ p) (hd : ℕ)
    (hu : 1 ≤ U) (hg : ∀ z, ‖F z‖ ≤ 1) (he : ∀ z, F z ≠ 0 → ∃ t : ℤ,
      (t:ZMod p) = z ∧ |(t:ℝ)| ≤ U*p ∧ (m:ℤ) ∣ (hd:ℤ)*t) :
    l2 F ≤ √(3*U*dens m hd) := by
  apply Real.sqrt_le_sqrt
  refine (supported_expect hm hp hd hu zero_le_one
    (fun z => pow_le_one₀ (norm_nonneg _) (hg z) (n := 2)) ?_).trans_eq (mul_one _)
  exact fun z hz => he z (fun he => hz (by simp [he]))

end
end
end Collisions.Zero

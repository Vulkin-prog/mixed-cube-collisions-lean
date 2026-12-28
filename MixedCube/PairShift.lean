module

public import MixedCube.PairClasses
public import MixedCube.PairModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Embedding a pair of fractions in the positive extension -/

namespace Collisions.Pairs
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {x x' i θ : ℚ} {m m' h c : ℤ} {d D k k' P : ℕ}

variable {a b : (ZMod d)ˣ}


variable [NeZero d] {s t r : ℤ}

theorem same_tag (hx : Coord d D c (s-r) x k a) (hy : Coord d D c (t-r) x' k' b) :
    ((d*D:ℕ):ℤ) ∣ tag D (s,a)-tag D (t,b) := by
  convert dvd_sub hy.stripe hx.stripe using 1
  unfold tag; dsimp; ring

theorem top_real (P : ℕ) (θ : ℚ) :
    (idx P θ:ℝ)*(P*(θ:ℝ)) = top P θ := by
  exact_mod_cast congrArg (Rat.cast (K := ℝ)) (top_eq P θ)

theorem shift_residue (hD : 0 < D)
    (ht : (top (d*D) θ:ZMod d) = (idx (d*D) θ:ZMod d)*c*((a⁻¹).val-(b⁻¹).val)) :
    ∃ y ∈ range (D*idx (d*D) θ), ∃ j : ℤ,
      (θ:ℝ) = c*((rep a⁻¹:ℝ)-rep b⁻¹)/((d:ℝ)*D) + y/((D:ℝ)*idx (d*D) θ) + j := by
  let n := idx (d*D) θ
  have hn : 0 < n := idx_pos ..
  have hd := NeZero.pos d
  have he : (d:ℤ) ∣ top (d*D) θ - (n:ℤ)*c*(rep a⁻¹-rep b⁻¹) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [rep_eq,rep_eq,ht]
    exact sub_self _
  obtain ⟨z,hz⟩ := he
  let q := D*n
  have hq : (0:ℤ) < q := by unfold q; positivity
  let y := (z%(q:ℤ)).toNat
  have hy : (y:ℤ) = z%(q:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have hy' : y < q := by exact_mod_cast (hy.trans_lt (Int.emod_lt_of_pos _ hq))
  let j := z/(q:ℤ)
  refine ⟨y,mem_range.mpr hy',j,?_⟩
  have hw : (y:ℤ) + (D*n:ℕ)*j = z := by rw [hy];exact Int.emod_add_mul_ediv ..
  have hr : (n:ℝ)*(d*D*(θ:ℝ)) - n*c*((rep a⁻¹:ℝ)-rep b⁻¹) =
      (d:ℝ)*(y+D*n*(j:ℝ)) := by
    have hh := congrArg (Int.cast (R := ℝ)) hz
    rw [← hw] at hh
    push_cast at hh
    have h1 := top_real (d*D) θ
    rw [Nat.cast_mul] at h1
    rw [← h1] at hh
    exact hh
  change (θ:ℝ) = _ + y/((D:ℝ)*n) + j
  field_simp
  linarith

theorem pair_shift (hD : 0 < D) (hx : Coord d D c (s-r) x k a)
    (hy : Coord d D c (t-r) x' k' b) (g : ℤ → ℝ) :
    ∃ y ∈ range (D*idx (d*D) (x-x')), ∃ j : ℤ,
      point D c g (s,a)-point D c g (t,b) - y/((D*idx (d*D) (x-x'):ℕ):ℝ) =
        g s-g t-((x-x':ℚ):ℝ)+j := by
  obtain ⟨y,hy',j,hj⟩ := shift_residue hD (c := c) (top_residue hx hy)
  refine ⟨y,hy',j,?_⟩
  rw [hj,Nat.cast_mul]
  unfold point; dsimp; ring

end
end
end Collisions.Pairs

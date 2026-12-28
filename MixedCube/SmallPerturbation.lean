module

public import MixedCube.NearbyRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Removing integer errors from a line with a small non-affine perturbation -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M K θ w d : ℝ} {S : Finset ℤ} {l m : ℤ} {u : ℤ → ℝ}

/-- Once the rational slope is removed, exactly the original tolerance w
remains. In particular it need not be of the size of the perturbation. -/
theorem remove_fraction (hm : 1 ≤ M) (hk : 12 ≤ K) (hn : 4096*M*(w+d) ≤ K)
    (hs : K ≤ S.card) (h : ∀ i ∈ S, |(i:ℝ)| ≤ 2*M ∧ |(i:ℝ)-l| ≤ 2*M)
    (he : ∀ i ∈ S, Near (((i:ℝ)-l)*θ-u i) w) (hu : ∀ i ∈ S, |u i| ≤ d) :
    ∃ a : ℝ, ∀ i ∈ S, |((i:ℝ)-l)*a-u i| ≤ w := by
  have hp := zero_lt_one.trans_le hm
  have hk' : 0 < K := by linarith
  have hh (i : ℤ) (hi : i ∈ S) : Hits M θ (-l*θ) (w+d) i :=
    ⟨(h i hi).1,((he i hi).add (Near.abs (hu i hi))).change (by ring) le_rfl⟩
  obtain ⟨q,p,hq,_,hb,hc,_⟩ := Recurrence.linear_test hm hk hn hs hh
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  refine ⟨θ-p/q,fun i hi => ?_⟩
  obtain ⟨z,hz⟩ := he i hi
  have hw := (abs_nonneg _).trans hz
  have hd := (abs_nonneg _).trans (hu i hi)
  have hz' : |((i:ℝ)-l)*θ-z| ≤ w+d := by
    rw [show ((i:ℝ)-l)*θ-z = (((i:ℝ)-l)*θ-u i-z)+u i by ring]
    exact (abs_add_le ..).trans (add_le_add hz (hu i hi))
  have hl : (i-l)*p-q*z = 0 := by
    apply tiny_integer
    push_cast
    rw [show ((i:ℝ)-l)*p-q*z =
      q*(((i:ℝ)-l)*θ-z)-((i:ℝ)-l)*(q*θ-p) by ring]
    refine (abs_sub ..).trans_lt ?_
    rw [abs_mul,abs_mul ((i:ℝ)-l),abs_of_pos hq']
    refine (add_le_add (mul_le_mul hb hz' (abs_nonneg _) (by positivity))
      (mul_le_mul (h i hi).2 hc (abs_nonneg _) (by positivity))).trans_lt ?_
    field_simp
    linarith
  have hf := congrArg (Int.cast (R := ℝ)) hl
  push_cast at hf
  convert hz using 2
  field_simp
  linarith

theorem reciprocal_gap {i j : ℤ} {a B : ℝ} (hm : 0 < M)
    (hi : M < (i:ℝ) ∧ (i:ℝ) ≤ 2*M) (hj : M < (j:ℝ) ∧ (j:ℝ) ≤ 2*M)
    (hi' : M < (i:ℝ)-l ∧ (i:ℝ)-l ≤ 2*M) (hj' : M < (j:ℝ)-l ∧ (j:ℝ)-l ≤ 2*M)
    (he : |((i:ℝ)-l)*a-B/i| ≤ w) (hf : |((j:ℝ)-l)*a-B/j| ≤ w) :
    |B| * ((i:ℝ)-j) ≤ 8*w*M^2 := by
  have hip := hm.trans hi.1
  have hjp := hm.trans hj.1
  have hu := hm.trans hi'.1
  have hv := hm.trans hj'.1
  have h1 := mul_le_mul (mul_le_mul hi.2 hj.2 hjp.le (by positivity))
    (mul_le_mul hj'.2 he (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
  have h2 := mul_le_mul (mul_le_mul hi.2 hj.2 hjp.le (by positivity))
    (mul_le_mul hi'.2 hf (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
  have h3 : |B| * |((i:ℝ)-j)| * ((i:ℝ)+(j-l)) ≤ 16*w*M^3 := by
    rw [← abs_mul,← abs_of_pos (add_pos hip hv),← abs_mul]
    rw [show B*((i:ℝ)-j)*(i+(j-l)) =
        i*(j:ℝ)*((j-l)*(((i:ℝ)-l)*a-B/i))-i*(j:ℝ)*((i-l)*(((j:ℝ)-l)*a-B/j))
        by field_simp;ring]
    refine (abs_sub ..).trans ?_
    simp only [abs_mul,abs_of_pos hip,abs_of_pos hjp,abs_of_pos hu,abs_of_pos hv]
    linarith
  apply le_of_mul_le_mul_right _ hm
  have hg := mul_le_mul_of_nonneg_left (show 2*M ≤ (i:ℝ)+(j-l) by linarith)
    (show 0 ≤ |B| * |((i:ℝ)-j)| by positivity)
  linarith [mul_le_mul_of_nonneg_left (le_abs_self ((i:ℝ)-j)) (show 0 ≤ |B| * M by positivity)]

end
end
end Collisions.Graph

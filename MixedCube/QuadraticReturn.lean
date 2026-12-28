module

public import MixedCube.ShortMultiples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A quadratic recurrence with a squared inverse density loss -/

namespace Collisions.Recurrence
open Finset Complements Complements.Rows Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {M D X T w α ν ζ : ℝ} {s : Finset ℤ} {j r : ℤ}

namespace Test
variable (h : Test X T M D w α ν ζ s)
include h

theorem second_narrow : 4096*radius M D*(48*w/threshold M D) ≤ M/T := by
  have hd := h.dp
  have hm := h.mp
  have ht := h.budget.pos
  have hu : D^2*w ≤ 1 := by linarith [h.narrow]
  have hv := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ T*D^2)
  unfold radius threshold
  field_simp
  linarith [h.large,show 0 ≤ T*D^2 by positivity]

/-- A non-asymptotic version of Lemma 2.1, allowing signed inputs. -/
theorem reduced :
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧ IsCoprime (q:ℤ) p ∧
      (q:ℝ) ≤ 10^11*T*D^2 ∧ M^2*|q*α-p| ≤ 120000*T*D^2*w := by
  have hd := h.dp
  have hm := h.mp
  have ht := h.budget.pos
  have hw := h.nonneg
  have he : 12 ≤ M/T := by
    rw [le_div_iff₀ ht]
    linarith [h.large,mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) h.density) ht.le]
  have hh (i : ℤ) (hi : i ∈ points M D w α) :
      Hits (radius M D) α 0 (48*w/threshold M D) i := by
    obtain ⟨hl,_,hn⟩ := mem_filter.mp hi
    exact ⟨(Plane.mem_axis.mp hl).trans (by linarith [h.radii.1]),by simpa using hn⟩
  obtain ⟨q,p,hq,ha,hb,hc,_⟩ := linear_test h.radii.1 he h.second_narrow h.many hh
  refine ⟨q,p,hq,ha,hb.trans ?_,(mul_le_mul_of_nonneg_left hc (sq_nonneg M)).trans ?_⟩
  · unfold radius
    field_simp
    norm_num
  · unfold threshold
    field_simp
    linarith

end Test

/-- Lemma 2.1. The input saving and the requested output loss may be
specified independently. The same threshold in X works for all phases. -/
theorem lemma_2_1 {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ (M δ w α ν ζ : ℝ) (s : Finset ℤ), M ≤ X →
      0 < δ → δ ≤ 1 → X^η ≤ δ^2*M → X^η*w ≤ δ^2 → δ*M ≤ s.card →
      (∀ i ∈ s, 1 ≤ (i:ℝ) ∧ (i:ℝ) ≤ 4*M) →
      (∀ i ∈ s, Near (α*(i:ℝ)^2+ν*i+ζ) w) →
      ∃ (q : ℕ) (p : ℤ), 0 < q ∧ IsCoprime (q:ℤ) p ∧
        (q:ℝ) ≤ X^ε/δ^2 ∧ M^2*|q*α-p| ≤ X^ε*w/δ^2 := by
  let e := min η ε/2
  have ep : 0 < e := by unfold e;positivity
  have ea : e < η := by unfold e;linarith [min_le_left η ε]
  have eb : e < ε := by unfold e;linarith [min_le_right η ε]
  filter_upwards [budget_eventually ep,eventually_rpow_dominates (10^16) ea,
    eventually_rpow_dominates (10^11) eb] with X hb h1 h2 M δ w α ν ζ s hu hd hl hm hw hc hs hh
  have hx := zero_lt_one.trans_le hb.scale
  have mp : 0 < M := pos_of_mul_pos_right ((by positivity : 0 < X^η).trans_le hm) (sq_nonneg _)
  obtain ⟨i,hi⟩ := card_pos.mp (by exact_mod_cast (mul_pos hd mp).trans_le hc)
  have wp := (hh i hi).nonneg
  have h : Test X (X^e) M (1/δ) w α ν ζ s := by
    refine ⟨hb,hu,(one_le_div hd).mpr hl,?_,wp,?_,?_,?_,hh⟩
    · field_simp
      linarith
    · have h3 : 10^7 ≤ X^η := by linarith [hb.one]
      field_simp
      linarith [mul_le_mul_of_nonneg_right h3 wp]
    · intro z hz
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one (hs z hz).1)]
      exact (hs z hz).2
    · field_simp
      linarith
  obtain ⟨q,p,hq,ha,hb',hc'⟩ := h.reduced
  refine ⟨q,p,hq,ha,hb'.trans ?_,hc'.trans ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith [mul_le_mul_of_nonneg_right h2 wp,show 0 ≤ X^e*w by positivity]

end
end
end Collisions.Recurrence

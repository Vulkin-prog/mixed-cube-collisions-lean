module

public import MixedCube.PairMoment
public import MixedCube.ParameterLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Lemma 3.1 for arbitrary subpower losses and comparable grid size -/

namespace Collisions.Pairs
open Finset Graph Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {M N A B T V b : ℝ} {S : Finset ℤ} {E : Finset Edge} {p : ℕ}
  {f g : ℤ → ℝ} {i : ℚ} {x : Edge → ℚ}


def pathError (M A B : ℝ) (p d : ℕ) :=
  A^2/((d:ℝ)^2*p) + Real.sqrt d/M + B*A^3/((d:ℝ)^2*Real.sqrt d*p*M)

theorem normalized {d : ℕ} (h : Parameters M N A B T p) (hd : 0 < d) (hv : 0 ≤ V) :
    envelope M N A B p d V/M^3 ≤ T*(V/M^2+pathError M A B p d) := by
  have hm := zero_lt_one.trans_le h.m
  have hn := zero_lt_one.trans_le h.n
  have ha := zero_lt_one.trans_le h.a
  have hb := zero_lt_one.trans_le h.b
  have hp := h.pos
  have ht := h.budget.pos
  have hs : 0 < Real.sqrt d := by positivity
  have he : envelope M N A B p d V/M^3 =
      V/M^2 + A^2/((d:ℝ)^2*p) + Real.sqrt d/M +
      B*A^3/((d:ℝ)^2*Real.sqrt d*(M*N)*M) := by
    unfold envelope
    field_simp
    ring_nf
    simp only [Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [he,pathError,← add_assoc,← add_assoc,mul_add]
  refine add_le_add (le_mul_of_one_le_left (by positivity) h.budget.one) ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hw := mul_le_mul_of_nonneg_left h.upper
    (by positivity : 0 ≤ B*A^3*(d:ℝ)^2*Real.sqrt d*M)
  linarith

/-- Lemma 3.1. The energy includes the diagonal. The right side
counts equality on the circle, with arbitrary real representatives. -/
theorem lemma_3_1 {δ C : ℝ} (hδ : 0 < δ) (hc : 1 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N A B b : ℝ) (p : ℕ) (f g : ℤ → ℝ) (S : Finset ℤ)
      (E : Finset Edge) (i : ℚ) (x : Edge → ℚ), X = M*N → 1 ≤ M → 1 ≤ N →
      1 ≤ A → A ≤ X → 1 ≤ B → 32*B < X → Comparable X C p → Geometry M E →
      Box M S → Grid S p g → (∀ e ∈ E, e.2 ∈ S) →
      (∀ e ∈ E, Mark M N A B b f g e i (x e)) →
      moment M E/M^3 ≤ X^δ*(((equalPairs S g).card:ℝ)/M^2+pathError M A B p i.den) ∧
      (A ≤ M → moment M E/M^3 ≤ X^δ*(1/(i.den:ℝ)+pathError M A B p i.den)) := by
  let u := δ/14
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [eventual_parameters hc hu] with X hz M N A B b p f g S E i x he
    hm hn hA ha hB hb hp geo box hg hs marks
  have h := hz M N A B p he hm hn hA ha hB hb hp
  have hm' := zero_lt_one.trans_le hm
  have hx : 0 < X := he.symm ▸ zero_lt_one.trans_le h.budget.scale
  have resulting (V : ℝ) (hv : ((equalPairs S g).card:ℝ) ≤ V ∨ A ≤ M ∧ M^2/i.den ≤ V)
      (hv' : 0 ≤ V) :
      moment M E/M^3 ≤ X^δ*(V/M^2+pathError M A B p i.den) := by
    refine (div_le_div_of_nonneg_right (fixed_fraction h geo box hg hs marks hv)
      (by positivity)).trans ?_
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left (normalized h i.den_pos hv') (by positivity :
      0 ≤ (X^u)^13)).trans_eq ?_
    rw [← mul_assoc,← pow_succ,← Real.rpow_mul_natCast hx.le]
    congr 2
    unfold u; norm_num
  refine ⟨resulting _ (Or.inl le_rfl) (by positivity),fun hA' => ?_⟩
  have hh := resulting _ (Or.inr ⟨hA',le_rfl⟩) (by positivity)
  rwa [show M^2/i.den/M^2 = 1/(i.den:ℝ) by have := i.den_pos;field_simp] at hh

end
end
end Collisions.Pairs

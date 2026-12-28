module

public import MixedCube.CommonDen
public import MixedCube.ScaleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The opening-edge conclusion with named fractions and their lifts -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b Δ : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m a c : ℤ} {q d : ℕ} {e k : Edge} {f g : ℤ → ℝ}

variable {x u : ℚ}

theorem Mark.close (h : Scale M N R T) (geo : Geometry M E) (he : e ∈ E)
    (hu : Mark M N (denomLimit R T) (T^9*R^6) b f g e u x) :
    |g e.2-f e.1-x| ≤ errorLimit R T/(4*x.den*(M*N)) := by
  have hr := h.rp
  have ht := h.tp
  have hm := h.mp
  have hn := h.np
  have hd : 0 < (x.den:ℝ) := by exact_mod_cast x.den_pos
  have hl : M ≤ (diff e:ℝ) := by rw [diff,Int.cast_sub];exact (geo.size e he).1.le
  have hi := hm.trans_le hl
  have hh : |g e.2-f e.1-x| ≤ 4/(M*N) + |b-u|/M := by
    have hu' := abs_sub (g e.2-f e.1-x-(b-u)/diff e) (-((b-u)/diff e))
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_div,abs_of_pos hi] at hu'
    exact hu'.trans (add_le_add hu.lift (div_le_div_of_nonneg_left (abs_nonneg _) hm hl))
  refine hh.trans ?_
  unfold errorLimit
  have hc : 16*T^9*R^6 ≤ T^10*R^6 :=
    h.mono (by norm_num) (by decide) le_rfl
  field_simp
  linarith [hu.budget,show 0 ≤ (x.den:ℝ)*N*|b-u| by positivity]

/-- At each opening edge the selected rational x and the rational u attached
to the pair obey m x = u modulo one. For small M the value u itself is common. -/
structure Selection (M N R A B C b : ℝ) (f g : ℤ → ℝ)
    (E F : Finset Edge) (u x : Edge → ℚ) : Prop where
  subset : F ⊆ E
  many : M^2/(2*R) ≤ F.card
  positive : 1 ≤ A
  order : A ≤ B
  consecutive : ∀ e ∈ F, 0 < (key E e).2 ∧ ((key E e).2:ℝ) ≤ 100000*R ∧
    (e.1+(key E e).2,e.2) ∈ E
  mark : ∀ e ∈ F, Mark M N A B b f g e (u (key E e)) (x e)
  close : ∀ e ∈ F, |g e.2-f e.1-x e| ≤ B/(4*(x e).den*(M*N))
  common : M ≤ R^9 → ∃ v : ℚ, (v.den:ℝ) ≤ C ∧ ∀ e ∈ F, u (key E e) = v

theorem OpenData.select {Q : Edge → ℕ} (h : OpenData M N R T b f g E Q) :
    Selection M N R (denomLimit R T) (errorLimit R T) (T^6*R^4) b f g E
      (chosen M R T E) (value Q b) (fraction Q f g E) := by
  have hr := h.scale.rp
  have ht := h.scale.tp
  have h1 := h.scale.density
  have h2 := h.scale.one
  refine ⟨chosen_edges,h.total,one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ h2) (one_le_pow₀ h1),?_,?_,?_,
    fun _ he => Mark.close h.scale h.geo (chosen_edges he) (h.marked he),?_⟩
  · exact mul_le_mul (pow_le_pow_right₀ h2 (by decide)) (pow_le_pow_right₀ h1 (by decide))
      (by positivity) (by positivity)
  · intro i hi
    obtain ⟨hk,hu,he⟩ := useful_key h.scale h.geo (chosen_useful hi)
    exact ⟨hu,(le_abs_self _).trans (Plane.mem_axis.mp (mem_product.mp hk).2),he⟩
  · intro i hi
    have hh := h.marked hi
    exact ⟨hh.product,hh.den,hh.budget.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h2 (by decide)) (by positivity)),hh.lift⟩
  · intro hm
    have hl := hm.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n := 64) h2))
    obtain ⟨i,hi⟩ := h.has_edge
    exact ⟨_,h.common_den hl hi,h.agree hl hi⟩

end
end
end Collisions.Graph

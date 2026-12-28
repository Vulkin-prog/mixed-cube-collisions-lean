module

public import MixedCube.SystemFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # A finite separation estimate including all Fourier expansion costs -/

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

variable {L₀ : (ι → ZMod q) → Prop}


structure Thin [NeZero q] (B : ℝ) (V : ZMod q → ℂ) : Prop where
  mass : cost V ≤ B
  order : ∀ ξ, ft V ξ ≠ 0 → (addOrderOf ξ:ℝ) ≤ B

theorem cost_nn [NeZero q] (V : ZMod q → ℂ) : 0 ≤ cost V :=
  sum_nonneg fun _ _ => norm_nonneg _

variable [Fintype ι] [NeZero p] [NeZero q]

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]


theorem Bridge.separate (h : Bridge P Q X L₀) (hu : ∀ i, Sample X C δ n (U i))
    (hn : (n:ℝ) < X/2) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hv : ∀ i, Thin B (V i)) :
    ‖form P (sample U V) - form P U*form Q V‖ ≤
      B^Fintype.card ι * saving n (Fintype.card ι) B C δ := by
  let L := saving n (Fintype.card ι) B C δ
  have hL : 0 ≤ L := by unfold L saving; positivity
  have ht : ∑ ν, ‖tensor V ν‖ ≤ B^Fintype.card ι := by
    rw [tensor_norm]
    exact (prod_le_prod₀ (fun _ _ => cost_nn _) (fun i _ => (hv i).mass)).trans_eq (by simp)
  rw [form_difference]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht hL))
  rw [sum_mul]
  refine sum_le_sum fun ν _ => ?_
  rw [norm_mul]
  by_cases he : tensor V ν = 0
  · rw [he,norm_zero,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h.single hu hn hC hδ
    (fun i => (hv i).order _ (tensor_zero he i))) (norm_nonneg _)

omit [NeZero p] [Fintype α] [Nonempty α] [Nonempty β] in
theorem Bridge.resonant (h : Bridge P Q X L₀) (he : form Q V ≠ 0) :
    ∃ ν, L₀ ν ∧ ∀ i, ft (V i) (ν i) ≠ 0 := by
  by_contra ht
  apply he
  rw [form_periodic]
  refine sum_eq_zero fun ν _ => ?_
  by_cases hc : tensor V ν = 0
  · rw [hc,zero_mul]
  obtain ⟨_,_,hz,_,_,hm⟩ := h.move ν (fun hh => ht ⟨ν,hh,tensor_zero hc⟩)
  rw [mean_zero hm hz,mul_zero]

end
end
end Collisions.Separate

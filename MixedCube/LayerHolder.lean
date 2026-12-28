module

public import MixedCube.BandMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Hölder with any positive integral exponent up to the number of factors -/

namespace Collisions.Layers
open Finset Real Complements Model
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {ι α : Type*} {m R u v n q p j d : ℕ} {a D B M : ℝ} {S : Finset ι}
    {T : Finset α} {g : α → ℝ} {f : ι → α → ℝ}
    {k : ι → ℕ} {A : Finset (Finset ι)} {w : ι → ℕ → ℝ}


def powerMean (m : ℕ) (T : Finset α) (g : α → ℝ) :=
  (∑ x ∈ T, g x^m)^((m:ℝ)⁻¹)

theorem powerMean_nn (hg : ∀ x ∈ T, 0 ≤ g x) (m : ℕ) :
    0 ≤ powerMean m T g :=
  Real.rpow_nonneg (sum_nonneg fun x hx => pow_nonneg (hg x hx) _) _

theorem powerMean_pow (hm : 0 < m) (hg : ∀ x ∈ T, 0 ≤ g x) :
    powerMean m T g ^ m = ∑ x ∈ T, g x ^ m :=
  Real.rpow_inv_natCast_pow (sum_nonneg fun x hx => pow_nonneg (hg x hx) _) hm.ne'

theorem powerMean_bound (hm : 0 < m) (hg : ∀ x ∈ T, 0 ≤ g x) {x : α}
    (hx : x ∈ T) : g x ≤ powerMean m T g := by
  apply le_of_pow_le_pow_left₀ hm.ne' (powerMean_nn hg m)
  rw [powerMean_pow hm hg]
  exact single_le_sum (f := fun x => g x ^ m) (fun y hy => pow_nonneg (hg y hy) _) hx

theorem holder_card (hm : 0 < m) (hs : m ≤ #S) (hf : ∀ i ∈ S, ∀ x ∈ T, 0 ≤ f i x)
    (hu : ∀ i ∈ S, ∑ x ∈ T, f i x^m ≤ 1) :
    ∑ x ∈ T, ∏ i ∈ S, f i x ≤ 1 := by
  have hn := hm.trans_le hs
  have hp : (0:ℝ) < #S := by exact_mod_cast hn
  have ht (x : α) (hx : x ∈ T) : ∏ i ∈ S, f i x ≤ (∑ i ∈ S, f i x^m) / #S := by
    have hu' (i : ι) (hi : i ∈ S) : f i x ≤ 1 := by
      apply le_of_pow_le_pow_left₀ hm.ne' zero_le_one
      rw [one_pow]
      exact (single_le_sum (f := fun y => f i y ^ m)
        (fun y hy => pow_nonneg (hf i hi y hy) _) hx).trans (hu i hi)
    have he := Real.geom_mean_le_arith_mean S (fun _ => 1) (fun i => f i x ^ #S)
      (fun _ _ => zero_le_one) (by simpa using hp)
      (fun i hi => pow_nonneg (hf i hi x hx) _)
    simp only [Real.rpow_one,sum_const,nsmul_eq_mul,mul_one,one_mul,prod_pow] at he
    rw [← Real.rpow_natCast_mul (prod_nonneg fun i hi => hf i hi x hx),
      mul_inv_cancel₀ hp.ne',Real.rpow_one] at he
    exact he.trans (div_le_div_of_nonneg_right (sum_le_sum fun i hi =>
      pow_le_pow_of_le_one (hf i hi x hx) (hu' i hi) hs) hp.le)
  refine (sum_le_sum ht).trans ?_
  rw [← sum_div,sum_comm,div_le_iff₀ hp,one_mul]
  simpa using sum_le_sum hu

theorem holder (hm : 0 < m) (hs : m ≤ #S) (hf : ∀ i ∈ S, ∀ x ∈ T, 0 ≤ f i x) :
    (∑ x ∈ T, ∏ i ∈ S, f i x) ≤ ∏ i ∈ S, powerMean m T (f i) := by
  by_cases h : ∀ i ∈ S, 0 < powerMean m T (f i)
  · have hh := holder_card (T := T) (f := fun i x => f i x / powerMean m T (f i))
      hm hs (fun i hi x hx => div_nonneg (hf i hi x hx) (h i hi).le)
    have hm' : (0:ℝ) < ∏ i ∈ S, powerMean m T (f i) := prod_pos h
    simp only [prod_div_distrib,← sum_div,div_le_iff₀ hm',one_mul] at hh
    refine hh fun i hi => ?_
    have hp := pow_pos (h i hi) m
    simp only [div_pow,← sum_div]
    rw [div_le_iff₀ hp,one_mul,powerMean_pow hm (hf i hi)]
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  rw [sum_eq_zero]
  · exact prod_nonneg fun j hj => powerMean_nn (hf j hj) _
  exact fun x hx => prod_eq_zero hi (le_antisymm
    ((powerMean_bound hm (hf i hi) hx).trans he) (hf i hi x hx))

end
end
end Collisions.Layers

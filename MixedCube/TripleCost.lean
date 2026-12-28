module

public import MixedCube.TripleInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A common majorant for freely varying product intervals -/

namespace Collisions.Projection
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Bilinear Central
open FreeNumerator (freeRate primary)

variable {M₀ E : ℝ} {a₁ a₂ : ℕ → ℂ}

open PrimeVariance.Sift (modulus bucket bucket_upper below_modulus bucket_iff modulus_le)
open Sampling.Arc (mode mode_add mode_norm coef_le)
open FreeNumerator.Cut (weight weight_sum weight_pos)
variable {ξ₀ : ZMod (modulus T)} {I₀ : ℕ × ℕ}

theorem cut_cost (ht : 4 ≤ T) (hz : Logs T Z) :
    ∑ s : ZMod (modulus T), 2*weight s ≤ Z^2 := by
  rw [← mul_sum]
  have hl := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (modulus T)) : 0 < (modulus T:ℝ)) (modulus_le ht)
  rw [Real.log_pow] at hl
  have hh := hz.log
  rw [Real.log_mul (by norm_num) hz.xp.ne'] at hh
  have h := FreeNumerator.Cut.weight_sum (modulus T)
  have he : 2 ≤ Z := (by norm_num : (2:ℝ) ≤ 2^20).trans hz.big
  norm_num at hl
  nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem cut_triple (ht : 4 ≤ T) (hz : Logs T Z) (hs : support T U V N)
    (h : ∀ s : ZMod (modulus T),
      triple a W Q U V N (factor T s u) (factor T s v) (factor T s G) ≤ A) (ha : 0 ≤ A) :
    ∑ q ∈ moduli a Q, maximum q a W U V N u v G ≤ Z^2*A := by
  calc
    _ ≤ ∑ q ∈ moduli a Q, ∑ s : ZMod (modulus T), 2*weight s *
          ‖single q a W U V N (factor T s u) (factor T s v) (factor T s G)‖ := by
        refine sum_le_sum fun q _ => ciSup_le fun I => ?_
        rw [separate hs]
        refine (norm_sum_le ..).trans (sum_le_sum fun s _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (interval_weight (by linarith) I s) (norm_nonneg _)
    _ = ∑ s : ZMod (modulus T), 2*weight s *
          triple a W Q U V N (factor T s u) (factor T s v) (factor T s G) := by
        rw [sum_comm]
        exact sum_congr rfl fun s _ => by rw [← mul_sum];rfl
    _ ≤ ∑ s : ZMod (modulus T), 2*weight s * A :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s)
          (mul_nonneg (by norm_num) (weight_pos _).le)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (cut_cost ht hz) ha

theorem point_factor (hu : Point U Z u) (T : ℝ) (s : ZMod (modulus T)) :
    Point U Z (factor T s u) := fun i hi => (factor_norm ..).trans_le (hu i hi)

theorem support_of (hu : 0 ≤ U) (hv : 0 ≤ V) (hn : 0 ≤ N) (hh : 8*(U*V*N) ≤ T) :
    support T U V N := by
  intro i hi j hj n hk
  push_cast
  refine le_trans ?_ hh
  calc
    _ ≤ 2*U*(2*V)*(2*N) :=
        mul_le_mul (mul_le_mul (((inside hu).mp hi).2) (((inside hv).mp hj).2)
          (by positivity) (by positivity)) (((inside hn).mp hk).2) (by positivity) (by positivity)
    _ = _ := by ring

end
end
end Collisions.Projection

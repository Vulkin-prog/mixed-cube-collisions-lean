module

public import MixedCube.HighLifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Averaging over the shared box with variable periods -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification Plane.Columns
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {A₁ A₂ Z₁ Z₂ : Point} {h h₁ h₂ : ℕ} {P : Finset Point}

variable {I₁ I₂ I₃ I₄ : Finset Pattern}

variable {α β : ZMod o} {γ : Residue o} {F : Finset (Residue o)} {a₁ a₂ : ℕ}

def density (F : Finset (Residue o)) := (F.card:ℝ)/(o:ℝ)^2

theorem one_density (ho : 0 < o) (he : o ≤ e) (Y : ℝ) (F : Finset (Residue o)) :
    density F*(e:ℝ)^2 ≤ ∑ X ∈ highBox Y e, if red o X ∈ F then (1:ℝ) else 0 := by
  let : NeZero o := ⟨ho.ne'⟩
  let U := F ×ˢ (range (e/o+1) ×ˢ range (e/o+1))
  have hi : U.card ≤ ((highBox Y e).filter (fun X => red o X ∈ F)).card := by
    refine card_le_card_of_injOn (representatives Y) ?_ (representatives_inj Y).injOn
    intro v hv
    exact mem_filter.mpr ⟨representatives_mem (F := F) he Y hv,
      (representatives_red Y v).symm ▸ (mem_product.mp hv).1⟩
  rw [sum_boole]
  refine le_trans ?_ (Nat.cast_le.mpr hi)
  have hc : (e:ℝ) ≤ o*(((e/o:ℕ):ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ e ho).le
  simp only [U,density,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2)
    (by positivity : 0 ≤ (F.card:ℝ))).trans_eq (by ring)

theorem mean_count {m₀ : ι → ℕ} (F : (i : ι) → Finset (Residue (m₀ i)))
    (he : 0 < e) (hm : ∀ i ∈ S, 0 < m₀ i ∧ m₀ i ≤ e)
    (hu : ∀ X ∈ highBox Y e, ((S.filter (fun i => red (m₀ i) X ∈ F i)).card:ℝ) ≤ U) :
    (∑ i ∈ S, density (F i)) ≤ 4*U := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (e:ℝ)^2)
  rw [sum_mul]
  refine (sum_le_sum (s := S) (fun i hi =>
    one_density (hm i hi).1 (hm i hi).2 Y (F i))).trans ?_
  rw [sum_comm]
  simp_rw [sum_boole]
  refine (sum_le_sum hu).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,high_card]
  ring

end
end
end Collisions.Column

module

public import MixedCube.AtPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # One translate of the sampling box avoids every exceptional line -/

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

def sample (z : ℤ) (e : ℕ) : Finset ℤ := Icc (z+1) (z+2*e)
def highBox (Y : ℝ) (e : ℕ) := sample 0 e ×ˢ sample ⌊Y^7⌋ e

theorem sample_card (z : ℤ) (e : ℕ) : (sample z e).card = 2*e := by
  rw [sample,Int.card_Icc]
  omega

theorem high_card (Y : ℝ) (e : ℕ) : ((highBox Y e).card:ℝ) = 4*(e:ℝ)^2 := by
  rw [highBox,card_product,sample_card,sample_card]
  push_cast
  ring

theorem high_mem (hy : 2 ≤ Y) (he : (e:ℝ) ≤ Y) (hx : X ∈ highBox Y e) :
    0 < X.1 ∧ |(X.1:ℝ)| ≤ Y^2 ∧ Y^7 < |(X.2:ℝ)| ∧ |(X.2:ℝ)| ≤ Y^8 := by
  have hp : 0 < Y := by linarith
  obtain ⟨hl,hr⟩ := mem_product.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hl
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp hr
  have ht : (2:ℝ)*e ≤ Y^2 := by nlinarith
  have hu : (X.1:ℝ) ≤ 2*e := by exact_mod_cast (show X.1 ≤ 2*e by omega)
  have hv : (X.2:ℝ) ≤ (⌊Y^7⌋:ℝ)+2*e := by exact_mod_cast h₄
  have ha : Y^7 < (X.2:ℝ) := (Int.lt_floor_add_one _).trans_le (by exact_mod_cast h₃)
  rw [abs_of_pos (show (0:ℝ) < X.1 by exact_mod_cast (show 0 < X.1 by omega)),
    abs_of_pos ((by positivity : 0 < Y^7).trans ha)]
  refine ⟨by omega,hu.trans ht,ha,?_⟩
  have hu' := pow_le_pow_right₀ (show 1 ≤ Y by linarith) (show 2 ≤ (7:ℕ) by decide)
  nlinarith only [hv,Int.floor_le (Y^7),ht,hu',mul_le_mul_of_nonneg_right hy
    (by positivity : 0 ≤ Y^7)]

theorem high_ne (hy : 2 ≤ Y) (he : (e:ℝ) ≤ Y) (hx : X ∈ highBox Y e)
    (ha : CompactRow Y A) : dot A X ≠ 0 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := high_mem hy he hx
  intro hh
  by_cases hu : A.2 = 0
  · rw [dot,hu,zero_mul,add_zero] at hh
    exact ha.1 (Prod.ext ((mul_eq_zero.mp hh).resolve_right h₁.ne') hu)
  have hv : (1:ℝ) ≤ |(A.2:ℝ)| := by
    exact_mod_cast (show 1 ≤ |A.2| from Int.add_one_le_of_lt (abs_pos.mpr hu))
  have hd : A.2*X.2 = -(A.1*X.1) := by unfold dot at hh;linarith
  have ht : |(A.2:ℝ)| *  |(X.2:ℝ)| = |(A.1:ℝ)| *  |(X.1:ℝ)| := by
    rw [← abs_mul,← abs_mul,← Int.cast_mul,← Int.cast_mul,hd,Int.cast_neg,abs_neg]
  refine h₃.not_ge ((le_mul_of_one_le_left (abs_nonneg _) hv).trans ?_)
  rw [ht]
  exact (mul_le_mul ha.2.1 h₂ (abs_nonneg _) (by exact pow_nonneg (by linarith) _)).trans_eq
    (by ring)

theorem probe_high (hy : 2 ≤ Y) (he : (e:ℝ) ≤ Y) (hc : 0 < c)
    (hu : (c:ℝ) ≤ Y^2) (hx : X ∈ highBox Y e) : Probe Y (c • X) := by
  intro A ha
  have ht : 1 ≤ Y := by linarith
  have hp := zero_lt_one.trans_le ht
  have heq : dot A (c • X) = c*dot A X := by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [heq]
  refine ⟨mul_ne_zero hc.ne' (high_ne hy he hx ha),?_⟩
  obtain ⟨_,h₂,_,h₄⟩ := high_mem hy he hx
  simp only [dot,Int.cast_mul,Int.cast_add]
  rw [abs_mul,abs_of_pos (show (0:ℝ) < c by exact_mod_cast hc)]
  refine (mul_le_mul hu (abs_add_le ..) (abs_nonneg _) (sq_nonneg _)).trans ?_
  rw [abs_mul,abs_mul]
  have hl := h₂.trans (pow_le_pow_right₀ ht (by decide : 2 ≤ 8))
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul ha.2.1 hl (abs_nonneg _) (by positivity))
    (mul_le_mul ha.2.2 h₄ (abs_nonneg _) (by positivity))) (sq_nonneg _)).trans ?_
  refine le_trans (le_of_eq (by ring : _ = 2*Y^15)) ?_
  exact (mul_le_mul_of_nonneg_right hy (by positivity)).trans
    ((by ring : Y*Y^15 = Y^16).le.trans (pow_le_pow_right₀ ht (by decide)))

end
end
end Collisions.Column

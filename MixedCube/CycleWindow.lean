module

public import MixedCube.SignedAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Exact integer reads and the two small cyclic norms -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column Determinant
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}

variable {θ θ₁ θ₂ : Packet} {σ₀ σ₁ : (Bool × Bool) × (Bool × Bool)} {x y : Point}
    {B₁ B₂ : Finset (Point × Point)}

variable {φ φ₁ φ₂ : (ℕ × ℕ) × (ℕ × ℕ)} {f₁ f₂ : ℕ × ℕ}
    {d₁ d₂ d₃ d₄ : ℕ}

variable {M₀ : ℕ} {S₀ T₀ : Point → Point → Prop} {W₀ : Point → Point → ℂ}
  {α β : Point} {a₁ a₂ a₃ a₄ : ℤ}

variable {v₀ : (ZMod M₀)ˣ} {τ : Residue M₀} {E₀ : Finset (Residue M₀)}

variable {Q₁ Q₂ : Quad p₀} {i i₁₀ : Fin 4} {e₁₀ : Equiv.Perm (Fin 4)}


def cycle (p : ℕ) (F : ℤ → ℂ) (z : ZMod p) := F z.val

structure Uniform (w : Stage) (p : ℕ) [NeZero p] (F : ℤ → ℂ) : Prop where
  control : Controlled w F
  lower : 10*w.M < (p:ℝ)
  upper : (p:ℝ) ≤ w.x^10*w.M
  small : gowersNorm 3 (cycle p F) ≤ w.x^10/w.L^10

theorem star_three [NeZero p₀] (f : ZMod p₀ → ℂ) : gowersNorm 3 (star f) = gowersNorm 3 f := by
  have hh (h) : multiplicativeDerivative (star f) h = star (multiplicativeDerivative f h) := by
    funext x
    simp [multiplicativeDerivative,mul_comm]
  have he : gowersNorm 3 (star f) ^ (2 ^ (1+2)) = gowersNorm 3 f ^ (2 ^ (1+2)) := by
    rw [gowersNorm_derivative 1,gowersNorm_derivative 1]
    simp_rw [hh]
    simp only [show 1+1 = (2:ℕ) from rfl,Insertion.star_two]
  exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : (2^(1+2):ℕ) ≠ 0)
    (gowersNorm_nonneg 2 _) he.le) (le_of_pow_le_pow_left₀ (by decide : (2^(1+2):ℕ) ≠ 0)
    (gowersNorm_nonneg 2 _) he.ge)

namespace Uniform
variable [NeZero p₀] (h₇ : Uniform w p₀ F)
include h₇

theorem unit (x : ZMod p₀) : ‖cycle p₀ F x‖ ≤ 1 := h₇.control.1 _

theorem half (hx : F t ≠ 0) : 2*|t| < (p₀:ℤ) := by
  have hh := (h₇.control.2 _ hx).1
  rw [abs_of_pos (pos_dyad hh)]
  have he := mem_dyad.mp hh
  exact_mod_cast (show 2*(t:ℝ) < p₀ by linarith [h₇.lower,w.mp])

theorem arc : Zero.smallArc (cycle p₀ F) := by
  intro z hz
  have hh := h₇.half (t := z.val) hz
  rw [abs_of_nonneg (Int.natCast_nonneg _)] at hh
  omega

theorem exact (t : ℤ) :
    (if 2*|t| < (p₀:ℤ) then cycle p₀ F t else 0) = F t := by
  split
  next ht =>
    have h₈ := abs_le.mp (le_refl |t|)
    have hcast : ((t:ZMod p₀).val:ℤ) = if t < 0 then t+p₀ else t := by
      have hh := ZMod.natCast_zmod_val (t:ZMod p₀)
      have hl := ZMod.val_lt (t:ZMod p₀)
      have hm := (ZMod.intCast_eq_intCast_iff _ _ p₀).mp
        (by rw [Int.cast_natCast,hh] : (((t:ZMod p₀).val:ℤ):ZMod p₀) = (t:ZMod p₀))
      by_cases hn : t < 0
      · rw [ite_eq_left hn]
        have hj := Int.modEq_iff_dvd.mp hm
        exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
          (show (p₀:ℤ) ∣ ((t:ZMod p₀).val:ℤ)-(t+p₀) by
            rw [← sub_sub];exact dvd_sub (by simpa using dvd_neg.mpr hj) (dvd_refl _))
          (by omega))
      rw [ite_eq_right hn]
      exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        (Int.modEq_iff_dvd.mp hm) (by omega))).symm
    rw [cycle,hcast]
    split
    next hn =>
      have he : F t = 0 := by
        by_contra h
        exact hn.not_ge (pos_dyad (h₇.control.2 _ h).1).le
      rw [he];by_contra h;have := h₇.half h;have := le_abs_self (t+(p₀:ℤ));omega
    rfl
  next ht => exact (not_not.mp (mt h₇.half ht)).symm

theorem read (hd : d ≠ 0) (hh : dot A x = d*t) :
    (axisForm A d hd).read (cycle p₀ F) (dot (axisForm A d hd).num x) = F t := by
  rw [form_read hd hh,h₇.exact]

theorem read_conj (hd : d ≠ 0) (hh : dot A x = d*t) :
    (axisForm A d hd).read (star (cycle p₀ F)) (dot (axisForm A d hd).num x) = conj (F t) := by
  rw [form_read hd hh,← h₇.exact t]
  split <;> simp

end Uniform

end
end
end Collisions.Bilinear

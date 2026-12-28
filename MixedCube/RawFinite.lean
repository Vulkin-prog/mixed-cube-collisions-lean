module

public import MixedCube.RestoreRaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The finite version of the bilinear estimate for unrestricted gcd -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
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

variable {F₀ : ZMod p₀ → ℂ} {d₀ e₀ k₀ : ℕ}

theorem finite_raw [Fact p₀.Prime] (hf : ∀ m ∈ dyad w.M, F m = F₀ m)
    (hu : ∀ z, ‖F₀ z‖ ≤ 1) (hl : 10*w.M < (p₀:ℝ)) (hh : (p₀:ℝ) ≤ w.x^10*w.M)
    (hg : gowersNorm 3 F₀ ≤ w.x^6/w.L^10) (hb : Budget (w.Y^2) w.x)
    (hξ : ∀ n ∈ dyad w.N, ‖ξ n‖ ≤ 1) :
    (raw w.M w.N w.Q w.a F ξ)^2 ≤ w.x^14*w.Y^4/w.A := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hc := clean_uniform hf hu hl hh hg
  have hi (n) : ‖localN w ξ n‖ ≤ 1 := by
    unfold localN
    split
    · exact hξ n ‹_›
    simp
  have ht := controlled_raw hc hb hi
  have he := restore_raw (F := F) w (fun m h => by rw [hf m h];exact hu _) hξ
  have ha : (w.x^4*w.Y^2/w.A)^2 ≤ w.x^13*w.Y^4/w.A := by
    rw [div_pow,mul_pow,← pow_mul,← pow_mul]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (w.mono (by decide)) (by positivity))
      w.ap (le_self_pow₀ w.aone (by decide))
  have hn : 0 ≤ raw w.M w.N w.Q w.a F ξ := sum_nonneg fun _ _ => norm_nonneg _
  refine (pow_le_pow_left₀ hn he 2).trans ?_
  have h₂ (u v : ℝ) : (u+v)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u-v)]
  refine (h₂ ..).trans ?_
  calc
    _ ≤ 2*(w.x^13*w.Y^4/w.A+w.x^13*w.Y^4/w.A) :=
      mul_le_mul_of_nonneg_left (add_le_add ha ht) (by norm_num)
    _ = 4*w.x^13*w.Y^4/w.A := by ring
    _ ≤ _ := by
      rw [show w.x^14 = w.x*w.x^13 by ring]
      gcongr
      linarith [w.large]

end
end
end Collisions.Bilinear

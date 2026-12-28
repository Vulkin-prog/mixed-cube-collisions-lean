module

public import MixedCube.HyperbolaScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The finite congruence estimate for arbitrary translated intervals -/

namespace Collisions.Bezout
open Finset Real Filter Residues.Hyperbola
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {q d i j m n r s k u v : ℕ} {a : (ZMod q)ˣ}
    {X Y Z A B C D E H K M N L U V Δ δ σ ε : ℝ} {S T : Finset ℤ}
    {b w x y : ℤ} {P : Finset (ℤ × ℤ)} {ι : Type*}

namespace Control

variable [NeZero q]
variable (h : Control q d Δ Z)
include h


theorem main_term (hC : 1 ≤ C) (hΔ : Δ ≤ C) :
    (1+C*q/d)*(1+Δ*q/d)/q ≤ 4*C*(Δ*q/(d:ℝ)^2) := by
  have hd := h.step
  have hq := NeZero.pos q
  have hΔ' := h.width
  have hc := zero_lt_one.trans_le hC
  have he : (d:ℝ) ≤ C*q :=
    h.enough.trans (mul_le_mul_of_nonneg_right hΔ (Nat.cast_nonneg _))
  have hi {x : ℝ} (hh : (d:ℝ) ≤ x) : 1 ≤ x/d := (one_le_div (by positivity)).mpr hh
  have h₁ : 1+C*q/d ≤ 2*(C*q/d) := by linarith [hi he]
  have h₂ : 1+Δ*q/d ≤ 2*(Δ*q/d) := by linarith [hi h.enough]
  exact (div_le_div_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (Nat.cast_nonneg _)).trans_eq (by field_simp;norm_num)

theorem estimate (hc : d.Coprime q) (hC : 1 ≤ C) (hΔ : Δ ≤ C)
    (hs : Progression d (C*q) S) (ht : Progression d (Δ*q) T)
    (hp : P ⊆ S ×ˢ T) (ha : ∀ z ∈ P, (z.1:ZMod q)*(z.2:ZMod q) = a.val) :
    (P.card:ℝ) ≤ 340*C*(Δ*q/(d:ℝ)^2) := by
  have hc' := zero_lt_one.trans_le hC
  have hΔ' := h.width
  refine (completion_bound h.step hc hs ht hp ha (by positivity) (by positivity)
    (common_cap h.step hC (by positivity) le_rfl)
    (common_cap h.step hC (by positivity)
      (mul_le_mul_of_nonneg_right hΔ (Nat.cast_nonneg _)))).trans ?_
  linarith only [h.main_term hC hΔ,h.error hC]

end Control

theorem uniform_control :
    ∀ᶠ q : ℕ in atTop, ∀ {d : ℕ} {Δ : ℝ}, 0 < d → 0 < Δ →
      (d:ℝ)^2 ≤ Δ*(q:ℝ)^(1/3:ℝ) → Control q d Δ ((q:ℝ)^(1/24:ℝ)) := by
  have he : (0:ℝ) < 1/24 := by norm_num
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (budget_eventually he),ht.eventually (Graph.log_cost he 1)]
    with q hb hl d Δ hd hΔ hu
  refine ⟨hd,hΔ,hb.one,?_,hb.tau q (le_self_pow₀ hb.scale (by decide)),hl,?_⟩
  · rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),show (1:ℝ)/24*↑(8:ℕ) = 1/3 by norm_num]
  exact hu

end
end
end Collisions.Bezout

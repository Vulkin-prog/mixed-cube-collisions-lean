module

public import MixedCube.InterceptCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Absorbing the two endpoint costs in the intercept estimate -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N D T w H μ b : ℝ} {S : Finset ℤ}
  {q : ℕ} {a t i j : ℤ} {f : ℤ → ℤ}

namespace Residual
variable (h : Residual M N w H μ b q a t S f)
include h

theorem force (hd : 0 < D) (hs : M/D ≤ S.card) (ht : (q.divisors.card:ℝ) ≤ T)
    (h1 : 10^8*T*D*Real.sqrt q ≤ M) (h2 : 10^8*T*D*q ≤ N)
    (h3 : 10^8*T*D*w ≤ 1) (hm : 8*M*|H| < |μ|) :
    (q:ℝ)*M*|μ| ≤ 10^7*T*D*Real.sqrt q*w := by
  have hp := h.qr
  have hx := h.mp
  have hy := h.np
  have hw := h.small
  have hu : 0 < |μ| := lt_of_le_of_lt (by positivity) hm
  have he : 10^6*T*Real.sqrt q ≤ (M/D)/100 := by field_simp;linarith
  have hf : 10^6*T*(q*M/N) ≤ (M/D)/100 := by field_simp;linarith
  have hg : 4*10^6*T*M*w ≤ (M/D)/25 := by field_simp;linarith
  have hb : (M/D)/2 ≤ 4*10^6*T*Real.sqrt q*w/(|μ| * q) := by
    have hh := hs.trans (h.total hm ht)
    rw [show 10^6*T*(Real.sqrt q+q*M*|μ|)*(4*w/|μ|/q) =
      4*10^6*T*Real.sqrt q*w/(|μ| * q)+4*10^6*T*M*w by field_simp] at hh
    linarith [div_pos hx hd]
  have hc := (le_div_iff₀ (by positivity : 0 < |μ| * (q:ℝ))).mp hb
  have hr := mul_le_mul_of_nonneg_right hc hd.le
  rw [show M/D/2*(|μ| * q)*D = M*|μ| * q/2 by field_simp] at hr
  linarith [show 0 ≤ M*|μ| * q by positivity]

theorem intercept (hd : 1 ≤ D) (ht : 10^24 ≤ T) (hs : M/D ≤ S.card)
    (ha : (q.divisors.card:ℝ) ≤ T) (hq : (q:ℝ) ≤ 10^11*T*D^2)
    (hb : 10^20*T^2*D^3 ≤ N) (hm : 10^16*T^2*D^2 ≤ M)
    (hs' : 10^8*T*D*w ≤ 1) (hl : (q:ℝ)*M^2*|H| ≤ 120000*T*D^2*w) :
    (q:ℝ)*M*|μ| ≤ T^3*D^2*w := by
  have hx := h.mp
  have hp := h.qr
  have hw := h.small
  have hd' := zero_lt_one.trans_le hd
  have ht' : 0 < T := by linarith
  have hsqrt : Real.sqrt q ≤ 10^6*T*D := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine hq.trans ?_
    field_simp
    linarith
  rcases le_or_gt |μ| (8*M*|H|) with hμ|hμ
  · have he := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ (q:ℝ)*M)
    refine le_trans (by linarith : (q:ℝ)*M*|μ| ≤ 960000*T*D^2*w) ?_
    apply mul_le_mul_of_nonneg_right _ hw
    field_simp
    linarith [le_self_pow₀ (by linarith : 1 ≤ T) (by decide : (2:ℕ) ≠ 0)]
  have he : 10^8*T*D*q ≤ N := by
    have hh := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 10^8*T*D)
    linarith [show 0 ≤ T^2*D^3 by positivity]
  have h1 : 10^8*T*D*Real.sqrt q ≤ M := by
    have hh' := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 10^8*T*D)
    linarith [show 0 ≤ T^2*D^2 by positivity]
  refine (h.force hd' hs ha h1 he hs' hμ).trans ?_
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans ?_) hw
  field_simp
  linarith

end Residual

end
end
end Collisions.Graph

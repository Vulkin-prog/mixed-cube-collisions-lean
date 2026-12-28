module

public import MixedCube.PartnerSavings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Absorbing the number of partners by Cauchy applied to the unweighted sum -/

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

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}


theorem absorb_partners {C : ℝ} (ha : 4 ≤ E) (hv : 0 < V) (_hn : 0 ≤ N)
    (_hk : 0 ≤ K) (hp : 0 ≤ H) (hu : 1 ≤ U) (hc : 0 ≤ C)
    (h₁ : N^2 ≤ H*(U*V+C)) (h₂ : C ≤ N*K + V/E^22)
    (h₃ : K^2*H*U ≤ V/E^42) :
    C ≤ V/E^16 := by
  have he : 1 ≤ E := by linarith
  have ht := zero_lt_one.trans_le he
  have hw : V/E^22 ≤ V/E^18 :=
    div_le_div_of_nonneg_left hv.le (by positivity) (pow_le_pow_right₀ he (by decide))
  have hl : N*K ≤ V/E^18 := by
    by_contra! h
    have hg : V < N*K*E^18 := (div_lt_iff₀ (by positivity)).mp h
    have hm : 0 < N*K := lt_trans (by positivity) h
    have hd : 3*(N*K)*E^18 < N*K*E^24 := calc
      _ = N*K*E^18*3 := by ring
      _ < N*K*E^18*E^6 := mul_lt_mul_of_pos_left
        (lt_of_lt_of_le (by linarith : 3 < E) (le_self_pow₀ he (by decide))) (by positivity)
      _ = _ := by ring
    have hh : V+C ≤ 3*(N*K)*E^18 := by
      have hh := le_mul_of_one_le_right hm.le (one_le_pow₀ (n := 18) he)
      linarith
    have hb : (N*K)^2 < (N*K)^2 := calc
      _ ≤ H*(U*V+C)*K^2 := by rw [mul_pow];gcongr
      _ ≤ K^2*H*U*(V+C) := by
        have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hc hu)
          (show 0 ≤ H*K^2 by positivity)
        linarith
      _ ≤ V/E^42*(V+C) := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ < (N*K*E^18)/E^42*(N*K*E^24) := by
        exact mul_lt_mul (div_lt_div_of_pos_right hg (by positivity))
          (hh.trans hd.le) (by positivity) (by positivity)
      _ = _ := by field_simp
    exact hb.false
  have hd : 2*(V/E^18) ≤ V/E^16 := by field_simp; nlinarith
  linarith

def allowance (w : Stage) (G : ℝ) := w.x^1000*w.A^3*G
def census (w : Stage) (G R : ℝ) :=
  ((live w G R).card:ℝ) ≤ allowance w G * w.V₀ G

theorem Band.product_small (h₀ : Band w G R J) :
    (w.x^3*w.U^2)^2*secondPrice w G*allowance w G ≤ w.V₀ G/w.A^42 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hh : w.x^1007*w.V^4*w.A^45 ≤ w.L^2*G := by
    have hh := mul_le_mul (w.v_saved 503 (by decide) 22 (by decide))
      (w.v_saved 504 (by decide) 23 (by decide)) (by positivity) w.lp.le
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) h₀.gone)
    convert hh using 1 <;> ring
  have he : w.U^4*w.T^4 = w.V^4*w.S^4 := by rw [← mul_pow,← mul_pow,w.ratio_eq]
  unfold Stage.V₀ Second.V₀ allowance secondPrice Stage.Q
  field_simp
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ w.S^4 by positivity),
    congrArg (fun z : ℝ => w.x^1007*w.A^45*z) he]

theorem Band.discard (h₀ : Band w G R J) (ht : census w G R) :
    ((dropped w G R).card:ℝ) ≤ w.V₀ G/w.A^16 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hu : 1 ≤ allowance w G :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ w.xone) (one_le_pow₀ w.aone)) h₀.gone
  have hp : 0 ≤ secondPrice w G := by unfold secondPrice;positivity
  refine absorb_partners (by linarith [w.large,w.xa] : 4 ≤ w.A) h₀.vpos
    (by positivity) (by positivity) hp hu (by positivity) (h₀.card_square.trans ?_)
    (dropped_bound h₀) h₀.product_small
  refine mul_le_mul_of_nonneg_left ?_ hp
  have he : (twins w G R).card = (live w G R).card + (dropped w G R).card := by
    rw [add_comm];exact (card_sdiff_add_card_eq_card (filter_subset _ _)).symm
  rw [he,Nat.cast_add]
  exact add_le_add_left ht _

end
end
end Collisions.Bilinear

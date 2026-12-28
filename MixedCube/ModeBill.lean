module

public import MixedCube.ModeChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Both gains with an arbitrary subpower loss -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {E T C A Q O α β γ : ℝ} {w : Point} {D₀ k₀ : ℤ} {b₁ b₂ : Frame p}
  {l : Fin 4 → Point} {G : Data d 4} {Ψ : Point → ℂ} {s : Finset (Frame p)}
    {t : Finset Point}

variable {ρ : Residue d} {u₁ u₂ : Residue p} {A₁ A₂ : Fin 4 → Point}
    {f₁ f₂ : Fin 4 → ℤ → ℂ} {c : ZMod p} {ω : Residue d → ℂ}

def aim (p : ℕ) (R A : ℝ) := R^2*(gain p*A + 1/√(p:ℝ))

theorem aim_nonneg (p : ℕ) (R : ℝ) (ha : 0 ≤ A) : 0 ≤ aim p R A := by
  unfold aim gain
  positivity

variable (hp : PrimeBand L p) (ha : 0 ≤ A)
include hp ha

theorem short_bill (R : ℝ) :
    (4+9*p/(L^5)^2)*(9*R^2/p*A) ≤ 117*aim p R A := by
  have hn := hp.prime_pos
  have hl := hp.pos
  have h₁ : 1/(p:ℝ) ≤ gain p :=
    (one_div_le_one_div_of_le (by positivity) hp.above).trans hp.gain_lower
  have h₂ : 1/(L^5)^2 ≤ gain p := by rw [← pow_mul];exact hp.gain_lower
  calc
    _ = (36*(1/(p:ℝ))+81*(1/(L^5)^2))*(R^2*A) := by field_simp;ring
    _ ≤ (36*gain p+81*gain p)*(R^2*A) := by gcongr
    _ ≤ _ := by unfold aim;linarith only [show 0 ≤ R^2*(1/√(p:ℝ)) by positivity]

theorem long_bill (R : ℝ) (hw : 1 ≤ W) :
    bandCost p R W (L^5) A ≤ 191102976*W^2*aim p R A := by
  have hl := hp.pos
  have hg := (by positivity : 0 < 1/L^10).trans_le hp.gain_lower
  have he := hp.diagonal (J := L^5) (by positivity) le_rfl
  have h₁ := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 191102976)
  have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ 1/√(p:ℝ)) (one_le_pow₀ (n := 2) hw)
  unfold bandCost aim
  rw [mul_left_comm (191102976*W^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← mul_div_assoc] at h₁
  linarith only [h₁,h₂,show 0 ≤ W^2*gain p*A by positivity]

theorem bill_price (R : ℝ) (hw : 1 ≤ W) (hn : W^n = L^5) :
    bill p n R W A ≤ 200000000*((n:ℝ)+1)*W^2*aim p R A := by
  have hm := aim_nonneg p R ha
  rw [bill,hn]
  refine (add_le_add (mul_le_mul_of_nonneg_left (long_bill hp ha R hw)
    (by positivity)) (short_bill hp ha R)).trans ?_
  have h₁ : 1 ≤ ((n:ℝ)+1)*W^2 := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by positivity)) (one_le_pow₀ hw)
  linarith only [hm,mul_le_mul_of_nonneg_right h₁ hm]

end
end
end Collisions.Axes

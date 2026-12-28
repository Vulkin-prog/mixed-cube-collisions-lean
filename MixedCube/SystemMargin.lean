module

public import MixedCube.SystemSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Quantitative separation at the sixth-root cutoff -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {P : α → ι → ZMod p} {Q : β → ι → ZMod q} {e : Equiv.Perm α}
    {U : ι → ZMod p → ℂ} {V : ι → ZMod q → ℂ} {ν : ι → ZMod q}
    {s : ι → ℕ} {u₀ : ℕ → ℝ}

variable {L₀ : (ι → ZMod q) → Prop}


def slope (X B : ℝ) := 101*B/X

def errorRate (C : ℝ) (b n : ℕ) := C^b * (2^b * 101)^n

def loss (C X : ℝ) (b : ℕ) := errorRate C b 68 / X^10

theorem errorRate_nn (hc : 0 ≤ C) (b n : ℕ) : 0 ≤ errorRate C b n :=
  by unfold errorRate; positivity

theorem loss_nn (hc : 0 ≤ C) (X : ℝ) (b : ℕ) : 0 ≤ loss C X b :=
  div_nonneg (errorRate_nn hc ..) (by positivity)

theorem power_margin {b : ℕ} (hc : 0 ≤ C) (hb : 1 ≤ B) (hx : B^6 ≤ X)
    (hk : b + 6*k ≤ n) :
    B^b * saving n b B C (slope X B) ≤ errorRate C b n/X^k := by
  have hp := zero_lt_one.trans_le hb
  have ht := (pow_pos hp 6).trans_le hx
  have he : B^b * saving n b B C (slope X B) =
      errorRate C b n * (B^(b+5*n) / X^n) := by
    unfold saving slope errorRate
    rw [pow_add,pow_mul]
    rw [show B^4*(2^b*(101*B/X)) = (2^b*101)*B^5/X by ring,div_pow,mul_pow]
    ring
  rw [he,mul_div_assoc',mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (errorRate_nn hc ..)
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hh : B^(b+5*n) ≤ X^(n-k) := by
    refine le_trans (pow_le_pow_right₀ hb (show b+5*n ≤ 6*(n-k) by omega)) ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hx _
  exact (mul_le_mul_of_nonneg_right hh (pow_nonneg ht.le k)).trans_eq (by
    rw [← pow_add,Nat.sub_add_cancel (by omega)])

variable [Fintype ι] [NeZero p] [NeZero q]

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]


theorem Bridge.bounded (h : Bridge P Q X L₀) (h₁ : 1 ≤ B) (hx : B^6 ≤ X)
    (hn : 136 < X) (hC : 0 ≤ C) (hi : Fintype.card ι ≤ 8)
    (hu : ∀ i, Sample X C (slope X B) 68 (U i)) (hv : ∀ i, Thin B (V i)) :
    ‖form P (sample U V) - form P U*form Q V‖ ≤ loss C X (Fintype.card ι) := by
  have ht := zero_lt_one.trans_le h₁
  have hp := (pow_pos ht 6).trans_le hx
  exact (h.separate hu (by norm_num;linarith) hC (by unfold slope;positivity) hv).trans
    (power_margin hC h₁ hx (by omega))

end
end
end Collisions.Separate

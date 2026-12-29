module

public import MixedCube.SwGoData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The data that determine a change of variables -/

namespace Collisions.Switch
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
variable {A₀ : ℕ × ℕ → ℂ} {χ₀ : ℕ → ℕ → ℂ}
variable {E₀ L₁ : Finset ℕ}
variable {S₄ : ℕ → Finset (ℕ × ℕ)} {A₄ : ℕ → ℕ × ℕ → ℂ}
variable {J₄ : ℕ → ℕ → ℕ → Finset ℕ}
open Marked (invN invN_mul invN_coe spin spin_norm spin_crt spin_replace phase_motion)
open Progressions (Thin)
variable {σ₀ τ₀ a₀' η₀ : ℤ} {b₀' y₁ y₂ y₃ c₂ c₃ t₄ e₃ q₀ q₁ q₂ : ℕ}
variable {F₀ G₀ U₀ V₀ : ℕ → ℂ} {K₀ L₂ R₁ Y₁ N₂ : ℝ}
variable {p₃ p₄ : Badge}

structure Bridge (N K L D U : ℝ) (E₀ : Finset ℕ) (p : Badge) (q r c k e l : ℕ) : Prop where
  tag : p.OK U
  aux : e ∈ E₀
  lane : q ∈ lanes D e
  coaux : e.Coprime p.baseD
  step : 0 < r
  big : p.baseD*c ∈ box N
  first : p.i*k ∈ box K
  last : p.j*l ∈ box L
  pick : p.outside c k
  cop : (p.b*c).Coprime (k*l)
  split : p.baseD.Coprime c
  differs : Differs p.b c k l q r e p.dir
  quotient : (q:ZMod p.baseD) = c*p.y

structure Scales (N K L D R U : ℝ) (E₀ : Finset ℕ) : Prop where
  nn : 0 ≤ N
  kn : 0 ≤ K
  ln : 0 ≤ L
  dp : 0 < D
  un : 0 ≤ U
  lifts : ∀ e ∈ E₀, 0 < e
  left : 2*N ≤ R*D
  right : 4*K*L ≤ R*D

theorem Scales.nonneg (h : Scales N K L D R U E₀) : 0 ≤ R :=
  nonneg_of_mul_nonneg_left ((by have := h.nn;positivity : 0 ≤ 2*N).trans h.left) h.dp

theorem gap_le (hs : Scales N K L D R U E₀) (h : Bridge N K L D U E₀ p₃ q r c k e l) :
    (r:ℝ) ≤ R := by
  have he := (jump_iff h.tag.sign).mp h.differs
  have hq := ((mem_lanes hs.dp.le).mp h.lane).1
  have hh : (r:ℝ)*D < jump p₃.b c k l p₃.dir := by
    rw [he]
    push_cast
    have := h.step
    exact (mul_lt_mul_of_pos_left hq (by positivity : 0 < (r:ℝ))).trans_eq (by ring)
  have hc : ((p₃.b*c:ℕ):ℝ) ≤ R*D := by
    have hx : p₃.b*c ≤ p₃.baseD*c := Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos h.tag.ip h.tag.jp))
    exact (Nat.cast_le.mpr hx).trans ((boxed hs.nn h.big).2.trans hs.left)
  have hk : ((k*l:ℕ):ℝ) ≤ R*D := by
    have ha := (Nat.cast_le.mpr (Nat.le_mul_of_pos_left k h.tag.ip)).trans (boxed hs.kn h.first).2
    have hb := (Nat.cast_le.mpr (Nat.le_mul_of_pos_left l h.tag.jp)).trans (boxed hs.ln h.last).2
    rw [Nat.cast_mul]
    refine le_trans ?_ hs.right
    have := hs.kn
    exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (by ring)
  apply (mul_le_mul_iff_left₀ hs.dp).mp
  refine hh.le.trans ?_
  unfold jump
  push_cast at *
  rcases polar h.tag.sign with h'|h' <;> rw [h'] <;> push_cast <;>
    linarith [show 0 ≤ (p₃.b:ℝ)*c by positivity,show 0 ≤ (k:ℝ)*l by positivity]

end
end
end Collisions.Switch

module

public import MixedCube.CornerBridge
public import KloostermanComplements.IntegralMixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # One linear test for a sampled coordinate, in either orientation -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass Peaks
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

variable {E₀ : Set (ZMod p → ℂ)} {atoms : ι → Set (ZMod p → ℂ)} {price : ι → ℝ}
    {z : α → ZMod p} {orientation : ι → ℕ}
    {U₀ : ℕ → ZMod p → ℂ} {atomSet : ℕ → Set (ZMod p → ℂ)}
    {price₀ : ℕ → ℝ}


variable [Fintype α] [NeZero p]

def testAt (z : α → ZMod p) (g : α → ℂ) (x : ZMod p) :=
  (p:ℂ) * (𝔼 b, if z b = x then g b else 0)

theorem testAt_apply (z : α → ZMod p) (g : α → ℂ) (F : ZMod p → ℂ) :
    Peaks.test (testAt z g) F = 𝔼 b, F (z b) * g b := by
  simp only [Peaks.test,testAt,mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun b _ => ?_
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  field_simp

theorem oriented_test (z : α → ZMod p) (g : α → ℂ) (j : ℕ) :
    ∃ a : ZMod p → ℂ, ∀ F, ‖(𝔼 b, conjugationPower j (F (z b))*g b)‖ = ‖Peaks.test a F‖ := by
  induction j generalizing g with
  | zero => exact ⟨testAt z g,fun F => by rw [testAt_apply];rfl⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih (fun b => star (g b))
    refine ⟨a,fun F => ?_⟩
    rw [← ha,← norm_star,← expect_star]
    simp only [conjugationPower,RingHom.comp_apply,starRingEnd_apply,star_mul,star_star,mul_comm]

theorem test_bound (hf : Mixture E₀ M F) (z : α → ZMod p) (g : α → ℂ) (j : ℕ)
    (hB : 0 ≤ B) (he : ∀ f ∈ E₀, ‖(𝔼 b, conjugationPower j (f (z b))*g b)‖ ≤ B) :
    ‖(𝔼 b, conjugationPower j (F (z b))*g b)‖ ≤ M*B := by
  obtain ⟨a,ha⟩ := oriented_test z g j
  rw [ha]
  exact hf a B hB fun f h => (ha f).symm.trans_le (he f h)

end
end
end Collisions.Separate

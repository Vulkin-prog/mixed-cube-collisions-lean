module

public import MixedCube.SeparatedAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The fourth moment with a common arithmetic mask -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass Peaks Shifts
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

variable [NeZero p] [NeZero q]


def signs : Fin 4 → ℕ := ![0,1,0,1]

def maskCost (p q l : ℕ) [NeZero q] (_ : ℕ) (_ : ZMod p → ℂ) (V : ZMod q → ℂ) :=
  UnitBound V ∧ (𝔼 x, ‖V x‖) ≤ 1/(l:ℝ)

omit [NeZero p] in
theorem diag_estimate {V : Fin 4 → ZMod q → ℂ} :
    ‖mixed (diagonal q) signs V‖ ≤ 𝔼 x, ∏ i, ‖V i x‖ := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun x _ => ?_)
  simp only [amplitudeAt,orient,diagonal,norm_prod,power_norm]
  exact le_rfl

theorem fourth_product {U : Fin 4 → ZMod p → ℂ} {V : Fin 4 → ZMod q → ℂ}
    {s : Fin 4 → ℕ} (hC : 0 ≤ C) (hu : ∀ i, Sample X C δ n (U i))
    (hv : ∀ i, Pure B l (s i) (V i)) (hf : ∀ i, maskCost p q l (s i) (U i) (V i)) :
    ‖mixed (diagonal p) signs U‖ * ‖mixed (diagonal q) signs V‖ ≤
      if Repeated 2 s then C^4*(1/l) else 0 := by
  by_cases he : mixed (diagonal q) signs V = 0
  · rw [he,norm_zero,mul_zero]
    split <;> positivity
  rw [ite_eq_left (diagonal_levels hv he)]
  have he' : ‖mixed (diagonal p) signs U‖ ≤ C^4 := by
    refine diag_estimate.trans ((expect_le_expect (g := fun _ => C^4)
      (fun x _ => ?_)).trans_eq (Fintype.expect_const _))
    exact (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => (hu i).simple x)).trans_eq (by simp)
  refine mul_le_mul he' (diag_estimate.trans ?_) (norm_nonneg _) (pow_nonneg hC _)
  refine le_trans (expect_le_expect ?_) (hf 0).2
  intro x _
  rw [← mul_prod_erase _ _ (mem_univ (0 : Fin 4))]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => (hf i).1 x))

theorem mixed_fourth (F : ZMod p → ℂ) :
    ‖mixed (diagonal p) signs (fun _ => F)‖ = 𝔼 x, ‖F x‖^4 := by
  have he : mixed (diagonal p) signs (fun _ => F) = ((𝔼 x, ‖F x‖^4):ℝ) := by
    rw [Complex.ofReal_expect]
    refine expect_congr rfl fun x _ => ?_
    simp only [amplitudeAt,orient,diagonal,Fin.prod_univ_four]
    change F x * conj (F x) * F x * conj (F x) = _
    rw [mul_assoc (F x * _),Complex.mul_conj',Complex.ofReal_pow,← pow_add]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (expect_nonneg fun _ _ => by positivity)]

theorem fourth_bound (h₁ : 1 ≤ B) (hx : B^6 ≤ X) (hn : 136 < X)
    (hC : 0 ≤ C) (hr : 1 ≤ R) (hd : DivisorBound R D) (hD : 1 ≤ D)
    (hp : ∀ i ∈ Icc 1 R, 0 ≤ price₀ i)
    (ha : ∑ i ∈ Icc 1 R, price₀ i^2 ≤ M)
    (hu : ∀ k ∈ Icc 1 R, Mixture (factors X B C l (maskCost p q l) k) (price₀ k) (U₀ k)) :
    (𝔼 z, ‖∑ k ∈ Icc 1 R, U₀ k z‖^4) ≤
      C^4*(1/l)*(D^16*M)^2 + loss C X 4*(∑ k ∈ Icc 1 R, price₀ k)^4 := by
  rw [← mixed_fourth]
  have he := separated_bound (diagonal_bridge p q X) h₁ hx hn hC (by simp)
    hr (by decide : 0 < 2) hd hD (by simp) hp ha (by positivity : 0 ≤ C^4*(1/(l:ℝ))) hu
    (orientation := signs) (fun _ _ _ a b c => fourth_product hC a b c)
  rw [Fintype.card_fin] at he
  exact he

end
end
end Collisions.Separate

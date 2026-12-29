module

public import MixedCube.TrRect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform price of a complete tile -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}

variable [Fintype ι]

theorem rectangle (hx : 1 < X) (hz : 0 ≤ z)
    (ht : t₀ ∈ grid ι X h) (ha : ∀ i, Plain X (a₀ i)) (hy : X^(99/100:ℝ) ≤ volume t₀) :
    Rectangle (volume t₀) z (sides (volume t₀) h t₀ a₀) := by
  have hp := (Real.one_lt_rpow hx (by norm_num : (0:ℝ) < 99/100)).trans_le hy
  constructor
  · rw [totalPower,sides,List.map_map,sum_map_toList]
    change (∑ i, Real.logb (volume t₀) (scale (t₀ i))) = 1
    rw [← Real.logb_prod _ _ (fun i _ => (zero_lt_one.trans_le (one_scale _)).ne')]
    exact div_self (Real.log_pos hp).ne'
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact (ha i).side_ok (grid_mem ht i) hx hy hz

def Whole (X ρ y : ℝ) (h : ℕ) (u : ι → ℝ × ℕ) :=
  X^(1-ρ) ≤ volume u ∧ volume u ≤ X ∧ ceiling h u ≤ y

theorem whole_cost (hx : 1 < X) (hz : 0 ≤ z) (hu : Uniform X η μ ν ω z k)
    (hi : Fintype.card ι ≤ k) (hh : 0 < h) (hr : ρ ≤ μ) (hr' : ρ ≤ 1/100)
    (hq : 0 < Q) (hQ : Q ≤ X^(1/2+η)) (hw : X^ν ≤ W) (hW : W ≤ X^(2*ν))
    (ha : ∀ i, Plain X (a₀ i)) (ht : t₀ ∈ grid ι X h) (hy : Whole X ρ X h t₀) :
    cost (probe (upto X) (tile h t₀ a₀)) (X^(ω/2)) W Q ≤ X/X^(ω/5) := by
  have hx' := zero_lt_one.trans hx
  have hm := sides_realize (volume t₀) h t₀ a₀
  have he (n : ℕ) (hn : tile h t₀ a₀ n ≠ 0) : n ∈ upto X :=
    (mem_upto hx'.le).mpr ⟨Nat.pos_of_ne_zero (by rintro rfl;simp at hn),
      (tile_support hh ht hn).2.1.trans hy.2.2⟩
  rw [← hm.eval he]
  have hl := rectangle hx hz ht ha ((Real.rpow_le_rpow_of_exponent_le hx.le
    (by linarith : 99/100 ≤ 1-ρ)).trans hy.1)
  have hn := (Real.rpow_le_rpow_of_exponent_le hx.le (sub_le_sub_left hr 1)).trans hy.1
  exact (hu _ hn (hy.2.1.trans <| le_self_pow₀ hx.le (by decide : (2:ℕ) ≠ 0))
    Q W hq hQ hw hW _ ((side_count ..).le.trans hi) hl).trans
      (div_le_div_of_nonneg_right hy.2.1 (by positivity))

end
end
end Collisions.Transfer

module

public import MixedCube.TrResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A common price for every prefix and every admissible class -/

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
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}

variable [Fintype ι]

def wholePrice (X U W ρ : ℝ) (h : ℕ) (a : ι → Fn) (q : ℕ) :=
  ∑ t ∈ complete ι X ρ X h, price (probe (upto X) (tile h t a)) U W q

theorem whole_nn (X U W ρ : ℝ) (h : ℕ) (a : ι → Fn) (q : ℕ) :
    0 ≤ wholePrice X U W ρ h a q := sum_nonneg fun _ _ => part_nn ..

theorem prefix_cost (hx : Ambient X ε) (h₀ : Mesh X H ρ k h)
    (hi : Fintype.card ι ≤ k) (ha : ∀ i, Plain X (a₀ i)) (hl : 0 ≤ y) (hy : y ≤ X)
    (hq : 0 < q) (hc : c ∈ Classes q U) (W : ℝ) :
    ‖response (∏ i, a₀ i) W y q c‖ ≤
      wholePrice X U W ρ h a₀ q + 2*edgeCost H ((X^ε)^(2*k)) q := by
  have hp := hx.xp
  rw [mesh_split h₀ hl hy]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le ..).trans (le_trans ?_
      (sum_le_sum_of_subset_of_nonneg (complete_mono hy) (fun _ _ _ => part_nn ..)))
    exact sum_le_sum fun _ _ => le_part hc
  refine ends_price hq (mem_classes.mp hc).2.1 hl h₀.width (by positivity) ?_ ?_ W
  · intro n hn
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact scrap_bound hx hi ha (((mem_upto hl).mp hn).2.trans hy) _ _ _
  intro n hn hn'
  exact scrap_near h₀ hi hy ((mem_upto hl).mp hn).2 (a₀:=a₀)
    fun hh => hn' (by simp only [hh,Complex.ofReal_zero])

theorem whole_sum (hx : 1 < X) (hz : 0 ≤ z) (hu : Uniform X η μ ν ω z k)
    (hi : Fintype.card ι ≤ k) (hh : 0 < h) (hr : ρ ≤ μ) (hr' : ρ ≤ 1/100)
    (hq : 0 < Q) (hQ : Q ≤ X^(1/2+η)) (hw : X^ν ≤ W) (hW : W ≤ X^(2*ν))
    (ha : ∀ i, Plain X (a₀ i)) :
    ∑ q ∈ box Q, wholePrice X (X^(ω/2)) W ρ h a₀ q ≤
      ((grid ι X h).card:ℝ)*(X/X^(ω/5)) := by
  have hp := zero_lt_one.trans hx
  unfold wholePrice
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr <| card_filter_le (grid ι X h) (Whole X ρ X h)) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun t ht => whole_cost hx hz hu hi hh hr hr' hq hQ hw hW ha
    (mem_filter.mp ht).1 (mem_filter.mp ht).2

end
end
end Collisions.Transfer

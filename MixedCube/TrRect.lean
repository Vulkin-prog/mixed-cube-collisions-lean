module

public import MixedCube.TrSides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform and interval sides on the same logarithmic scale -/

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

theorem Plain.side_ok (ha : Plain X f) (hw : w ∈ bins X h) (hx : 1 < X)
    (hy : X^(99/100:ℝ) ≤ Y) (hz : 0 ≤ z) : SideOK Y z (side Y h w f) := by
  have hp := (Real.one_lt_rpow hx (by norm_num : (0:ℝ) < 99/100)).trans_le hy
  refine ⟨Real.logb_nonneg hp (one_scale _),?_,?_⟩
  · rw [side_power hp]
    refine ⟨live h w f,fun n => (f n:ℂ),rfl,fun n hn => ?_⟩
    have hh := (mem_filter.mp hn).1
    have he := scale_bound hw hh
    exact ⟨cell_pos hh,he.1,he.2,by rw [Complex.norm_real,Real.norm_eq_abs]
                                    exact (ha.bound n).trans (Real.one_le_rpow hp.le hz)⟩
  intro hl
  have ht : X^(15/100:ℝ) < scale w := by
    refine lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hx
      (by norm_num : (15:ℝ)/100 < 99/100*(16/100))) ?_
    rw [Real.rpow_mul (by linarith : 0 ≤ X)]
    exact (Real.rpow_le_rpow (by positivity) hy (by norm_num : (0:ℝ) ≤ 16/100)).trans
      ((Real.rpow_le_rpow_of_exponent_le hp.le hl).trans_eq (side_power hp _ _ _))
  have hs := (Real.one_lt_rpow hx (by norm_num : (0:ℝ) < 15/100)).trans ht
  rw [IntervalSide,side_power hp]
  exact ⟨live h w f,plain_free ha hw ht hs Y⟩

theorem realizes_list (r : ι → Side) (a : ι → Fn)
    (hh : ∀ i, Realizes (r i).value (a i)) (p : List ι) :
    Realizes (productTest (p.map r)) (p.map a).prod := by
  induction p with
  | nil => exact one_realizes
  | cons i p ih => exact (hh i).mul ih

variable [Fintype ι]

def sides (Y : ℝ) (h : ℕ) (u : ι → ℝ × ℕ) (a : ι → Fn) :=
  univ.toList.map fun i : ι => side Y h (u i) (a i)

theorem side_count (Y : ℝ) (h : ℕ) (u : ι → ℝ × ℕ) (a : ι → Fn) :
    (sides Y h u a).length = Fintype.card ι := by simp [sides]

theorem sides_realize (Y : ℝ) (h : ℕ) (u : ι → ℝ × ℕ) (a : ι → Fn) :
    Realizes (productTest (sides Y h u a)) (tile h u a) := by
  unfold tile sides
  rw [← prod_map_toList]
  exact realizes_list _ _ (fun i => represented_side ..) _

end
end
end Collisions.Transfer

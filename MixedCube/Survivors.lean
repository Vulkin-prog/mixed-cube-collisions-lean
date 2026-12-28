module

public import MixedCube.RowsToArcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Choosing one row frequency and bounding its atoms by the second uniformity norm -/

namespace Collisions.Cube
open Finset Complements Rows Amplification Sampling.Cubes Spectrum Products Insertion
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}
  {m n i j k v r s : ℤ} {S : Finset ℤ}

variable {p : ℕ} [NeZero p] {h y l t x : ZMod p} {F G : ZMod p → ℂ}
  {H : Finset (ZMod p)} {ξ : ZMod p → ZMod p}


def sizeA (G F : ZMod p → ℂ) (h t : ZMod p) :=
  ‖ft (crossDerivative G F h) t‖

def sizeB (F : ZMod p → ℂ) (h t : ZMod p) :=
  ‖ft (multiplicativeDerivative F h) t‖

def topA (G F : ZMod p → ℂ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (h : ZMod p) :=
  if h ∈ H then sizeA G F h (ξ h) else 0

def Sparse (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (V : ℝ) :=
  ∀ t, ((H.filter fun h => ξ h = t).card:ℝ) ≤ V

structure Choice (G F : ZMod p → ℂ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (Y : ℝ) :
    Prop where
  active : ∀ h ∈ H, 1/Y ≤ sizeB F h (ξ h)
  major : ∀ h t, 1/Y ≤ sizeB F h t → sizeA G F h t ≤ topA G F H ξ h

theorem choose_mode (G F : ZMod p → ℂ) (Y : ℝ) :
    ∃ (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p), Choice G F H ξ Y := by
  let S (h : ZMod p) := univ.filter (fun t => 1/Y ≤ sizeB F h t)
  let H := univ.filter (fun h => (S h).Nonempty)
  have he (h) (hh : h ∈ H) := (S h).exists_max_image (sizeA G F h) (mem_filter.mp hh).2
  choose! ξ hξ hmax using he
  refine ⟨H,ξ,fun h hh => (mem_filter.mp (hξ h hh)).2,?_⟩
  intro h t ht
  have hh : t ∈ S h := mem_filter.mpr ⟨mem_univ _,ht⟩
  have hu : h ∈ H := mem_filter.mpr ⟨mem_univ _,t,hh⟩
  rw [topA,ite_eq_left hu]
  exact hmax h hu t hh

theorem mode_mass (F : ZMod p → ℂ) (t : ZMod p) :
    ∑ h, (sizeB F h t)^2 ≤ p*gowersNorm 2 F ^ 4 := by
  have hh := full_mode (star F) t
  have he (h : ZMod p) : Shifts.deltaPlus (star F) h = multiplicativeDerivative F h := by
    funext x
    simp only [Shifts.deltaPlus,Pi.star_apply,star_star,multiplicativeDerivative,mul_comm]
  simpa only [he,star_two,sizeB] using hh

theorem Choice.sparse (hc : Choice G F H ξ Y) (hy : 0 < Y) :
    Sparse H ξ (p*Y^2*gowersNorm 2 F^4) := by
  intro t
  have hh : ((H.filter fun h => ξ h = t).card:ℝ)*(1/Y)^2 ≤
      ∑ h ∈ H, (sizeB F h t)^2 := by
    refine weighted_filter H _ (fun h => sizeB F h t^2) (fun _ _ => sq_nonneg _) ?_
    intro h hh he
    rw [← he]
    exact pow_le_pow_left₀ (by positivity) (hc.active h hh) _
  have hx := hh.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (fun _ _ _ => sq_nonneg _)).trans (mode_mass F t))
  field_simp at hx
  linarith

end
end
end Collisions.Cube

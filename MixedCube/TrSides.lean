module

public import MixedCube.TrMajor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Realizing mesh pieces as independent sides of a rectangular product -/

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

structure Plain (X : ℝ) (f : Fn) : Prop where
  bound : ∀ n : ℕ, |f n| ≤ 1
  form : (∀ n : ℕ, f n ≠ 0 → (n:ℝ) ≤ X^(15/100:ℝ)) ∨
    ∃ r : ℕ, ∀ n : ℕ, 0 < n → f n = if r < n then 1 else 0

def live (h : ℕ) (w : ℝ × ℕ) (f : Fn) := (cell h w).filter fun n => f n ≠ 0

def side (Y : ℝ) (h : ℕ) (w : ℝ × ℕ) (f : Fn) : Side :=
  ⟨Real.logb Y (scale w),live h w f,fun n => (f n:ℂ)⟩

theorem side_power (hy : 1 < Y) (h : ℕ) (w : ℝ × ℕ) (f : Fn) :
    Y^(side Y h w f).power = scale w :=
  Real.rpow_logb (zero_lt_one.trans hy) hy.ne' (zero_lt_one.trans_le (one_scale _))

theorem represented_side (Y : ℝ) (h : ℕ) (w : ℝ × ℕ) (f : Fn) :
    Realizes (side Y h w f).value (portion h w f) := by
  refine ⟨live h w f,⟨fun _ hi => cell_pos (mem_filter.mp hi).1,
    fun _ hi => mem_filter.mpr (portion_nz hi)⟩,?_⟩
  apply onSet_congr
  exact fun n hn => by simp only [side,portion_at,ite_eq_left (mem_filter.mp hn).1]

theorem plain_free (hf : Plain X f) (hw : w ∈ bins X h)
    (hu : X^(15/100:ℝ) < scale w) (hs : 1 < scale w) (Y : ℝ) :
    Segment (scale w) (live h w f) ∧ (side Y h w f).value = onSet (live h w f) 1 := by
  have he : scale w = w.1 := max_eq_right (le_of_not_ge fun h => hs.ne (max_eq_left h).symm)
  have hh (n : ℕ) (hn : n ∈ live h w f) : n ∈ cell h w ∧ f n ≠ 0 := mem_filter.mp hn
  have hv : ∃ r : ℕ, ∀ n ∈ cell h w, f n = if r < n then 1 else 0 := by
    rcases hf.form with hl|⟨r,hr⟩
    · refine ⟨⌊2*w.1⌋₊,fun n hn => ?_⟩
      have h₀ : n ≤ ⌊2*w.1⌋₊ := (mem_Ioc.mp (mem_filter.mp hn).1).2
      rw [ite_eq_right h₀.not_gt]
      exact not_not.mp fun h' => hu.not_ge ((scale_bound hw hn).1.trans (hl n h'))
    exact ⟨r,fun n hn => hr n (cell_pos hn)⟩
  obtain ⟨r,hr⟩ := hv
  have ht (n : ℕ) (hn : n ∈ live h w f) : r < n :=
    not_not.mp fun h' => (hh n hn).2 ((hr n (hh n hn).1).trans (ite_eq_right h'))
  constructor
  · rw [he]
    refine ⟨fun _ hi => (cell_between hw).sub (hh _ hi).1,fun i hi j hj k hu hv => ?_⟩
    have hk := (cell_between hw).between i (hh i hi).1 j (hh j hj).1 k hu hv
    exact mem_filter.mpr ⟨hk,by rw [hr k hk,ite_eq_left ((ht i hi).trans_le hu)];norm_num⟩
  apply onSet_congr
  intro i hi
  simp only [side,hr i (hh i hi).1,ite_eq_left (ht i hi),Complex.ofReal_one,Pi.one_apply]

end
end
end Collisions.Transfer

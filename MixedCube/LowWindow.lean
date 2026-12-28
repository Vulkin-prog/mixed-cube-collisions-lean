module

public import MixedCube.BandExpression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # A common low region and its margins at both cutoffs -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}


def keep (Z : ℝ) (r d : ℕ) := {t : ℝ | (r:ℝ)^2*d*(1+|t|) ≤ Z}

theorem measurable_keep (Z : ℝ) (r d : ℕ) : MeasurableSet (keep Z r d) :=
  measurableSet_le (by fun_prop) measurable_const

theorem mem_time : t ∈ Mellin.window T ↔ |t| ≤ T := abs_le.symm

theorem level_le (hr : 0 < r) (hd : 0 < d) (ht : t ∈ keep Z r d) :
    (r:ℝ)*d ≤ Z ∧ |t| ≤ Z := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hr') hd'
  have ha := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr' (by decide : 1 ≤ 2))
    (Nat.cast_nonneg d)
  rw [pow_one] at ha
  have hb : (r:ℝ)^2*d*(1+|t|) ≤ Z := ht
  exact ⟨ha.trans ((le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
    (abs_nonneg t))).trans hb), (le_add_of_nonneg_left zero_le_one).trans
    ((le_mul_of_one_le_left (by positivity) hp).trans hb)⟩

theorem low_level (hr : 0 < r) (hd : 0 < d) (ht : t ∈ keep Z r d) :
    r*d ≤ ⌊Z⌋₊ := Nat.le_floor (by rw [Nat.cast_mul]; exact (level_le hr hd ht).1)

def safe (Z : ℝ) (τ : ℕ → ℝ) :=
  ∀ r d : ℕ, 0 < r → 0 < d → ∀ t ∈ keep Z r d, |t| ≤ τ (r*d)/4

theorem safe_constant : safe Z (fun _ => 100*Z) := by
  intro r d hr hd t ht
  linarith [(level_le hr hd ht).2,abs_nonneg t]

theorem safe_aux (hz : Z^2 ≤ B) : safe Z (Arc.length B) := by
  intro r d hr hd t ht
  obtain ⟨hk,ht'⟩ := level_le hr hd ht
  rw [Arc.length,Nat.cast_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 4),
    le_div_iff₀ (by positivity)]
  have he := mul_le_mul ht' hk (by positivity) ((abs_nonneg t).trans ht')
  nlinarith [sq_nonneg Z]

theorem safe_keep (ha : safe Z τ) (hr : 0 < r) (hd : 0 < d) : keep Z r d ⊆ allTimes τ r d := by
  intro t ht
  exact mem_time.mpr (by linarith [ha _ _ hr hd t ht,abs_nonneg t])

theorem safe_flat (ha : safe Z τ) (hw : Arc.plateau W) (hr : 0 < r) (hd : 0 < d)
    (ht : t ∈ keep Z r d) : W (t/τ (r*d)) = 1 := by
  apply hw
  have hu := ha _ _ hr hd t ht
  by_cases he : τ (r*d) = 0
  · simp [he]
  have hp : 0 < τ (r*d) := lt_of_le_of_ne (by linarith [abs_nonneg t]) (Ne.symm he)
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith

def tail (Z : ℝ) (τ : ℕ → ℝ) (r d : ℕ) := allTimes τ r d \ keep Z r d

end
end
end Collisions.Mass

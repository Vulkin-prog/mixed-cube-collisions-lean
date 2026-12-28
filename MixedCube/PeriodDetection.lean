module

public import MixedCube.ShiftFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Sharp eighth-power lower bound for correlation with a periodic sequence -/

namespace Collisions.ModelBound
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Shifts Mass Cube Rectangles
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

variable {γ σ u ρ : ℝ} [NeZero p] {G₁ G₂ : ZMod p → ℂ}

variable [NeZero q] [NeZero R] {χ : DirichletCharacter ℂ q}
    {v : ZMod q → ℂ} {τ₀ : ZMod R → ZMod p}

def observed (p : ℕ) (v : ZMod q → ℂ) (z : ZMod p) := v z.val

def early (F : ZMod p → ℂ) := ∀ x, F x ≠ 0 → 2*x.val < p

omit [NeZero p] in
theorem early_sub (ha : early F) (hb : early G) : early (F-G) := by
  intro x hx
  by_cases h : F x = 0
  · exact hb x fun hg => hx (by simp [h,hg])
  exact ha x h

theorem period_detect (hf : early F) (hv : UnitBound v) :
    ‖Peaks.test (observed p v) F‖^8 ≤ 2*q*gowersNorm 3 F^8 := by
  let L := p/(2*q)+1
  let _ : NeZero L := ⟨Nat.succ_ne_zero _⟩
  let h (i : ZMod L) : ZMod p := ((i.val*q:ℕ):ZMod p)
  have hp := NeZero.pos p
  have hq := NeZero.pos q
  have he (i : ZMod L) : 2*(i.val*q) ≤ p := by
    rw [show 2*(i.val*q)=i.val*(2*q) by ring,← Nat.le_div_iff_mul_le (by positivity)]
    exact Nat.le_of_lt_succ i.val_lt
  have hh (i : ZMod L) : (h i).val = i.val*q :=
    ZMod.val_natCast_of_lt (by have := he i;omega)
  have hi : Function.Injective h := by
    intro i j hij
    apply ZMod.val_injective
    have := congrArg ZMod.val hij
    rw [hh,hh] at this
    exact Nat.eq_of_mul_eq_mul_right hq this
  have hs : ∀ i, ∀ x, F x ≠ 0 → observed p v (x + h i) = observed p v x := by
    intro i x hx
    have ha := hf x hx
    have hb := he i
    simp only [observed,ZMod.val_add_of_lt (show x.val+(h i).val < p by rw [hh];omega),hh,
      Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]
  have hl : (p:ℝ)/L ≤ 2*q := by
    rw [div_le_iff₀ (by unfold L;positivity)]
    exact_mod_cast (Nat.lt_mul_div_succ p (by positivity : 0 < 2*q)).le
  exact (shift_power (observed p v) F (fun x => hv _) hi hs).trans (mul_le_mul_of_nonneg_right hl (by positivity))

end
end
end Collisions.ModelBound

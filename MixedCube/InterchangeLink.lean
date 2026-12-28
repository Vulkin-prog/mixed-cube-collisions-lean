module

public import MixedCube.InterchangeBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Symmetry of the coefficient product and the shifted character -/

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


def direction (ξ : ZMod p → ZMod p) (v : ℤ) (z : ℤ × ZMod p) :=
  (z.1:ℝ)*(frac (ξ (z.2+(z.1:ZMod p)*v))-frac (ξ z.2))

def kept (H : Finset (ZMod p)) (m v : ℤ) (h : ZMod p) : Prop :=
  h ∈ H ∧ h+(m:ZMod p)*v ∈ H

def live (M : ℝ) (H : Finset (ZMod p)) (v : ℤ) :=
  ((dyad M) ×ˢ univ).filter (fun z => kept H z.1 v z.2)

theorem direction_grid (ξ : ZMod p → ZMod p) (v : ℤ) (z : ℤ × ZMod p) :
    ∃ k : ℤ, (p:ℝ)*direction ξ v z = k := by
  have hp := NeZero.pos p
  refine ⟨z.1*((ξ (z.2+(z.1:ZMod p)*v)).val-(ξ z.2).val),?_⟩
  unfold direction frac
  push_cast; field_simp

theorem mod_wave (α : ZMod p) (m k : ℤ) :
    wave α ((m:ZMod p)*k) = PrimeVariance.phase (k*(m*frac α)) := by
  have h := PrimeVariance.phase_std (q := p) (m*k*α.val)
  simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at h
  rw [wave,h]
  unfold frac
  congr 1;ring

theorem gate_pair (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (m k v : ℤ) (h : ZMod p) :
    gate H ξ m k h*star (gate H ξ m k (h+(m:ZMod p)*v)) =
      if kept H m v h then PrimeVariance.phase (k*direction ξ v (m,h)) else 0 := by
  simp only [gate,kept,mod_wave]
  by_cases hh : h ∈ H <;> by_cases ht : h+(m:ZMod p)*v ∈ H <;>
    simp only [hh,ht,↓reduceIte,and_self,false_and,and_false,star_star,star_zero,mul_zero,zero_mul]
  unfold direction
  dsimp only
  rw [mul_sub,mul_sub,PrimeVariance.phase_sub,mul_comm]
  rfl

theorem swap_link (N : ℝ) (b : ℤ → ℂ) (k v n : ℤ) :
    (if n+v ∈ dyad N then link N b k (n+v)*star (link N b k n) else 0) =
    (if n+k ∈ dyad N then link N b v (n+k)*star (link N b v n) else 0) := by
  unfold link
  rw [add_right_comm n v k]
  split_ifs <;> simp only [star_mul,star_star,star_zero,mul_zero,zero_mul]; ring

def modulated (N : ℝ) (b : ℤ → ℂ) (v : ℤ) (t : ℝ) (n : ℤ) :=
  link N b v n * PrimeVariance.phase (n*t)

theorem modulated_pair (N : ℝ) (b : ℤ → ℂ) (v k n : ℤ) (t : ℝ) :
    modulated N b v t (n+k)*star (modulated N b v t n) =
    link N b v (n+k)*star (link N b v n)*PrimeVariance.phase (k*t) := by
  simp only [modulated,star_mul,Int.cast_add,add_mul,PrimeVariance.phase_add]
  have hh : PrimeVariance.phase (n*t) * star (PrimeVariance.phase (n*t)) = 1 := by
    change _ * conj (PrimeVariance.phase (n*t)) = 1
    rw [Complex.mul_conj',PrimeVariance.phase_norm];norm_num
  apply Eq.trans _ (one_mul _)
  rw [← hh]
  ring

end
end
end Collisions.Cube

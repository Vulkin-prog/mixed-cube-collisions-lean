module

public import MixedCube.InterchangeCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The exact second-difference identity over the signed interval -/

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


theorem response_square (N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ)
    (m k : ℤ) (y : ZMod p) :
    ((‖response N H ξ b m k y‖^2:ℝ):ℂ) =
    ∑ v ∈ Plane.axis N, ∑ n ∈ dyad N, corr N H ξ b m k v n y :=
  dyad_square N (reply N H ξ b m k y)

theorem second_difference (N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p)
    (b : ℤ → ℂ) (m : ℤ) :
    ∑ k ∈ Plane.axis N, ∑ y, ‖response N H ξ b m k y‖^2 =
    ∑ v ∈ Plane.axis N, ∑ h, if kept H m v h
      then ‖series N (link N b v) (direction ξ v (m,h))‖^2 else 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,response_square,apply_ite Complex.ofReal,Complex.ofReal_zero,
    ← sum_swapped]
  simp_rw [sum_comm (s := (univ : Finset (ZMod p))) (t := Plane.axis N),
    sum_comm (s := (univ : Finset (ZMod p))) (t := dyad N),swap_translate]
  rw [sum_comm]

def energy (M N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ) :=
  ∑ m ∈ dyad M, ∑ k ∈ Plane.axis N, ∑ y, ‖response N H ξ b m k y‖^2

theorem interchange (M N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ) :
    energy M N H ξ b = ∑ v ∈ Plane.axis N, ∑ z ∈ live M H v,
      ‖series N (link N b v) (direction ξ v z)‖^2 := by
  simp only [energy,second_difference,live,sum_filter,sum_product]
  rw [sum_comm]

def crowded (M N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p)
    (v : ℤ) (c : ℝ) := window (live M H v) (direction ξ v) N c

theorem arcs (hn : 1 ≤ N) (hb : ∀ n ∈ dyad N, ‖b n‖ ≤ 1) (M : ℝ)
    (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    ∃ c : ℤ → ℝ, energy M N H ξ b ≤
      (∑ v ∈ Plane.axis N, ((crowded M N H ξ v (c v)).card:ℝ))*(120*N^2) := by
  have hh (v : ℤ) := arc_sieve hn (NeZero.pos p) (link_bound hb v)
    (I := live M H v) (fun z _ => direction_grid ξ v z)
  choose c hc using hh
  refine ⟨c,?_⟩
  rw [interchange,sum_mul]
  exact sum_le_sum fun v _ => hc v

end
end
end Collisions.Cube

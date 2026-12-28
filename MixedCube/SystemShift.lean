module

public import MixedCube.OrderChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Shifting a prescribed set of positions by one -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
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


def Moves (P : α → ι → ZMod p) (e : Equiv.Perm α) (S : Finset ι) :=
  ∀ a i, P (e a) i = P a i + if i ∈ S then 1 else 0

theorem Moves.iterate (he : Moves P e S) (a : α) {i : ι} (hi : i ∈ S) (n : ℕ) :
    P (e^[n] a) i = P a i + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',he,ite_eq_left hi,ih,Nat.cast_succ,add_assoc]

variable [Fintype ι]

def amplitudeAt (P : α → ι → ZMod p) (U : ι → ZMod p → ℂ) (a : α) :=
  ∏ i, U i (P a i)

theorem Moves.control (he : Moves P e S) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hu : ∀ i, Sample X C δ n (U i)) :
    Control e n (C^Fintype.card ι) (2^Fintype.card ι*δ) (amplitudeAt P U) := by
  rw [← card_univ]
  refine finite_product (F := fun i a => U i (P a i)) hC hδ (fun i _ => ?_)
  by_cases hi : i ∈ S
  · exact (hu i).control.pull (z := fun a => P a i) (fun a => by rw [he,ite_eq_left hi])
  exact ((hu i).control.fixed hC hδ).pull (z := fun a => P a i)
    (fun a => by rw [he,ite_eq_right hi,add_zero,id_eq])

variable [NeZero q]

def planeWave (ν y : ι → ZMod q) := ∏ i, wave (ν i) (y i)

def reduced (q : ℕ) (P : α → ι → ZMod p) (a : α) (i : ι) : ZMod q := (P a i).val

omit [Fintype ι] in
theorem prod_wave (S : Finset ι) (ν : ι → ZMod q) (y : ZMod q) :
    ∏ i ∈ S, wave (ν i) y = wave (∑ i ∈ S, ν i) y := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,wave_zero]
  | @insert i T hi ih => rw [prod_insert hi,sum_insert hi,ih,wave_add]

theorem wave_translate {u v : ι → ZMod q} (ν : ι → ZMod q)
    (he : ∀ i, u i = v i + if i ∈ S then 1 else 0) :
    planeWave ν u = wave (∑ i ∈ S, ν i) 1 * planeWave ν v := by
  rw [planeWave,planeWave,← prod_wave]
  have hh : univ.filter (fun i => i ∈ S) = S := by ext; simp
  conv_rhs => lhs;rw [← hh,prod_filter]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [he,wave_shift]
  split <;> simp [mul_comm,wave]

end
end
end Collisions.Separate

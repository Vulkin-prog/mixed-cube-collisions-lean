module

public import MixedCube.PeriodCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The proportional fourth-moment saving for divisibility by a common factor -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass Peaks Shifts LocalCube
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {χ : DirichletCharacter ℂ d} {V₀ : ZMod q → ℂ} {χ₀ : Frequency} {s : Band}

variable [NeZero l] [NeZero d]


theorem progression_mean (χ : DirichletCharacter ℂ d) :
    (𝔼 x, ‖progression l χ x‖) ≤ 1/(l:ℝ) := by
  have he : ∑ x, ‖progression l χ x‖ = ∑ y, ‖χ y‖ := by
    symm
    refine Fintype.sum_of_injective (stretchIndex l) (stretchIndex_inj l d) _ _
      (fun z hz => ?_) (fun y => by rw [progression,periodic_at])
    rw [norm_eq_zero]
    by_contra ht
    obtain ⟨i,_,hi⟩ := mem_image.mp (periodic_support ht)
    exact hz ⟨i,hi⟩
  have hd := NeZero.pos d
  have hl := NeZero.pos l
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,Nat.cast_mul,he]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun y _ => χ.norm_le_one y))
    (by positivity : 0 ≤ (l:ℝ)*d)).trans_eq ?_
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  field_simp

theorem mask_condition [NeZero q] (hd : l*d ∣ q) (χ : DirichletCharacter ℂ d)
    (F : ZMod p → ℂ) : maskCost p q l d F (liftPeriod hd (progression l χ)) := by
  constructor
  · exact fun _ => progression_unit _ _
  exact (period_expect hd (fun x => ‖progression l χ x‖)).trans_le (progression_mean _)

def maskedTerm (p : ℕ) (X : ℝ) (Ψ : ℝ → ℂ) (l : ℕ) (f : Frequency) (t : ℝ) (z : ZMod p) :=
  if l ∣ z.val then archTerm p X Ψ t z * f.value (z.val/l) else 0

omit [NeZero d] in
theorem term_factor [NeZero q] (hd : l*χ₀.modulus ∣ q) (X : ℝ) (Ψ : ℝ → ℂ)
    (t : ℝ) (z : ZMod p) : maskedTerm p X Ψ l χ₀ t z =
      archTerm p X Ψ t z * liftPeriod hd (progression l χ₀.character) z.val := by
  let _ := χ₀.positive
  rw [lift_nat,progression_nat,maskedTerm]
  split <;> simp [Frequency.value]

omit [NeZero d] in
theorem term_member [NeZero p] [NeZero q] (hd : l*χ₀.modulus ∣ q)
    (hB : ((l*χ₀.modulus:ℕ):ℝ) ≤ B)
    (hs : Sample X C (slope X B) 68 (archTerm p X Ψ t)) :
    maskedTerm p X Ψ l χ₀ t ∈ factors X B C l (maskCost p q l) χ₀.modulus := by
  let _ := χ₀.positive
  exact ⟨_,_,hs,lift_pure hd (progression_pure χ₀.primitive hB),
    mask_condition hd χ₀.character _,term_factor hd X Ψ t⟩

end
end
end Collisions.Separate

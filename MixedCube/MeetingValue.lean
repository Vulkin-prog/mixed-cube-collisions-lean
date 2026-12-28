module

public import MixedCube.Meetings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # An ordered pair of rows fixes the integer product -/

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

variable {z w : Meeting p} {d : ZMod p × ZMod p}


omit [NeZero p] in
theorem value_cast (z : Meeting p) :
    (witnessValue z:ZMod p) = (both z).1-(both z).2 := by
  simp only [witnessValue,both,locate,Int.cast_mul,Int.cast_sub]
  ring

theorem value_unique (hp : 16*M*N < p) (hz : z ∈ meetings M N H ξ)
    (hw : w ∈ meetings M N H ξ) (he : both z = both w) :
    witnessValue z = witnessValue w := by
  by_contra hn
  have hh : (p:ℤ) ∣ witnessValue z-witnessValue w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,value_cast,value_cast,he,sub_self]
  have hb := (Fibre.int_gap hn hh).trans (abs_sub ..)
  linarith [(meeting_data hz).2.2.2.2,(meeting_data hw).2.2.2.2]

omit [NeZero p] in
theorem meeting_unique (hv : z.1 ≠ 0) (hh : both z = both w)
    (he : witnessValue z = witnessValue w)
    (ha : z.1 = w.1) (hs : z.2.2.1 = w.2.2.1) : z = w := by
  obtain ⟨v,y,s,t⟩ := z
  obtain ⟨u,x,i,j⟩ := w
  simp only [both,locate,witnessValue] at hh he ha hs hv
  subst i u
  have ht := mul_right_cancel₀ hv he
  rw [sub_right_inj] at ht
  have hy := congrArg Prod.fst hh
  simp only [add_left_inj] at hy
  rw [hy,ht]

theorem value_divisors (h : Graph.Scale M N R T) (hz : z ∈ meetings M N H ξ) :
    ((FreeNumerator.signs (witnessValue z)).card:ℝ) ≤ 2*T := by
  refine FreeNumerator.card_signs (h.budget.tau _ ?_)
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hl : 8 ≤ M*N := by linarith [h.long,h.density,h.mx]
  exact (meeting_data hz).2.2.2.2.trans ((show 8*M*N ≤ (M*N)^2 by
    nlinarith).trans (pow_le_pow_right₀ h.budget.scale (by decide)))

end
end
end Collisions.Cube

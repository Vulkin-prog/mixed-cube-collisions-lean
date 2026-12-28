module

public import MixedCube.ZeroSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Lipschitz control for the common threshold -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}


theorem price_shift {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]
    (j : ℕ) (h : ∀ i, P i → ∀ t : Fin n, t.val = i.val+j → Q t) :
    (univ.filter P).card ≤ (univ.filter Q).card + j := by
  let s := univ.filter P
  let p (i : Fin n) := i.val+j < n
  rw [← card_filter_add_card_filter_not (s := s) p]
  apply Nat.add_le_add
  · let f (i : Fin n) := if h : p i then (⟨i.val+j,h⟩ : Fin n) else i
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      obtain ⟨hl,hr⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hl).2 _ (by simp [f,hr])⟩
    intro i hi k hk he
    have H := congrArg Fin.val he
    simp [f,(mem_filter.mp hi).2,(mem_filter.mp hk).2] at H
    exact Fin.ext H
  refine le_trans (b := (range j).card) ?_ (card_range _).le
  refine card_le_card_of_injOn (fun i : Fin n => i.val+j-n) ?_ ?_
  · intro i hi
    have hb := (mem_filter.mp hi).2
    unfold p at hb
    exact mem_range.mpr (by dsimp only;omega)
  intro i hi k hk he
  have ha := (mem_filter.mp hi).2
  have hb := (mem_filter.mp hk).2
  unfold p at ha hb
  apply Fin.ext
  dsimp only at he
  omega

theorem Tube.count (F : Tube) (x : Point) (u : ℤ) :
    F.score x u = ((univ.filter (fun i => F.admits i x u)).card:ℝ) / F.levels := by
  rw [score,Fintype.expect_eq_sum_div_card,Fintype.card_fin,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem Tube.increment (F : Tube) (x y : Point) (u : ℤ) (hy : 0 < y.1) (j : ℕ)
    (h : ∀ b ∈ F.gates, b.gap F.det0 y u - b.gap F.det0 x u ≤ j) :
    F.score x u - F.score y u ≤ (j:ℝ) / F.levels := by
  rw [F.count,F.count,← sub_div,div_le_div_iff_of_pos_right F.levels_pos,sub_le_iff_le_add,add_comm]
  rw [← Nat.cast_add,Nat.cast_le]
  refine price_shift j ?_
  intro i hi t ht
  exact ⟨hy,fun b hb => by
    have hh := h b hb
    have he := hi.2 b hb
    rw [ht]
    push_cast at *
    linarith⟩

end
end
end Collisions.Determinant

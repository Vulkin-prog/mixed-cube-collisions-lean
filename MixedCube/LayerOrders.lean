module

public import MixedCube.LayerSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Every nonempty prime-power layer in a zero sum occurs at least twice -/

namespace Collisions.Layers
open Finset Real Complements Model
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {ι α : Type*} {m R u v n q p j d : ℕ} {a D B M : ℝ} {S : Finset ι}
    {T : Finset α} {g : α → ℝ} {f : ι → α → ℝ}
    {k : ι → ℕ} {A : Finset (Finset ι)} {w : ι → ℕ → ℝ}

variable {G : Type*} [AddCommGroup G] {ξ : ι → G}


theorem power_lcm (hp : p.Prime) (h : p^j ∣ u.lcm v) : p^j ∣ u ∨ p^j ∣ v := by
  by_cases hu : u = 0
  · exact Or.inl (hu ▸ dvd_zero _)
  by_cases hv : v = 0
  · exact Or.inr (hv ▸ dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hu hv),Nat.factorization_lcm hu hv,
    Finsupp.sup_apply,le_max_iff] at h
  rwa [hp.pow_dvd_iff_le_factorization hu,hp.pow_dvd_iff_le_factorization hv]

theorem power_occurs (hp : p.Prime) (hj : 0 < j) (h : p^j ∣ S.lcm k) :
    ∃ i ∈ S, p^j ∣ k i := by
  induction S using Finset.induction_on with
  | empty =>
    rw [lcm_empty] at h
    exact (hp.not_dvd_one ((dvd_pow_self _ hj.ne').trans h)).elim
  | @insert i T hi ih =>
    rw [lcm_insert] at h
    rcases power_lcm hp h with hh|hh
    · exact ⟨i,mem_insert_self ..,hh⟩
    obtain ⟨x,hx,he⟩ := ih hh
    exact ⟨x,mem_insert_of_mem hx,he⟩

theorem recover_order (hs : ∑ i ∈ S, ξ i = 0) {i : ι} (hi : i ∈ S) :
    addOrderOf (ξ i) ∣ (S.erase i).lcm (fun a => addOrderOf (ξ a)) := by
  have he := (sum_erase_add S ξ hi).trans hs
  rw [eq_neg_of_add_eq_zero_right he,addOrderOf_neg]
  apply addOrderOf_dvd_of_nsmul_eq_zero
  rw [smul_sum]
  exact sum_eq_zero fun a ha =>
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_lcm (f := fun b => addOrderOf (ξ b)) ha)

theorem second (hs : ∑ i ∈ S, ξ i = 0) (hk : ∀ i, addOrderOf (ξ i) = k i)
    (hp : p.Prime) (hj : 0 < j) {i : ι} (hi : i ∈ S) (hd : p^j ∣ k i) :
    ∃ b ∈ S, i ≠ b ∧ p^j ∣ k b := by
  have h := recover_order hs hi
  simp only [hk] at h
  obtain ⟨b,hb,he⟩ := power_occurs hp hj (hd.trans h)
  exact ⟨b,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm,he⟩

theorem order_two [Fintype ι] (hs : ∑ i, ξ i = 0) (hk : ∀ i, addOrderOf (ξ i) = k i) :
    Repeated 2 k := by
  rintro p hp j hj ⟨i,hi⟩
  obtain ⟨b,_,h,he⟩ := second hs hk hp hj (mem_univ i) (mem_layer.mp hi)
  exact one_lt_card.mpr ⟨i,hi,b,mem_layer.mpr he,h⟩

end
end
end Collisions.Layers

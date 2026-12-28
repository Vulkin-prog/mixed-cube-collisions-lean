module

public import MixedCube.PositiveBand
public import MixedCube.OpenGraph
public import MixedCube.Incidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Parseval on a grid with repeated labels -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate


variable {ι : Type*} {p : ℕ} {S : Finset ι} {g : ι → ℝ}

def Grid (S : Finset ι) (p : ℕ) (g : ι → ℝ) :=
  ∀ s ∈ S, ∃ z : ℤ, (p:ℝ)*g s = z

def Same (x y : ℝ) := ∃ z : ℤ, x-y = z

def equalPairs (S : Finset ι) (g : ι → ℝ) :=
  (S ×ˢ S).filter fun z => Same (g z.1) (g z.2)

theorem parseval_grid (hg : Grid S p g) (f : ι → ℝ) :
    ∑ i ∈ range p, wave S (fun s => i*g s + f s) ≤ (p:ℝ)*(equalPairs S g).card := by
  have hc (s : ι) (hs : s ∈ S) (t : ι) (ht : t ∈ S) :
      ∑ i ∈ range p, (phase (i*g s+f s-(i*g t+f t))).re ≤
        (p:ℝ) * (if Same (g s) (g t) then 1 else 0) := by
    obtain ⟨k,hk⟩ := hg s hs
    obtain ⟨l,hl⟩ := hg t ht
    have h : ∃ n : ℤ, (p:ℝ)*(g s-g t) = n := ⟨k-l,by rw [mul_sub,hk,hl,Int.cast_sub]⟩
    rw [← Complex.re_sum]
    simp_rw [show ∀ i : ℝ, i*g s+f s-(i*g t+f t) = i*(g s-g t)+(f s-f t) by
      intro i; ring,phase_add,← sum_mul,phase_sum h,phase_eq_one]
    unfold Same
    split_ifs
    · simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,mul_one]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _)
        ((Complex.re_le_norm _).trans_eq (phase_norm _))
    · simp
  simp_rw [wave_expand]
  rw [sum_comm,equalPairs,count_filter,sum_product,mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun t ht => hc s hs t ht

def vertex (S : Finset ℤ) (g : ℤ → ℝ) (P l u : ℕ) :=
  wave S (fun s => (u:ℝ)*g s - (l:ℝ)*s/P)

theorem vertex_grid {A : Finset ℤ} {x : ℤ → ℝ} (hg : Grid A p x) (P l : ℕ) :
    ∑ u ∈ range p, vertex A x P l u ≤ (p:ℝ)*(equalPairs A x).card := by
  simpa only [vertex,sub_eq_add_neg] using parseval_grid hg (fun s => -((l:ℝ)*s/P))

end
end
end Collisions.Pairs

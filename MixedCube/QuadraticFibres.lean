module

public import MixedCube.BranchBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A finite arc estimate without a prime power root count -/

namespace Collisions.Fibre
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {q d : ℕ} {a t : ℤ} {s : Finset ℤ} {W U b : ℝ}

theorem branch_total (hq : 0 < q) (hd : d ∈ q.divisors) (hw : 0 ≤ W)
    (f z : ℤ → ℤ) (hs : ∀ x ∈ s, ∀ y ∈ s, (x:ℝ)-y ≤ q)
    (hu : ∀ x ∈ s, ∀ y ∈ s, (f x:ℝ)-f y ≤ W)
    (hr : ∀ x ∈ s, (q:ℤ) ∣ a*z (f x)*(z (f x)-t)-f x)
    (hb : ∀ x ∈ s, branch q d t (z (f x)) x) :
    (s.card:ℝ) ≤ 2*Real.sqrt q+8*W := by
  let g := d.gcd (q/d)
  have he := (Nat.mem_divisors.mp hd).1
  have hg := Nat.gcd_pos_of_pos_left (q/d) (Nat.pos_of_dvd_of_pos he hq)
  have hs' : g^2 ∣ q := by
    have hh := mul_dvd_mul (Nat.gcd_dvd_left d (q/d)) (Nat.gcd_dvd_right d (q/d))
    rwa [Nat.mul_div_cancel' he,← sq] at hh
  have hh : ((s.image f).card:ℝ) ≤ 1 + 4*W/(g:ℝ)^2 := by
    apply discriminants (a := a) (t := t) hg hw
    · intro c hc y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact hu i hi j hj
    · intro c hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      exact branch_discriminant he (hb i hi) (hr i hi)
  refine le_trans (by_image f (C := 2*(g:ℝ)) ?_)
    ((mul_le_mul_of_nonneg_right hh (by positivity)).trans (product_bound hg hs' hq hw))
  intro c _
  apply branch_count (z := z c) (t := t) hq hd
  · exact fun i hi j hj => hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  · intro i hi
    rw [← (mem_filter.mp hi).2]
    exact hb i (mem_filter.mp hi).1

theorem lifted (hq : 0 < q) (ha : IsCoprime (q:ℤ) a) (hw : 0 ≤ W)
    (f : ℤ → ℤ) (hs : ∀ x ∈ s, ∀ y ∈ s, (x:ℝ)-y ≤ q)
    (hu : ∀ x ∈ s, ∀ y ∈ s, (f x:ℝ)-f y ≤ W)
    (hr : ∀ x ∈ s, (q:ℤ) ∣ a*x*(x-t)-f x) :
    (s.card:ℝ) ≤ q.divisors.card*(2*Real.sqrt q+8*W) := by
  have he (c) (hc : c ∈ s.image f) : ∃ z, (q:ℤ) ∣ a*z*(z-t)-c := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact ⟨x,hr x hx⟩
  choose! z hz using he
  have hr' (x) (hx : x ∈ s) := hz (f x) (mem_image_of_mem f hx)
  let u := fun d => s.filter fun x => branch q d t (z (f x)) x
  refine of_cover u ?_ ?_
  · intro i hi
    obtain ⟨d,hd,hb⟩ := branch_exists hq ha (hr i hi) (hr' i hi)
    exact ⟨d,hd,mem_filter.mpr ⟨hi,hb⟩⟩
  · intro d hd
    exact branch_total hq hd hw f z
      (fun i hi j hj => hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
      (fun i hi j hj => hu i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
      (fun i hi => hr' i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)

/-- Lemma 2.2, arc of length U and arbitrary starting point b. The representatives
may come from any interval of diameter at most q. Endpoints may both be included. -/
theorem arc (hq : 0 < q) (ha : IsCoprime (q:ℤ) a) (hu : 0 ≤ U)
    (hs : ∀ x ∈ s, ∀ y ∈ s, (x:ℝ)-y ≤ q)
    (h : ∀ x ∈ s, ∃ k : ℤ, (a*x*((x:ℝ)-t)/q-k) ∈ Set.Icc b (b+U)) :
    (s.card:ℝ) ≤ q.divisors.card*(2*Real.sqrt q+8*((q:ℝ)*U)) := by
  choose! k hk using h
  let f (x : ℤ) := a*x*(x-t)-q*k x
  apply lifted (t := t) hq ha (by positivity) f hs
  · intro x hx y hy
    have hv := sub_le_sub (hk x hx).2 (hk y hy).1
    have hp : (0:ℝ) < q := by exact_mod_cast hq
    unfold f
    push_cast
    field_simp at hv
    linarith
  · intro x _
    exact ⟨k x,by unfold f;ring⟩

end
end
end Collisions.Fibre

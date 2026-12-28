module

public import MixedCube.ApproxLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Only one reduced slope per opening pair -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b Δ : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m a c : ℤ} {q d : ℕ} {e k : Edge} {f g : ℤ → ℝ}

theorem tiny_integer {z : ℤ} (h : |(z:ℝ)| < 1) : z = 0 := by
  by_contra hn
  exact h.not_ge (by exact_mod_cast (show 1 ≤ |z| from abs_pos.mpr hn))

theorem reduced_unique (hp : 0 < q) (ha : IsCoprime (q:ℤ) a)
    (hc : IsCoprime (d:ℤ) c) (he : (d:ℤ)*a = q*c) : q = d ∧ a = c := by
  have hh : q ∣ d := Int.natCast_dvd_natCast.mp
    (ha.dvd_of_dvd_mul_right (show (q:ℤ) ∣ d*a from ⟨_,he⟩))
  have hg : d ∣ q := Int.natCast_dvd_natCast.mp
    (hc.dvd_of_dvd_mul_right (show (d:ℤ) ∣ q*c from ⟨_,he.symm⟩))
  obtain rfl := dvd_antisymm hh hg
  exact ⟨rfl,mul_left_cancel₀ (by positivity : (q:ℤ) ≠ 0) he⟩

theorem Line.unique (h : Line R T Δ q a) (h' : Line R T Δ d c) : q = d ∧ a = c := by
  apply reduced_unique h.pos h.cop h'.cop
  apply sub_eq_zero.mp
  apply tiny_integer
  push_cast
  rw [show (d:ℝ)*a-q*c = q*(d*Δ-c)-d*(q*Δ-a) by ring]
  refine (abs_sub ..).trans_lt ?_
  rw [abs_mul (q:ℝ),abs_mul (d:ℝ),abs_of_nonneg (Nat.cast_nonneg q),abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  linarith [h.spaced _ h'.size,h'.spaced _ h.size]

theorem common_third (h : Scale M N R T) (geo : Geometry M E) (a : TestEdges N b f g E)
    (hk : k ∈ keys M R) (ht : 0 < k.2)
    (hs : Extension M R T E k m l)
    (hc : thirdQuota M R T ≤ (common E (useful M R T E) k l).card) :
    Third M N R T b (slope f k.1 k.2) (slope f k.1 l) k.2 l
      (label f g k.1) (common E (useful M R T E) k l) := by
  have hh := support_pair h geo a (Subset.refl (useful M R T E)) k
  have he : common E (useful M R T E) k l ⊆ support E (useful M R T E) k := filter_subset _ _
  exact ⟨⟨fun i hi => hh.loc i (he hi),fun i hi => hh.main i (he hi),
    fun i hi => hh.line i (he hi)⟩,h,ht,
    (le_abs_self _).trans (Plane.mem_axis.mp (mem_product.mp hk).2),hs.pos,hs.upper,hs.far,hc,
    fun _ hi => a.pair (mem_filter.mp (mem_support.mp (he hi)).1).1 (mem_filter.mp hi).2⟩

def row (M R T : ℝ) (E : Finset Edge) (k : Edge) := support E (chosen M R T E) k

theorem row_mem (hi : m ∈ row M R T E k) : (k.1,k.1+m) ∈ chosen M R T E :=
  (mem_support.mp hi).1

theorem row_key (hi : m ∈ row M R T E k) : key E (k.1,k.1+m) = k :=
  (mem_support.mp hi).2

theorem row_good (h : Scale M N R T) (geo : Geometry M E) (hi : m ∈ row M R T E k) :
    k ∈ keys M R ∧ 0 < k.2 ∧ quota M R T ≤ (row M R T E k).card := by
  have he := useful_key h geo (chosen_useful (row_mem hi))
  rw [row_key hi] at he
  exact ⟨he.1,he.2.1,chosen_support (row_mem hi) (row_key hi)⟩

theorem line_exists (h : Scale M N R T) (geo : Geometry M E) (a : TestEdges N b f g E)
    (hi : m ∈ row M R T E k) :
    ∃ (q : ℕ) (u : ℤ), Line R T (slope f k.1 k.2) q u ∧
      Near (k.2*label f g k.1 m-((m:ℝ)-k.2)*(u/q)) (1/(1000*q*M)) := by
  obtain ⟨hk,ht,hn⟩ := row_good h geo hi
  rcases le_total M (T^20*R^6) with hm|hm
  · have hh := support_pair h geo a chosen_useful k
    exact (h.small_fit hh ht ((le_abs_self _).trans (Plane.mem_axis.mp
      (mem_product.mp hk).2)) hn hm).line_at hi
  · obtain ⟨hu,l,hl,hc⟩ := mem_filter.mp (chosen_sub (row_mem hi))
    rw [row_key hi] at hc hl
    have hg : diff (k.1,k.1+m) = m := by simp [diff]
    rw [hg] at hl
    obtain ⟨α,ν,hf⟩ := h.large_fit (common_third h geo a hk ht hl hc) hm
    exact hf.line_at (mem_filter.mpr ⟨mem_support.mpr ⟨hu,row_key hi⟩,hl.extra⟩)

end
end
end Collisions.Graph

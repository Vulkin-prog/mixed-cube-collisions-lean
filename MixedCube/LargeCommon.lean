module

public import MixedCube.GcdExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting the discarded first factors by the exact gcd -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {F₀ : ZMod p₀ → ℂ} {d₀ e₀ k₀ : ℕ}

def rejected (w : Stage) := (dyad w.M).filter fun m : ℤ => w.A < (m.gcd w.a:ℝ)

theorem rejected_card (w : Stage) : ((rejected w).card:ℝ) ≤ w.x*(6*w.M/w.A) := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hh : Ways (rejected w) (fun m => m.gcd w.a) w.x :=
    ways _ (ds_card _) fun i _ => (mem_ds w.ne).mpr (Int.gcd_dvd_right ..)
  refine by_fibres hh (by positivity) ?_
  intro m hm I hs he
  have hn := Int.gcd_pos_of_ne_zero_right m w.ne
  have hd : 0 < (m.gcd w.a:ℤ) := by exact_mod_cast hn
  have hi (i) (h : i ∈ I) := (mem_filter.mp (hs h)).1
  have ho (i) (h : i ∈ I) := (pos_dyad (hi i h))
  have hg (i) (h : i ∈ I) : |(i:ℝ)| ≤ 2*w.M := by
    rw [abs_of_pos (by exact_mod_cast ho i h : 0 < (i:ℝ))]
    exact (mem_dyad.mp (hi i h)).2
  have hy (i) (h : i ∈ I) : (m.gcd w.a:ℤ) ∣ i := by
    rw [← he i h]
    exact Int.gcd_dvd_left ..
  refine ((ways_multiples id (by positivity) hd.ne' hg (fun i h => (ho i h).ne') hy).finish
    (fun _ _ _ _ eq => eq)).trans ?_
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),← mul_div_assoc,← mul_assoc]
  norm_num
  gcongr
  exact (mem_filter.mp hm).2.le

def triples (w : Stage) :=
  ((dyad w.Q) ×ˢ (dyad w.N) ×ˢ rejected w).filter fun i => i.1 ∣ i.2.2*i.2.1-w.a

theorem mem_triples {i : ℤ × ℤ × ℤ} (h : i ∈ triples w) :
    i.1 ∈ dyad w.Q ∧ i.2.1 ∈ dyad w.N ∧ i.2.2 ∈ rejected w ∧ i.1 ∣ i.2.2*i.2.1-w.a := by
  simp only [triples,mem_filter,mem_product] at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩

end
end
end Collisions.Bilinear

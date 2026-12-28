module

public import MixedCube.LargeCommon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A separate count for exact products and nonzero differences -/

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

variable {I : Finset (ℤ × ℤ × ℤ)}

theorem rejected_zero (hi : I ⊆ triples w) (hz : ∀ i ∈ I, i.2.2*i.2.1 = w.a) :
    (I.card:ℝ) ≤ 6*w.Q*(2*w.x) := by
  have ha := w.a_le.trans (w.ymono (by decide : 4 ≤ 20))
  have hq := dyad_ways (fun i : ℤ × ℤ × ℤ => i.1) w.qone (s₀ := I)
    (fun i h => (mem_triples (hi h)).1)
  have hn := signed_ways w.budget (fun i : ℤ × ℤ × ℤ => i.2.1) w.ne ha (S := I)
    (fun i h => by rw [← hz i h];exact dvd_mul_left ..)
  refine (hq.pair hn).finish ?_
  intro i h j h' he
  obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj he
  have hn := (pos_dyad (mem_triples (hi h)).2.1).ne'
  exact Prod.ext eq₁ (Prod.ext eq₂ (mul_right_cancel₀ hn
    (by rw [hz i h,eq₂,hz j h'])))

theorem rejected_nonzero (hi : I ⊆ triples w) (hz : ∀ i ∈ I, i.2.2*i.2.1 ≠ w.a) :
    (I.card:ℝ) ≤ 6*w.N*(w.x*(6*w.M/w.A))*(2*w.x) := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hn := dyad_ways (fun i : ℤ × ℤ × ℤ => i.2.1) w.none (s₀ := I)
    (fun i h => (mem_triples (hi h)).2.1)
  have hm := ways (fun i : ℤ × ℤ × ℤ => i.2.2) (rejected_card w) (s := I)
    (fun i h => (mem_triples (hi h)).2.2.1)
  refine by_fibres (hn.pair hm) (by positivity) ?_
  intro j hj S hs he
  have hd := mem_triples (hi hj)
  have ha : |((j.2.2*j.2.1-w.a:ℤ):ℝ)| ≤ w.Y^20 :=
    (narrow_diff w.reserve.ytwo
      (short_bound (w.dyad_le w.m_high (mem_filter.mp hd.2.2.1).1)
        (w.dyad_le w.n_global hd.2.1)) w.a_le).trans (w.ymono (by decide))
  have hp (i) (h : i ∈ S) : i.1 ∣ j.2.2*j.2.1-w.a := by
    have hu := (mem_triples (hi (hs h))).2.2.2
    rw [show i.2 = j.2 from he i h] at hu
    exact hu
  exact (signed_ways w.budget Prod.fst (sub_ne_zero.mpr (hz j hj)) ha hp).finish
    fun i h k h' eq => Prod.ext eq ((show i.2 = j.2 from he i h).trans (he k h').symm)

theorem triples_card (w : Stage) : ((triples w).card:ℝ) ≤ w.x^4*w.Y^2/w.A := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have he : w.Q*w.A ≤ w.Y^2 := by
    calc
      _ ≤ w.L*w.Y*w.L := by gcongr;exact w.q_high;exact w.al
      _ = w.L^2*w.Y := by ring
      _ ≤ w.Y*w.Y := by gcongr;exact w.yl (by decide)
      _ = _ := (sq _).symm
  rw [← card_filter_add_card_filter_not (s := triples w) (fun i => i.2.2*i.2.1 = w.a),Nat.cast_add]
  refine (add_le_add (rejected_zero (filter_subset _ _) (fun i h => (mem_filter.mp h).2))
    (rejected_nonzero (filter_subset _ _) (fun i h => (mem_filter.mp h).2))).trans ?_
  calc
    _ = (12*w.x*(w.Q*w.A)+72*w.x^2*(w.M*w.N))/w.A := by field_simp;ring
    _ ≤ (12*w.x^3*w.Y^2+72*w.x^2*(w.x*w.Y^2))/w.A := by
      gcongr ?_ / _
      exact add_le_add (mul_le_mul (by gcongr;exact le_self_pow₀ w.xone (by decide))
        he (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left w.mn (by positivity))
    _ = (84*w.x^3)*w.Y^2/w.A := by ring
    _ ≤ _ := by
      rw [show w.x^4 = w.x*w.x^3 by ring]
      gcongr
      linarith [w.large]

end
end
end Collisions.Bilinear

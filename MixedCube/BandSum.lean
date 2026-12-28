module

public import MixedCube.BandCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing the bands and retaining the density on short lines -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {E T C A Q O α β γ : ℝ} {w : Point} {D₀ k₀ : ℤ} {b₁ b₂ : Frame p}
  {l : Fin 4 → Point} {G : Data d 4} {Ψ : Point → ℂ} {s : Finset (Frame p)}
    {t : Finset Point}

variable {ρ : Residue d} {u₁ u₂ : Residue p} {A₁ A₂ : Fin 4 → Point}
    {f₁ f₂ : Fin 4 → ℤ → ℂ} {c : ZMod p} {ω : Residue d → ℂ}

variable [Fact p.Prime] [NeZero d]

def total (G : Data d 4) (Ψ : Point → ℂ) (R : ℝ) :=
  ∑ x ∈ visible (square R), summand G x*Ψ x

def bill (p n : ℕ) (R W A : ℝ) :=
  ((n:ℝ)+1)*bandCost p R W (W^n) A + (4+9*p/(W^n)^2)*(9*R^2/p*A)

theorem finite_mode (hv : Valid G p U) (hΨ : Annular T R H Ψ)
    (hR : (d:ℝ)*p ≤ R) (n : ℕ) (hw : 1 ≤ W)
    (ht : ∀ J : ℝ, 1 ≤ J → J ≤ W^n →
      MotionBound G p T H U (2*J*√p) (radius p J R)) :
    ‖total G Ψ R‖ ≤ bill p n R W (mass G) := by
  obtain ⟨s,hs,hi⟩ := Frame.family (p := p) (square R)
  have hl (i) : red p (perp (G.l i)) ≠ 0 := by
    intro hz
    have hh := red_inj_at_zero
      ((size_perp _).le.trans_lt ((hv.size i).trans_lt hv.clear)) hz
    exact hv.rows i (by simpa [perp,Prod.ext_iff,and_comm] using hh)
  let F (B : Frame p) := ∑ x ∈ B.points (square R), summand G x*Ψ x
  let a := s.filter (fun B => B.keep G.l (W^n))
  let c := s.filter (fun B => ¬ B.keep G.l (W^n))
  have eq : total G Ψ R = (∑ B ∈ a, F B) + ∑ B ∈ c, F B :=
    (Frame.partition hs hi _).trans (sum_filter_add_sum_filter_not s _ F).symm
  have hw' := zero_lt_one.trans_le hw
  have hg := gain_pos p
  have hm := mass_pos G
  rw [eq,bill]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · have hr : ∀ B ∈ a, Frame.rank B W ∈ range (n+1) :=
      fun B hb => mem_range.mpr (Nat.lt_succ_of_le (Frame.ranked hw (mem_filter.mp hb).2).1)
    rw [← sum_fiberwise_of_maps_to hr]
    have hn (i : ℕ) (hi : i ∈ range (n+1)) : W^i ≤ W^n :=
      pow_le_pow_right₀ hw (Nat.le_of_lt_succ (mem_range.mp hi))
    have hu (i : ℕ) (hi : i ∈ range (n+1)) :
        ‖∑ B ∈ a with Frame.rank B W = i, F B‖ ≤ bandCost p R W (W^n) (mass G) := by
      have hh := one_le_pow₀ (n := i) hw
      refine (band_estimate hv hΨ hR hh (Frame.group_band hs hw n i)
        (ht _ hh (hn i hi))).trans ?_
      unfold bandCost
      gcongr
      exact Nat.le_of_lt_succ (mem_range.mp hi)
    refine (bounded_sum _ _ _ hu).trans_eq ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
  · have hh := Frame.discarded hs hl (show 0 < W^n by positivity)
    push_cast at hh
    exact (bounded_sum _ _ _ (fun B _ => one_output hR hv.coprime hΨ B G)).trans
      (mul_le_mul_of_nonneg_right hh (by positivity))

end
end
end Collisions.Axes

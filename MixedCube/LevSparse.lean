module

public import MixedCube.LevWeil
public import MixedCube.LevCrossing

/-! # A left column supported on a sparse set of differences -/

namespace Collisions.Levels
open MeasureTheory Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight PairPrimeMoment
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate Topology

variable {N u v : ℕ} {Y Z W P Q A E : ℝ} {a b : ℤ → ℂ}
  {I J : Finset ℤ} {S T : Finset ℕ} {α β : ℕ → ℂ}

open SpectralProbe.ExchangeBudget
variable {hN : 0 < N} {hv : 0 < v} {hu : 0 < u} {hY : 1 ≤ Y} {g : LogTest Y}

variable {C D H L U V X R t s : ℝ} {c q d j m n : ℕ} {a₁ a₂ k₁ k₂ : ℤ}
variable {q₀ c₀ N₀ : ℕ+}
open Finset
open IntervalMean (logPhase logPhase_norm unitPhase unitPhase_norm)
variable {x y : ℝ} {a₃ k₃ : ℤ}
variable {w : MixedModulus u v} {minus : Bool}
variable {r i : ℕ} {a₄ : ℤ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ} {I₁ I₂ : Finset ℕ}
    {B F M G : ℝ}
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)


def rareBill (Z B A H F : ℝ) :=
  Z * Real.sqrt B * Real.sqrt ((A*H)^2*F) * (H^2)^2

variable (h : Crossing u v a₁ a₂ H A I₁ I₂)
include h

theorem Crossing.weil [NeZero q] (hx : Scope X Z)
    (hs : S₂ ⊆ I₁ ×ˢ I₂) (hh : ∀ p ∈ S₂, 0 ≤ chord u v a₁ a₂ p)
    (ha : ∀ p ∈ S₂, ‖a₂' p‖ ≤ 1) (hm : ∀ p ∈ S₂, pitch u v a₁ a₂ p ∈ S)
    (hd : u*v ∣ q) (hb : (q:ℝ) ≤ B) (hf : (q:ℝ) ≤ u*v*F) (hX : B ≤ X^20)
    (s t : ℝ) :
    ‖rawSquare q S (scaled (collect S₂ (pitch u v a₁ a₂) a₂') s) t‖ ≤
      rareBill Z B A H F := by
  obtain ⟨r, hr⟩ := hd
  have hp := NeZero.pos q
  rw [hr] at hp hf
  have hd : (r:ℝ) ≤ F := by
    rw [Nat.cast_mul,Nat.cast_mul] at hf
    exact le_of_mul_le_mul_left hf (mul_pos (Nat.cast_pos.mpr h.up) (Nat.cast_pos.mpr h.vp))
  have hg (i) (_ : i ∈ S) (hi : collect S₂ (pitch u v a₁ a₂) a₂' i ≠ 0) :
      (Nat.gcd q i:ℝ) ≤ (A*H)^2*F := by
    obtain ⟨p,hp',_⟩ := exists_ne_zero_of_sum_ne_zero hi
    obtain ⟨h0,rfl⟩ := mem_filter.mp hp'
    exact (h.gcd (hs h0) (pitch_cast (hh _ h0)) hr (Nat.pos_of_mul_pos_left hp)).trans
      (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  have hh' := (collect_mass ha hm).trans ((Nat.cast_le.mpr (card_le_card hs)).trans h.plain)
  refine (weil_raw (hx.div q (hb.trans hX)) hg hh' s t).trans ?_
  have hz := hx.zp
  unfold rareBill;gcongr

theorem Crossing.sparse (hx : Scope X Z) (hN : 0 < N) (hp : 0 < P) (hy : 1 ≤ Y)
    (hs : S₂ ⊆ I₁ ×ˢ I₂) (hh : ∀ p ∈ S₂, 0 ≤ chord u v a₁ a₂ p)
    (ha : ∀ p ∈ S₂, ‖a₂' p‖ ≤ 1) (hm : ∀ p ∈ S₂, pitch u v a₁ a₂ p ∈ S)
    (hi : S ⊆ box P)
    (hd : u*v ∣ N) (hb : 100000*(P*Y) ≤ B) (hf : B ≤ u*v*F) (hX : B ≤ X^20) :
    Priced hN P Y S (collect S₂ (pitch u v a₁ a₂) a₂')
      (envelope N P Y ((1+2*A*H/u)*S₂.card) (rareBill Z B A H F)) := by
  have hz := hx.zp
  have hn : 0 ≤ rareBill Z B A H F := by unfold rareBill; positivity
  apply priced hN hp hy hi (h.energy hs hh ha hm) hn
  intro c hc s t
  have he := (modulus_high hN hc).trans hb
  have hd' : u*v ∣ ((positive hN*c:ℕ+):ℕ) := hd.trans (dvd_mul_right N _)
  exact (h.weil hx hs hh ha hm hd' he (he.trans hf) hX s t).trans
    ((le_mul_of_one_le_right hn (one_le_pow₀ (by simp))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))))

end
end
end Collisions.Levels

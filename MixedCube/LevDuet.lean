module

public import MixedCube.LevGridSum
public import MixedCube.LevReduce

/-! # The logarithmically twisted sum over a pair of rows -/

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


def duet (d : ℕ) (k l : ℤ) (p : ℕ × ℕ) := rational k d p.1*rational l d p.2
def duetFreq (u v : ℕ) (a b : ℤ) (I J : Finset ℕ) (d : ℕ) (k l : ℤ) :=
  collect (I ×ˢ J) (pitch u v a b) (duet d k l)

theorem duet_one (d : ℕ) (k l : ℤ) (p : ℕ × ℕ) : ‖duet d k l p‖ = 1 := by
  simp [duet,rational,FreeNumerator.phase_norm]

theorem duet_conj (u v : ℕ) (a b : ℤ) (I J : Finset ℕ) (d : ℕ) (k l : ℤ) :
    (fun i => conj (duetFreq u v a b I J d k l i)) =
    duetFreq u v a b I J d (-k) (-l) := by
  unfold duetFreq
  rw [collect_conj]
  have he (k : ℤ) (n : ℕ) := congrFun (rational_conj k d) n
  simp only [duet,map_mul,he]
  rfl

theorem pitch_real (hp : 0 ≤ chord u v a₁ a₂ p₁) :
    (pitch u v a₁ a₂ p₁:ℝ) = (a₁:ℝ)*v*p₁.1+a₂*u*p₁.2 := by
  rw [← Int.cast_natCast, pitch_cast hp,chord]
  push_cast;ring

theorem pitch_phase [NeZero q] [NeZero m] [NeZero n]
    (he : q = n*v) (he' : q = m*u) (hn : n ∣ q) (hm : m ∣ q)
    (hp : 0 ≤ chord u v a₁ a₂ p₁) (k₁ k₂ : ℤ) (d : ℕ) (z : (ZMod q)ˣ) :
    duet d k₁ k₂ p₁ * phase (pitch u v a₁ a₂ p₁*loc z) =
    phase (p₁.1 * turn n d (-a₁) k₁ (rep (ZMod.unitsMap hn z)) +
      p₁.2 * turn m d (-a₂) k₂ (rep (ZMod.unitsMap hm z))) := by
  have hh (N r : ℕ) (he : q = N*r) : (r:ℝ)*loc z = -(rep z:ℝ)/N := by
    have hr := NeZero.pos q
    rw [he] at hr
    have hp := Nat.pos_of_mul_pos_left hr
    have hn := Nat.pos_of_mul_pos_right hr
    unfold loc
    rw [show (q:ℝ) = N*r by exact_mod_cast he]
    field_simp
  rw [FreeNumerator.phase_add,← reduce_turn hn,← reduce_turn hm,duet,rational,rational,
    ← FreeNumerator.phase_add,← FreeNumerator.phase_add,← FreeNumerator.phase_add,pitch_real hp]
  congr 1
  unfold turn
  push_cast
  linear_combination a₁*p₁.1 * (hh n v he) + a₂*p₁.2 * (hh m u he')

end
end
end Collisions.Levels

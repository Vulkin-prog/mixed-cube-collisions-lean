module

public import MixedCube.LevDenseRate
public import MixedCube.LevDisjointBoxes

/-! # Moving the sign through the mixed difference column -/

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

open Complements.Central (Cover)
open Progressions (Ambient Between SplitSize)
variable {s₁ s₂ t₁ t₂ t₃ γ θ₀ ξ₀ h₀ l₀ z₀ j₀ σ δ₀ ρ ν Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
    {n₁ n₂ d₁ d₂ u₁ u₂ r₁ c₁ g₀ : ℕ}
variable {z₁ Δ κ₀ : ℝ} {a₅ b₁ b₂ : ℤ}

def packet (C : ℝ) (n₁ n₂ : ℕ) (minus : Bool) (T : Finset ℕ) (k : ℤ)
    (d : ℕ) (u v : ℕ) (a b : ℤ) (p : ℕ × ℕ) :=
  ∑ j ∈ T, rational k d j * kernel C n₁ n₂ (freq minus (pitch u v a b p)) j

theorem packet_eq (hh : ∀ p ∈ S₂, pitch u v a₁ a₂ p ∈ S)
    (C : ℝ) (n₁ n₂ : ℕ) (minus : Bool) (T : Finset ℕ) (k : ℤ) (d : ℕ)
    (a : ℕ × ℕ → ℂ) :
    (∑ p ∈ S₂, a p * packet C n₁ n₂ minus T k d u v a₁ a₂ p) =
      block C n₁ n₂ minus S T (collect S₂ (pitch u v a₁ a₂) a) (rational k d) := by
  let f (i : ℕ) := ∑ j ∈ T, rational k d j * kernel C n₁ n₂ (freq minus i) j
  refine (collect_sum hh a f).symm.trans ?_
  simp only [f,block,mul_sum,mul_assoc]

theorem polar_collect (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ)
    (a : ℕ × ℕ → ℂ) (minus : Bool) :
    (fun i => polar minus (collect S f a i)) =
    collect S f (fun p => polar minus (a p)) := by
  cases minus
  · rfl
  exact collect_conj ..

theorem polar_norm (minus : Bool) (x : ℂ) : ‖polar minus x‖ = ‖x‖ := by
  cases minus <;> simp [polar]

theorem polar_duet (u v : ℕ) (a b : ℤ) (I J : Finset ℕ)
    (d : ℕ) (l k : ℤ) (minus : Bool) :
    ∃ r s, (fun i => polar minus (duetFreq u v a b I J d l k i)) =
      duetFreq u v a b I J d r s := by
  cases minus
  · exact ⟨l,k,rfl⟩
  exact ⟨-l,-k,duet_conj ..⟩

end
end
end Collisions.Levels

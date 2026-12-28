module

public import MixedCube.LevRowAbel
public import MixedCube.LevIncrement

/-! # Variation on an affine grid inside one dyad -/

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


def Flat (I J : Finset ℕ) (P x y : ℝ) :=
  ∀ i ∈ I, ∀ j ∈ J, P ≤ x*i+y*j ∧ x*i+y*j ≤ 2*P

theorem Flat.transpose (h : Flat I₁ I₂ P x y) : Flat I₂ I₁ P y x := by
  intro j hj i hi
  rw [add_comm]; exact h i hi j hj

theorem Flat.length (h : Flat I₁ I₂ P x y) (hp : 0 < P) (hj : I₂.Nonempty)
    (i) (hi : i ∈ I₁) (k) (hk : k ∈ I₁) (he : i ≤ k) :
    ((k:ℝ)-i)*(|x|/P) ≤ 1 := by
  obtain ⟨j,hj⟩ := hj
  rw [← mul_div_assoc,div_le_one hp,← abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr he)),
    ← abs_mul,abs_le]
  constructor <;> linarith [(h i hi j hj).1,(h i hi j hj).2,(h k hk j hj).1,(h k hk j hj).2]

theorem hop (hx : P ≤ x) (hy : P ≤ x+y) (hp : 0 < P) (t : ℝ) :
    ‖logPhase t (x+y)-logPhase t x‖ ≤ |t| * (|y|/P) := by
  simpa only [add_sub_cancel_left,mul_div_assoc] using phase_variation hp hy hx t

theorem corner (hp : 0 < P) (hx : P ≤ x) (hy : P ≤ x+y) (hu : P ≤ x+U)
    (hv : P ≤ x+y+U) (t : ℝ) :
    ‖(logPhase t (x+y+U) - logPhase t (x+U)) - (logPhase t (x+y) - logPhase t x)‖ ≤
      (|t|+|t|^2) * (|y|/P) * (|U|/P) := by
  simpa only [add_sub_cancel_left] using phase_rectangle hp hx hy hu hv (by ring) t

theorem next_x (x y : ℝ) (i j : ℕ) :
    x*((i+1:ℕ):ℝ)+y*j = x*i+y*j+x := by push_cast;ring

theorem next_y (x y : ℝ) (i j : ℕ) :
    x*i+y*((j+1:ℕ):ℝ) = x*i+y*j+y := by push_cast;ring

theorem Flat.first (h : Flat I₁ I₂ P x y) (hp : 0 < P)
    (hi : i ∈ I₁) (hi' : i+1 ∈ I₁) (hj : j ∈ I₂) (t : ℝ) :
    ‖logPhase t (x*((i+1:ℕ):ℝ)+y*j)-logPhase t (x*i+y*j)‖ ≤ |t| * (|x|/P) := by
  rw [next_x]
  exact hop (h _ hi _ hj).1 (by rw [← next_x];exact (h _ hi' _ hj).1) hp t

theorem Flat.mixed (h : Flat I₁ I₂ P x y) (hp : 0 < P)
    (hi : i ∈ I₁) (hi' : i+1 ∈ I₁) (hj : j ∈ I₂) (hj' : j+1 ∈ I₂) (t : ℝ) :
    ‖(logPhase t (x*((i+1:ℕ):ℝ)+y*((j+1:ℕ):ℝ)) - logPhase t (x*i+y*((j+1:ℕ):ℝ))) -
      (logPhase t (x*((i+1:ℕ):ℝ)+y*j) - logPhase t (x*i+y*j))‖ ≤
      (|t|+|t|^2) * (|x|/P) * (|y|/P) := by
  have ha := (h _ hi' _ hj).1
  have hb := (h _ hi _ hj').1
  have hc := (h _ hi' _ hj').1
  rw [next_y,next_x] at hc
  rw [next_x] at ha
  rw [next_y] at hb
  rw [next_y,next_x,next_y]
  exact corner hp (h _ hi _ hj).1 ha hb hc t

end
end
end Collisions.Levels

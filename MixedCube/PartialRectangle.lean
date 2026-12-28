module

public import MixedCube.SecondCount
public import MixedCube.Seed
public import KloostermanComplements.WeightedKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Cauchy–Schwarz on only a chosen initial block of coordinates -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Field K] [Fintype K]

def Test (W : Fin n → (Fin n → K) → ℂ) :=
  (∀ i t, ‖W i t‖ ≤ 1) ∧ (∀ i, MissesBoxCoordinate (W i) i)

def Capped (r : ℕ) (F : (Fin n → K) → ℂ) (V : ℝ) :=
  ∀ W, Test W → ‖boxTestCorrelation F W‖ ^ (2^r) ≤ V

theorem cap_step (r : ℕ) (F : (Fin (n+1) → K) → ℂ) (V : K → K → ℝ)
    (hv : ∀ a b, Capped r (boxTailPhase F a b) (V a b)) :
    Capped (r+1) F (𝔼 a, 𝔼 b, V a b) := by
  intro W hw
  let G (a b : K) := boxTestCorrelation (boxTailPhase F a b) (boxTailTests W a b)
  have he : ‖boxTestCorrelation F W‖^2 ≤ 𝔼 a, 𝔼 b, ‖G a b‖ := by
    refine (boxTestCorrelation_square_le F W (hw.1 0) (hw.2 0)).trans ?_
    simp only [expect_re]
    exact expect_le_expect fun a _ => expect_le_expect fun b _ => Complex.re_le_norm _
  rw [pow_succ',pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) he _).trans
    ((expect_double_pow_two_pow_le r _ (fun _ _ => norm_nonneg _)).trans ?_)
  exact expect_le_expect fun a _ => expect_le_expect fun b _ =>
    hv a b _ ⟨boxTailTests_norm W hw.1 _ _,boxTailTests_misses W hw.2 _ _⟩

theorem peel (r j : ℕ) (f : K → (Fin m → K) → ℂ) (u : K) (V : (Fin j → K) → ℝ)
    (hv : ∀ h x, Capped r (stripe f h x) (V h)) :
    Capped (r+j) (slides j f u) (𝔼 h, V h) := by
  induction j generalizing f u with
  | zero =>
    simp only [expect_empty_tuple,show slides 0 f u = f u from funext (slides_zero _ _)]
    have e : stripe f (fun i : Fin 0 => Fin.elim0 i) u = f u := by
      funext t
      simp [stripe]
    rw [← e]
    exact hv _ u
  | succ j ih =>
    have he (a : K) :
        (𝔼 b, 𝔼 h, V (Fin.cons (b-a) h)) = 𝔼 h, V h := by
      rw [expect_fin_cons V]
      exact Fintype.expect_equiv (Equiv.subRight a) _ _ (fun b => rfl)
    have hV : (𝔼 h, V h) = 𝔼 a, 𝔼 b, 𝔼 h, V (Fin.cons (b-a) h) := by
      simp only [he,Fintype.expect_const]
    rw [hV]
    refine cap_step (r+j) _ _ ?_
    intro a b
    rw [tail_slide]
    refine ih (vary f (b-a)) (u+a) (fun h => V (Fin.cons (b-a) h)) ?_
    intro h x
    rw [← stripe_cons]
    exact hv _ x

end
end
end Collisions.Axes

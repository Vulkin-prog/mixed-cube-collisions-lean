module

public import MixedCube.CombinedModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Controlling periodic weights by duality against the characters -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}

variable {f : ℝ} {a₁ a₂ : ℝ} {i : Fin F.levels}

variable [NeZero m] {R₀ : Finset (Residue m)} {I₀ : Finset ℤ}
  {j₀ : ZMod m} {τ : Residue m} {v₀ : (ZMod m)ˣ}

variable {W₀ : Point → Point → ℂ} {χ : Point → ℂ}


abbrev Tests4 := (Point → Point → ℂ) →ₗ[ℂ] ℂ

def Fourier (m : ℕ) [NeZero m] (W : Point → Point → ℂ) (B : ℝ) :=
  ∀ (V : Tests4) (C : ℝ), (∀ α β, ‖V (tone m α β)‖ ≤ C) → ‖V W‖ ≤ B*C

variable {V₀ : Point → Point → ℂ}

theorem Fourier.mono (h : Fourier m W₀ B) (h' : B ≤ C) : Fourier m W₀ C :=
  fun V U hU => (h V U hU).trans (mul_le_mul_of_nonneg_right h'
    ((norm_nonneg _).trans (hU 0 0)))

theorem Fourier.basic (m : ℕ) [NeZero m] (α β : Point) :
    Fourier m (tone m α β) 1 :=
  fun _ _ h => by rw [one_mul];exact h α β

theorem Fourier.const (m : ℕ) [NeZero m] {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Fourier m (fun _ _ => z) 1 := by
  intro V C h
  have he : (fun (_ _ : Point) => z) = z • tone m 0 0 := by
    funext x w; simp [tone,first,dot]
  rw [he,map_smul,smul_eq_mul,norm_mul,one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (h 0 0)

def applyWeight (V : Tests4) (W : Point → Point → ℂ) : Tests4 where
  toFun U := V (W*U)
  map_add' _ _ := by rw [mul_add,map_add]
  map_smul' _ _ := by rw [mul_smul_comm,map_smul];rfl

theorem tone_mul (m : ℕ) [NeZero m] (α β a b : Point) :
    tone m α β * tone m a b = tone m (α+a) (β+b) := by
  funext x w
  have he (α a x : Point) : dot (α+a) x = dot α x + dot a x := by simp [dot];ring
  simp only [Pi.mul_apply,tone,first,he,Int.cast_add,AddChar.map_add_eq_mul];ring

theorem Fourier.mul (h : Fourier m W₀ B) (h' : Fourier m V₀ C) :
    Fourier m (W₀*V₀) (B*C) := by
  intro V A hA
  rw [mul_assoc]
  refine Eq.trans_le (congrArg (fun r => ‖V r‖) (mul_comm W₀ V₀))
    (h (applyWeight V V₀) _ ?_)
  intro α β
  change ‖V (V₀ * tone m α β)‖ ≤ C*A
  rw [mul_comm]
  exact h' (applyWeight V (tone m α β)) A fun a b => by
    change ‖V (tone m α β * tone m a b)‖ ≤ A
    rw [tone_mul]
    exact hA _ _

theorem Fourier.add (h : Fourier m W₀ B) (h' : Fourier m V₀ C) :
    Fourier m (W₀+V₀) (B+C) := by
  intro V A hA
  rw [map_add,add_mul]
  exact (norm_add_le ..).trans (add_le_add (h V A hA) (h' V A hA))

theorem Fourier.sub (h : Fourier m W₀ B) (h' : Fourier m V₀ C) :
    Fourier m (W₀-V₀) (B+C) := by
  intro V A hA
  rw [map_sub,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (h V A hA) (h' V A hA))

theorem Fourier.sum {s : Finset ι} {W : ι → Point → Point → ℂ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Fourier m (W i) (b i)) : Fourier m (∑ i ∈ s, W i) (∑ i ∈ s, b i) := by
  intro V A hA
  rw [map_sum,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => h i hi V A hA)

theorem Fourier.average [Fintype ι] [Nonempty ι] {W : ι → Point → Point → ℂ}
    (h : ∀ i, Fourier m (W i) B) : Fourier m (𝔼 i, W i) B := by
  intro V A hA
  have he : V (𝔼 i, W i) = 𝔼 i, V (W i) := by
    change V.restrictScalars ℚ≥0 (𝔼 i, W i) = _
    rw [map_expect]
    rfl
  rw [he]
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect (fun i _ => h i V A hA)).trans_eq (Fintype.expect_const _))

end
end
end Collisions.Determinant

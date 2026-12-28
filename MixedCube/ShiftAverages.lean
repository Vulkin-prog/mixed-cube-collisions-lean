module

public import MixedCube.ShiftedReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Repeated discrete smoothing of one coordinate -/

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


def displacement (v : Fin k → Fin n) : ℤ := ∑ i, ((v i).val:ℤ)

def meanStep (n : ℕ) (f : ℝ) : ℂ := 𝔼 i : Fin n, additive (f*i.val)

abbrev Tube.Sample (F : Tube) := Fin F.depth → Fin F.step

theorem shift_price (v : F.Sample) :
    |(displacement v:ℝ)| ≤ F.depth*(F.step:ℝ) := by
  have he (i : Fin F.depth) : ((v i).val:ℝ) ≤ F.step := Nat.cast_le.mpr (v i).isLt.le
  unfold displacement
  push_cast
  rw [abs_of_nonneg (sum_nonneg (fun _ _ => by positivity))]
  simpa using sum_le_sum (s := univ) (fun i _ => he i)

theorem shift_inside (h : Smooth F L) (v : F.Sample) : |(displacement v:ℝ)| ≤ F.width :=
  (shift_price v).trans h.travel

theorem mean_power (f : ℝ) (n k : ℕ) :
    (𝔼 v : Fin k → Fin n, additive (f*(displacement v:ℝ))) = meanStep n f ^ k := by
  induction k with
  | zero =>
    simp [displacement,additive_zero]
  | succ k ih =>
    rw [expect_fin_cons,pow_succ',← ih,meanStep,Fintype.expect_mul_expect]
    refine expect_congr rfl fun i _ => expect_congr rfl fun v _ => ?_
    have he : displacement (Fin.cons i v) = i.val + displacement v := by
      unfold displacement
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
    rw [he,Int.cast_add,Int.cast_natCast,mul_add,additive_add]

theorem mean_bound (n : ℕ) (hf : |f| ≤ 1/2) :
    ‖meanStep n f‖ * (n:ℝ) * |f| ≤ 1/2 := by
  rw [meanStep,← Complex.norm_natCast,← norm_mul,mul_comm _ (n:ℂ),
    show (n:ℂ) = ((univ : Finset (Fin n)).card:ℂ) by simp,card_mul_expect]
  let V (t : ℤ) := additive (f*t)
  have he (t : ℤ) : V (t+1) = V t * additive f := by
    unfold V;rw [Int.cast_add,Int.cast_one,mul_add,mul_one,additive_add]
  have hi : ∑ i : Fin n, additive (f*i.val) = ∑ t ∈ Icc (0:ℤ) (n-1), V t := by
    rw [interval_sum]
    simp [V,Fin.sum_univ_eq_sum_range (fun i => additive (f*i))]
  rw [hi]
  refine interval_chord (V := V) hf (fun _ => additive_norm _) he _ ?_
  exact fun _ ha _ hb _ hl hu =>
    mem_Icc.mpr ⟨(mem_Icc.mp ha).1.trans hl,hu.trans (mem_Icc.mp hb).2⟩

end
end
end Collisions.Determinant

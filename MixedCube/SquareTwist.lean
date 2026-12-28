module

public import MixedCube.FourWays
public import KloostermanComplements.LogTwist
public import KloostermanComplements.FormSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Twisting a short U³ input by an arbitrary real quadratic -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [NeZero p] {F G : ZMod p → ℂ} {t : ℝ}


def smallArc (F : ZMod p → ℂ) := ∀ z, F z ≠ 0 → 2*z.val < p

def sqPhase (t : ℝ) (z : ZMod p) := additive (t*(representative z:ℝ)^2)

def twisted (t : ℝ) (F : ZMod p → ℂ) (z : ZMod p) := sqPhase t z * F z

omit [NeZero p] in
theorem norm_twisted (F : ZMod p → ℂ) (t : ℝ) (z : ZMod p) :
    ‖twisted t F z‖ = ‖F z‖ := by rw [twisted,sqPhase,norm_mul,additive_norm,one_mul]

theorem rep_add {x h : ZMod p} (hf : smallArc F) (hx : F x ≠ 0) (hh : F (x+h) ≠ 0) :
    (representative (x+h):ℝ) = representative x + (representative h:ℝ) := by
  have he : representative (x+h) = representative x + representative h := by
    simpa only [representative,ite_eq_left (hf _ hh),ite_eq_left (hf _ hx)] using
      no_wrap (hf _ hx) (hf _ hh)
  exact_mod_cast he

theorem twist_diff (hf : smallArc F) (t : ℝ) (h k : ZMod p) :
    LocalCube.four (twisted t F) h k = fun z =>
      additive (2*t*(representative h:ℝ)*representative k) * LocalCube.four F h k z := by
  funext z
  let P (v : ZMod p) := t*(representative v:ℝ)^2
  have he : LocalCube.four (twisted t F) h k z =
      additive (P z + P (z+k+h) - P (z+k) - P (z+h)) * LocalCube.four F h k z := by
    simp only [LocalCube.four,multiplicativeDerivative,twisted,sqPhase,star_mul,star_star,P,
      Mellin.additive_diff,additive_add]
    ring
  rw [he]
  by_cases hs : LocalCube.four F h k z = 0
  · rw [hs,mul_zero,mul_zero]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := Mellin.step_support hs
  unfold P
  rw [rep_add hf h₂ h₃,rep_add hf h₀ h₂,rep_add hf h₀ h₁]
  congr 2
  ring

theorem twist_norm (hf : smallArc F) (t : ℝ) : gowersNorm 3 (twisted t F) = gowersNorm 3 F := by
  apply (pow_left_inj₀ (gowersNorm_nonneg 2 _) (gowersNorm_nonneg 2 _)
    (by decide : (8:ℕ) ≠ 0)).mp
  refine (gowersNorm_derivative 1 _).trans (Eq.trans ?_ (gowersNorm_derivative 1 _).symm)
  refine expect_congr rfl fun h _ => ?_
  refine (gowersNorm_derivative 0 _).trans (Eq.trans ?_ (gowersNorm_derivative 0 _).symm)
  refine expect_congr rfl fun k _ => ?_
  change gowersNorm 1 (LocalCube.four _ h k) ^ 2 = gowersNorm 1 (LocalCube.four _ h k) ^ 2
  rw [twist_diff hf,gowersNorm_one,gowersNorm_one,← mul_expect,norm_mul,additive_norm,one_mul]

end
end
end Collisions.Zero

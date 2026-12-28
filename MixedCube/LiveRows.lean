module

public import MixedCube.LiftEquations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The minor and common divisor of an unexceptional pair -/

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

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}


def Xcol (z : Row × Row) : Point := (z.1.m,z.2.m)
def Zcol (w : Stage) (z : Row × Row) : Point := (z.1.b w,z.2.b w)
def minor (z : Row × Row) := firstMinor z.1 z.2/z.1.s
def pairTag (w : Stage) (z : Row × Row) : Pattern :=
  ⟨z.1.g,z.1.l,z.1.arm w,z.2.arm w⟩

structure Live (w : Stage) (G R : ℝ) (z : Row × Row) : Prop where
  left : z.1 ∈ part w G R
  right : z.2 ∈ part w G R
  key : z.1.key = z.2.key
  active : useful z.1 z.2

theorem live_iff : z₃ ∈ live w G R ↔ Live w G R z₃ := by
  rw [mem_live,mem_twins]
  exact ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨⟨h.left,h.right,h.key⟩,h.active⟩⟩

namespace Live
variable (h₁ : Live w G R z₃)
include h₁

theorem fst : z₃.1.Valid w := (mem_part.mp h₁.left).1
theorem snd : z₃.2.Valid w := (mem_part.mp h₁.right).1
theorem g_eq : z₃.2.g = z₃.1.g := (key_eq h₁.key.symm).1
theorem s_eq : z₃.2.s = z₃.1.s := (key_eq h₁.key.symm).2.1
theorem t_eq : z₃.2.t = z₃.1.t := (key_eq h₁.key.symm).2.2.1
theorem l_eq : z₃.2.l = z₃.1.l := (key_eq h₁.key.symm).2.2.2
theorem u_eq : z₃.2.u w = z₃.1.u w := Row.same_u h₁.key.symm w
theorem v_eq : z₃.2.v w = z₃.1.v w := Row.same_v h₁.key.symm w

theorem different : z₃.1.p ≠ z₃.2.p := fun he => h₁.active.2.1 (Or.inl he)

theorem cross_left : IsCoprime z₃.1.p z₃.2.r :=
  h₁.fst.prime.coprime_iff_not_dvd.mpr (fun he => h₁.active.2.1 (Or.inr (Or.inl he)))
theorem cross_right : IsCoprime z₃.2.p z₃.1.r :=
  h₁.snd.prime.coprime_iff_not_dvd.mpr (fun he => h₁.active.1 (Or.inr (Or.inl he)))

theorem primes : IsCoprime z₃.1.p z₃.2.p := by
  apply h₁.fst.prime.coprime_iff_not_dvd.mpr
  intro hd
  have hh := h₁.fst.prime.irreducible.dvd_symm h₁.snd.prime.irreducible hd
  exact h₁.different (le_antisymm (Int.le_of_dvd h₁.snd.pp hd) (Int.le_of_dvd h₁.fst.pp hh))

theorem j_snd : z₃.1.l*z₃.2.m = z₃.2.j w*z₃.1.s+z₃.2.r*z₃.1.v w := by
  simpa only [h₁.l_eq,h₁.s_eq,h₁.v_eq] using h₁.snd.j_eq

theorem k_snd : z₃.2.p*z₃.2.y = z₃.2.k w*z₃.1.t+z₃.2.r*z₃.1.u w := by
  simpa only [h₁.t_eq,h₁.u_eq] using h₁.snd.k_eq

theorem line_snd : z₃.1.s*z₃.2.p-z₃.1.t*z₃.1.l = z₃.2.r*z₃.2.n := by
  simpa only [h₁.s_eq,h₁.t_eq,h₁.l_eq] using h₁.snd.line

theorem minor_eq : firstMinor z₃.1 z₃.2 = minor z₃*z₃.1.s ∧
    (pairTag w z₃).minor = z₃.1.l*minor z₃ := by
  have he : z₃.1.l*firstMinor z₃.1 z₃.2 = (pairTag w z₃).minor*z₃.1.s := by
    simp only [firstMinor,pairTag,Pattern.minor,Row.arm]
    linear_combination z₃.2.r*h₁.fst.j_eq - z₃.1.r*h₁.j_snd
  have ha := h₁.fst.sl.dvd_of_dvd_mul_left (show z₃.1.s ∣ z₃.1.l*firstMinor z₃.1 z₃.2
    from by rw [he];exact dvd_mul_left ..)
  have ht : firstMinor z₃.1 z₃.2 = minor z₃*z₃.1.s := (Int.ediv_mul_cancel ha).symm
  rw [ht,← mul_assoc] at he
  exact ⟨ht,mul_right_cancel₀ h₁.fst.sp.ne' he.symm⟩

theorem dne : minor z₃ ≠ 0 :=
  left_ne_zero_of_mul (ne_of_eq_of_ne h₁.minor_eq.1.symm h₁.active.2.2)

theorem independent : det (pairTag w z₃).first (pairTag w z₃).last ≠ 0 := by
  rw [row_det,h₁.minor_eq.2]
  refine mul_ne_zero (mul_ne_zero h₁.fst.lp.ne' h₁.dne) ?_
  simp only [pairTag,Row.arm]
  intro he
  apply h₁.active.1
  right;right
  rw [secondMinor,mul_assoc,mul_assoc,h₁.fst.k_eq,h₁.k_snd]
  linear_combination z₃.1.t*he

end Live

end
end
end Collisions.Bilinear

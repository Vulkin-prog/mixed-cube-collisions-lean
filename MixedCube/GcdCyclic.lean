module

public import MixedCube.GcdPrefix
public import MixedCube.TwoTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The actual cyclic norm after the gcd cutoff and dyadic restriction -/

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

variable {F₀ : ZMod p₀ → ℂ} {d₀ e₀ k₀ : ℕ}

def clean (w : Stage) (F : ℤ → ℂ) (m : ℤ) :=
  if m ∈ dyad w.M ∧ (m.gcd w.a:ℝ) ≤ w.A then F m else 0

theorem clean_control (w : Stage) (hf : ∀ m ∈ dyad w.M, ‖F m‖ ≤ 1) :
    Controlled w (clean w F) := by
  constructor
  · intro m
    unfold clean
    split
    · exact hf m (by tauto)
    simp
  intro m h
  by_contra hn
  exact h (ite_eq_right hn)

theorem clean_cycle [NeZero p₀] (w : Stage) (hf : ∀ m ∈ dyad w.M, F m = F₀ m) :
    cycle p₀ (clean w F) =
      gcdPrefix w ⌊2*w.M⌋₊ F₀ - gcdPrefix w ⌊w.M⌋₊ F₀ := by
  funext z
  have he : (z.val:ℤ) ∈ dyad w.M ↔ w.M < (z.val:ℝ) ∧ (z.val:ℝ) ≤ 2*w.M := by
    rw [mem_dyad,Int.cast_natCast]
  rw [Pi.sub_apply,gcdPrefix,gcdPrefix,cycle,clean]
  by_cases hm : (z.val:ℤ) ∈ dyad w.M
  · rw [hf _ hm,Int.cast_natCast,ZMod.natCast_zmod_val]
    have hn := he.mp hm
    simp only [hm,true_and,false_and,ite_false,sub_zero,Nat.le_floor_iff w.mp.le,Nat.le_floor_iff (by linarith [w.mp] : 0 ≤ 2*w.M),
      hn.2,not_le.mpr hn.1]
  have hi : (z.val:ℝ) ≤ 2*w.M ↔ (z.val:ℝ) ≤ w.M :=
    ⟨fun h => le_of_not_gt fun h' => hm (he.mpr ⟨h',h⟩),
      fun h => by linarith [w.mp]⟩
  simp only [hm,false_and,ite_false,Nat.le_floor_iff w.mp.le,
    Nat.le_floor_iff (by linarith [w.mp] : 0 ≤ 2*w.M),hi,sub_self]

theorem clean_uniform [Fact p₀.Prime] (hf : ∀ m ∈ dyad w.M, F m = F₀ m)
    (hu : ∀ z, ‖F₀ z‖ ≤ 1) (hl : 10*w.M < (p₀:ℝ)) (hh : (p₀:ℝ) ≤ w.x^10*w.M)
    (hg : gowersNorm 3 F₀ ≤ w.x^6/w.L^10) : Uniform w p₀ (clean w F) := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine ⟨clean_control w (fun m h => by rw [hf m h];exact hu _),hl,hh,?_⟩
  have hp : (p₀:ℝ) ≤ w.Y^20 := by
    calc
      _ ≤ w.L*(w.L*w.Y) := hh.trans (mul_le_mul (w.power _ (by decide)) w.m_high w.mp.le w.lp.le)
      _ ≤ w.Y*(w.Y*w.Y) := by gcongr <;> exact w.ly
      _ = w.Y^3 := by ring
      _ ≤ _ := w.ymono (by decide)
  have he := (w.reserve.fee_le hp).trans
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log w.lp w.ly))
      (by norm_num : (0:ℝ) ≤ 1000000)).trans w.log)
  have hx {j : ℕ} (hj : j < p₀) :
      gowersNorm 3 (gcdPrefix w j F₀) ≤ w.x^2*(w.x*(w.x^6/w.L^10)) := by
    refine (gcd_prefix_norm w hj F₀).trans ?_
    have := gowersNorm_nonneg 2 F₀
    gcongr
  rw [clean_cycle w hf]
  have hk := hx ((Nat.floor_lt w.mp.le).mpr (by linarith))
  have hk' := hx ((Nat.floor_lt (by positivity : 0 ≤ 2*w.M)).mpr (by linarith))
  refine (Mass.U_sub _ _ 2).trans ((add_le_add hk' hk).trans ?_)
  rw [← two_mul,show w.x^10/w.L^10 = w.x*(w.x^2*(w.x*(w.x^6/w.L^10))) by ring]
  gcongr
  linarith [w.large]

end
end
end Collisions.Bilinear

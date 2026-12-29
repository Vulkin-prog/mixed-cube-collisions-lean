module

public import MixedCube.SwMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The mixed inverse phase at the common level -/

namespace Collisions.Switch
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g h e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}

def sound (c k w r e l : ℕ) (a : ℤ) (i : ℕ) :=
  ch c (a*i*r*e*((w:ZMod c)*l)⁻¹*(k:ZMod c)⁻¹)

theorem zcancel (x y z : ZMod c) (hu : IsUnit x) :
    z*x⁻¹*(x*y) = z*y := by
  rw [mul_assoc,← mul_assoc x⁻¹,ZMod.inv_mul_of_unit _ hu,one_mul]

namespace Joint
variable (j₁ : Joint e₁ e₂ l₁ l₂)

theorem left_factor (w : ℕ) : j₁.level w = w*l₁*(w*j₁.v*j₁.a*j₁.b) := by
  simp only [level,j₁.lLeft];ring

theorem right_factor (w : ℕ) : j₁.level w = w*l₂*(w*j₁.u*j₁.a*j₁.b) := by
  simp only [level,j₁.lRight];ring

theorem numerator (w r : ℕ) (a : ℤ) (i j : ℕ) :
    a*i*r*e₁*(w*j₁.v*j₁.a*j₁.b:ℤ)-a*j*r*e₂*(w*j₁.u*j₁.a*j₁.b:ℤ) =
      j₁.gap a (i,j)*j₁.width r w := by
  simp only [gap,width,join,Levels.chord,j₁.eLeft,j₁.eRight]
  push_cast;ring

theorem quotient (hp : (j₁.level w).Coprime c)
    (k r : ℕ) (a : ℤ) (i j : ℕ) :
    (a:ZMod c)*i*r*e₁*(w*l₁:ZMod c)⁻¹*(k:ZMod c)⁻¹ -
    (a:ZMod c)*j*r*e₂*(w*l₂:ZMod c)⁻¹*(k:ZMod c)⁻¹ =
    (j₁.gap a (i,j):ZMod c)*(j₁.level w:ZMod c)⁻¹ *
      (j₁.width r w*(k:ZMod c)⁻¹) := by
  have hu := (ZMod.isUnit_iff_coprime ..).mpr hp
  have hl := congrArg (Nat.cast (R:=ZMod c)) (j₁.left_factor w)
  have hr := congrArg (Nat.cast (R:=ZMod c)) (j₁.right_factor w)
  simp only [Nat.cast_mul] at hl hr
  have hf := isUnit_of_mul_isUnit_left (hl ▸ hu : IsUnit ((w*l₁:ZMod c)*(w*j₁.v*j₁.a*j₁.b)))
  have hg := isUnit_of_mul_isUnit_left (hr ▸ hu : IsUnit ((w*l₂:ZMod c)*(w*j₁.u*j₁.a*j₁.b)))
  have he := congrArg (Int.cast (R:=ZMod c)) (j₁.numerator w r a i j)
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sub] at he
  rw [← sub_mul,← mul_assoc]
  congr 1
  apply hu.mul_right_cancel
  rw [sub_mul,mul_right_comm (j₁.gap a (i,j) : ZMod c) _ (j₁.width r w : ZMod c),mul_assoc _ (j₁.level w:ZMod c)⁻¹,
    ZMod.inv_mul_of_unit _ hu,mul_one,← he]
  exact congrArg₂ (· - ·)
    (by rw [hl,zcancel _ _ _ hf]) (by rw [hr,zcancel _ _ _ hg])

theorem tone (hp : (j₁.level w).Coprime c)
    (k r : ℕ) (a : ℤ) (i j : ℕ) :
    sound c k w r e₁ l₁ a i * conj (sound c k w r e₂ l₂ a j) =
      ch c ((j₁.gap a (i,j):ZMod c)*(j₁.level w:ZMod c)⁻¹ *
        (j₁.width r w*(k:ZMod c)⁻¹)) := by
  rw [sound,sound,← ch_sub,j₁.quotient hp]

end Joint

end
end
end Collisions.Switch

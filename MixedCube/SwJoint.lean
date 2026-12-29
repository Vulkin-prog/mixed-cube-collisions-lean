module

public import MixedCube.SwLight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Two independent greatest common divisors in the opened square -/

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

structure Joint (e₁ e₂ l₁ l₂ : ℕ) where
  z : ℕ
  g : ℕ
  a : ℕ
  b : ℕ
  u : ℕ
  v : ℕ
  zp : 0 < z
  gp : 0 < g
  ap : 0 < a
  bp : 0 < b
  up : 0 < u
  vp : 0 < v
  eLeft : e₁ = z*a
  eRight : e₂ = z*b
  lLeft : l₁ = g*u
  lRight : l₂ = g*v
  ab : a.Coprime b
  uv : u.Coprime v

def link (he : 0 < e₁) (hf : 0 < e₂) (hi : 0 < l₁) (hj : 0 < l₂) : Joint e₁ e₂ l₁ l₂ where
  z := e₁.gcd e₂
  g := l₁.gcd l₂
  a := e₁/e₁.gcd e₂
  b := e₂/e₁.gcd e₂
  u := l₁/l₁.gcd l₂
  v := l₂/l₁.gcd l₂
  zp := Nat.gcd_pos_of_pos_left _ he
  gp := Nat.gcd_pos_of_pos_left _ hi
  ap := Nat.div_pos (Nat.gcd_le_left _ he) (Nat.gcd_pos_of_pos_left _ he)
  bp := Nat.div_pos (Nat.gcd_le_right _ hf) (Nat.gcd_pos_of_pos_left _ he)
  up := Nat.div_pos (Nat.gcd_le_left _ hi) (Nat.gcd_pos_of_pos_left _ hi)
  vp := Nat.div_pos (Nat.gcd_le_right _ hj) (Nat.gcd_pos_of_pos_left _ hi)
  eLeft := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  eRight := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  lLeft := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  lRight := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  ab := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ he)
  uv := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hi)

namespace Joint
variable (j₁ : Joint e₁ e₂ l₁ l₂)

def join (r : ℕ) := r*j₁.z*j₁.a*j₁.b
def width (r w : ℕ) := j₁.join r*w
def level (w : ℕ) := w^2*j₁.g*j₁.u*j₁.v*j₁.a*j₁.b
def gap (a : ℤ) := Levels.chord j₁.u j₁.v (a*j₁.a) (-a*j₁.b)

theorem lcm (r : ℕ) : j₁.join r = (r*e₁).lcm (r*e₂) := by
  unfold join
  conv_rhs => simp only [j₁.eLeft,j₁.eRight]
  rw [Nat.lcm_mul_left,Nat.lcm_mul_left,j₁.ab.lcm_eq_mul]
  ring

theorem denom (r w : ℕ) : j₁.width r w = (r*e₁*w).lcm (r*e₂*w) := by
  rw [width,lcm,Nat.lcm_mul_right]

theorem one_dvd (r w : ℕ) : r*e₁*w ∣ j₁.width r w := by rw [denom]; exact Nat.dvd_lcm_left ..
theorem two_dvd (r w : ℕ) : r*e₂*w ∣ j₁.width r w := by rw [denom]; exact Nat.dvd_lcm_right ..

theorem join_pos (hr : 0 < r) : 0 < j₁.join r :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr j₁.zp) j₁.ap) j₁.bp

theorem width_pos (hr : 0 < r) (hw : 0 < w) : 0 < j₁.width r w :=
  Nat.mul_pos (j₁.join_pos hr) hw

theorem lift_dvd (w : ℕ) : j₁.u*j₁.v ∣ j₁.level w := by
  unfold level;rw [mul_assoc (w^2*j₁.g)]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _

theorem gcd : l₁.gcd l₂ = j₁.g := by
  conv_lhs => simp only [j₁.lLeft,j₁.lRight]
  rw [Nat.gcd_mul_left,j₁.uv.gcd_eq_one,mul_one]

end Joint

end
end
end Collisions.Switch

module

public import MixedCube.SwFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Representatives of a homogeneous progression by units -/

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

theorem reduce {i j : ℕ} (hd : d ∣ q) (he : (i:ZMod q) = j) :
    (i:ZMod d) = j := by
  simpa only [map_natCast] using congrArg (ZMod.castHom hd (ZMod d)) he

theorem crt {i j : ℕ} (hd : d.Coprime c)
    (hi : (i:ZMod d) = j) (hj : (i:ZMod c) = j) :
    (i:ZMod (d*c)) = j := by
  have hh (n : ℕ) (he : (i:ZMod n) = j) : n ∣ ((i:ℤ)-j).natAbs := by
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [he]
  have h := hd.mul_dvd_of_dvd_of_dvd (hh _ hi) (hh _ hj)
  rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero] using h

def prog (c d t : ℕ) :=
  (range (c*d)).filter fun i : ℕ => i.Coprime c ∧ (i:ZMod d) = c*t

def slot (d t : ℕ) (x : (ZMod c)ˣ) := (c*t+d*x.val.val) % (c*d)

theorem slot_raw [NeZero c] (d t : ℕ) (x : (ZMod c)ˣ) :
    ((slot d t x:ℕ):ZMod (c*d)) = ((c*t+d*x.val.val:ℕ):ZMod (c*d)) :=
  ZMod.natCast_mod ..

theorem slot_c [NeZero c] (d t : ℕ) (x : (ZMod c)ˣ) :
    ((slot d t x:ℕ):ZMod c) = d*x.val := by
  rw [reduce (dvd_mul_right c d) (slot_raw d t x)]
  simp

theorem slot_d [NeZero c] (d t : ℕ) (x : (ZMod c)ˣ) :
    ((slot d t x:ℕ):ZMod d) = c*t := by
  rw [reduce (dvd_mul_left d c) (slot_raw d t x)]
  simp

theorem slot_mem [NeZero c] (hd : 0 < d) (hc : d.Coprime c)
    (t : ℕ) (x : (ZMod c)ˣ) : slot d t x ∈ prog c d t := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos (NeZero.pos _) hd)),?_,
    slot_d d t x⟩
  rw [← ZMod.isUnit_iff_coprime,slot_c]
  exact ((ZMod.isUnit_iff_coprime ..).mpr hc).mul x.isUnit

theorem prog_sum [NeZero c] (hd : 0 < d) (hc : d.Coprime c) (t : ℕ)
    {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ i ∈ prog c d t, f i = ∑ x : (ZMod c)ˣ, f (slot d t x) := by
  symm
  let D := ZMod.unitOfCoprime d hc
  refine sum_bij (fun x _ => slot d t x) (fun x _ => slot_mem hd hc t x) ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ he
    have hh := congrArg (Nat.cast (R:=ZMod c)) he
    rw [slot_c,slot_c] at hh
    exact Units.ext (D.isUnit.mul_left_cancel hh)
  intro k hk
  obtain ⟨hk,hu,he⟩ := mem_filter.mp hk
  let x := D⁻¹*ZMod.unitOfCoprime k hu
  have h₁ : (slot d t x:ZMod c) = k := by
    rw [slot_c]
    change D.val * (D⁻¹*ZMod.unitOfCoprime k hu).val = _
    rw [← Units.val_mul,mul_inv_cancel_left,ZMod.coe_unitOfCoprime]
  have h₂ := crt hc.symm h₁ ((slot_d d t x).trans he.symm)
  exact ⟨x,mem_univ _,(ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp
    (slot_mem hd hc t x)).1)).symm.trans ((congrArg ZMod.val h₂).trans
      (ZMod.val_natCast_of_lt (mem_range.mp hk)))⟩

end
end
end Collisions.Switch

module

public import MixedCube.SwCompat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Exact summation over the homogeneous quotient -/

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
namespace Joint
variable (j₁ : Joint e₁ e₂ l₁ l₂)
theorem core (w c r : ℕ) :
    (j₁.level w).Coprime c ∧ c.Coprime (r*j₁.z) ↔
      c.Coprime (w*r) ∧ c.Coprime e₁ ∧ c.Coprime l₁ ∧ c.Coprime e₂ ∧ c.Coprime l₂ := by
  rw [Nat.coprime_comm]
  simp only [level,j₁.eLeft,j₁.eRight,j₁.lLeft,j₁.lRight,sq,Nat.coprime_mul_iff_right]
  tauto

theorem ok (he : (j₁.level w).Coprime c) (hr : c.Coprime (r*j₁.z)) :
    (j₁.width r w).Coprime c := by
  simp only [level,width,join,sq,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at he hr ⊢
  obtain ⟨hl,hu⟩ := hr
  have := hl.symm
  have ht := hu.symm
  tauto

theorem match_eq (hw : 0 < w) (hr : 0 < r) (hc : (j₁.width r w).Coprime c)
    (b k : ℕ) (o : ℤ) (f : ℂ) :
    (∑ i ∈ j₁.classes b w r o,
        if (k:ZMod (j₁.width r w)) = c*i then f else 0) =
      if Meets b w r e₁ l₁ c k o ∧ Meets b w r e₂ l₂ c k o then f else 0 := by
  let d := j₁.width r w
  have hp := j₁.width_pos hr hw
  have : NeZero d := ⟨hp.ne'⟩
  let a := (c:ZMod d)⁻¹*k
  have hu : IsUnit (c:ZMod d) := (ZMod.isUnit_iff_coprime ..).mpr hc.symm
  have ha : (k:ZMod d) = c*a.val := by
    rw [ZMod.natCast_zmod_val]
    unfold a
    rw [← mul_assoc,ZMod.mul_inv_of_unit _ hu,one_mul]
  have hi (i : ℕ) (hit : i ∈ range d) : (k:ZMod d) = c*i ↔ a.val = i := by
    rw [ha,hu.mul_right_inj,ZMod.natCast_zmod_val]
    exact ⟨fun h => (congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (mem_range.mp hit)),
      fun h => h ▸ (ZMod.natCast_zmod_val a).symm⟩
  have split (p : ℕ) (hp : p ∣ d) : (k:ZMod p) = c*a.val := by
    simpa only [map_natCast,map_mul] using congrArg (ZMod.castHom hp (ZMod p)) ha
  have hn := j₁.one_dvd r w
  have hm := j₁.two_dvd r w
  have he := Meets.rescale (b:=b) (l:=l₁) (o₁:=o) (hc.symm.coprime_dvd_right hn) (split _ hn)
  have he' := Meets.rescale (b:=b) (l:=l₂) (o₁:=o) (hc.symm.coprime_dvd_right hm) (split _ hm)
  rw [he,he',classes,sum_filter,sum_eq_single_of_mem a.val (mem_range.mpr (ZMod.val_lt a))]
  · rw [ite_eq_left ha]
  intro i hi' he''
  rw [ite_eq_right ((hi i hi').not.mpr (Ne.symm he'')),ite_self]

end Joint

end
end
end Collisions.Switch

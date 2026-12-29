module

public import MixedCube.SwJoint
public import MixedCube.ClassSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Compatible homogeneous classes and their multiplicity -/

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

def Meets (b w r e l c k : ℕ) (o : ℤ) :=
  (k:ZMod (r*e*w))*l = c*(b - (o:ZMod (r*e*w))*r*e)

theorem Meets.base (hh : Meets b w r e l c k o₁) :
    (k:ZMod (r*e))*l = c*b := by
  have he := congrArg (ZMod.castHom (dvd_mul_right (r*e) w) (ZMod (r*e))) hh
  simp only [map_mul,map_natCast,map_sub,map_intCast] at he
  rwa [mul_assoc (o₁:ZMod (r*e)),← Nat.cast_mul r e,ZMod.natCast_self,mul_zero,sub_zero] at he

theorem Meets.line (hh : Meets b w r e l 1 k o₁) :
    (k:ZMod r)*l = b := by
  have he := congrArg (ZMod.castHom (dvd_mul_right r e) (ZMod r)) hh.base
  simpa only [map_mul,map_natCast,Nat.cast_one,one_mul] using he

theorem Meets.same (hh : Meets b w r e l 1 k o₁) (hk : Meets b w r e l 1 j o₁)
    (hl : l.Coprime (r*e)) : k ≡ j [MOD r*e] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  exact ((ZMod.isUnit_iff_coprime ..).mpr hl).mul_right_cancel (hh.base.trans hk.base.symm)

theorem Meets.rescale (hc : c.Coprime (r*e*w))
    (hk : (k:ZMod (r*e*w)) = c*j) :
    Meets b w r e l c k o₁ ↔ Meets b w r e l 1 j o₁ := by
  rw [Meets,Meets,hk,Nat.cast_one,one_mul,mul_assoc (c:ZMod (r*e*w))]
  exact ((ZMod.isUnit_iff_coprime ..).mpr hc).mul_right_inj

namespace Joint
variable (j₁ : Joint e₁ e₂ l₁ l₂)

def classes (b w r : ℕ) (o : ℤ) :=
  (range (j₁.width r w)).filter fun k =>
    Meets b w r e₁ l₁ 1 k o ∧ Meets b w r e₂ l₂ 1 k o

theorem diff (hb : b.Coprime r) (hk : k ∈ j₁.classes b w r o₁) : l₁ ≡ l₂ [MOD r] := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hk
  have hu : IsUnit ((k:ZMod r)*l₁) := h₁.line.symm ▸ (ZMod.isUnit_iff_coprime ..).mpr hb
  rw [← ZMod.natCast_eq_natCast_iff]
  exact (isUnit_of_mul_isUnit_left hu).mul_left_cancel (h₁.line.trans h₂.line.symm)

theorem same (hl : l₁.Coprime (r*e₁)) (hm : l₂.Coprime (r*e₂))
    (hk : k ∈ j₁.classes b w r o₁) (hi : i ∈ j₁.classes b w r o₁) :
    (k:ZMod (j₁.join r)) = i := by
  obtain ⟨_,hk₁,hk₂⟩ := mem_filter.mp hk
  obtain ⟨_,hi₁,hi₂⟩ := mem_filter.mp hi
  rw [ZMod.natCast_eq_natCast_iff,lcm,Nat.modEq_iff_dvd,Int.natCast_dvd]
  exact Nat.lcm_dvd (Int.natCast_dvd.mp (hk₁.same hi₁ hl).dvd)
    (Int.natCast_dvd.mp (hk₂.same hi₂ hm).dvd)

theorem classes_card (hr : 0 < r)
    (hl : l₁.Coprime (r*e₁)) (hm : l₂.Coprime (r*e₂)) (b w : ℕ) (o : ℤ) :
    ((j₁.classes b w r o).card:ℝ) ≤ 1+w := by
  let S := j₁.classes b w r o
  rcases S.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [show j₁.classes b w r o = ∅ from h,card_empty,Nat.cast_zero];positivity
  have he : S.filter (fun i : ℕ => (i:ZMod (j₁.join r)) = k) = S :=
    filter_true_of_mem fun _ hi => j₁.same hl hm hi hk
  have ht : Progressions.span S (j₁.width r w:ℝ) := by
    intro i hi j _
    exact (sub_le_self _ (by positivity)).trans (Nat.cast_le.mpr
      (mem_range.mp (mem_filter.mp hi).1).le)
  have hp := j₁.join_pos hr
  have hh := Progressions.count_class hp (by positivity) ht k
  rw [he,width,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)] at hh
  exact hh

end Joint

end
end
end Collisions.Switch

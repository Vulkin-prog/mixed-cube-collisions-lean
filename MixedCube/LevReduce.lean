module

public import MixedCube.LevCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Two quotient moduli that retain the whole unit -/

namespace Collisions.Levels
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)
open Complements.Central (tau)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g e f : ℕ} {a a₁ a₂ k₁ k₂ o o' : ℤ}

variable {x₀ y₀ : (ZMod q)ˣ} {R₀ S₁ : Finset (ZMod q)ˣ}
variable {f₀ : ι → ℕ} {u₀ : ι → ℝ} {a₀ : ι → ℂ}
variable {b₁ b₂ : ℤ} {I₁ I₂ : Finset ℕ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ}

theorem reduce_rep [NeZero q] [NeZero n] (hd : n ∣ q) (x : (ZMod q)ˣ) :
    (rep x:ZMod n) = rep (ZMod.unitsMap hd x) := by
  rw [rep,rep,ZMod.natCast_zmod_val,ZMod.unitsMap_val]
  exact ((map_natCast (ZMod.castHom hd (ZMod n)) x.val.val).symm.trans
    (by rw [ZMod.natCast_zmod_val];rfl))

theorem reduce_dvd [NeZero q] [NeZero n] (hd : n ∣ q)
    (he : ZMod.unitsMap hd x₀ = ZMod.unitsMap hd y₀) :
    (n:ℤ) ∣ (rep x₀:ℤ) - rep y₀ := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rw [reduce_rep hd,reduce_rep hd y₀,he,sub_self]

theorem reduce_inj [NeZero q] [NeZero n] [NeZero m] (hn : n ∣ q) (hm : m ∣ q)
    (he : n.lcm m = q) :
    Function.Injective (fun x => (ZMod.unitsMap hn x,ZMod.unitsMap hm x)) := by
  intro x y h
  have hd := Nat.lcm_dvd (Int.natCast_dvd.mp (reduce_dvd hn (congrArg Prod.fst h)))
    (Int.natCast_dvd.mp (reduce_dvd hm (congrArg Prod.snd h)))
  rw [he,← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast,rep,rep,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hd
  exact Units.ext (sub_eq_zero.mp hd)

theorem reduce_sum [NeZero q] [NeZero n] [NeZero m] (hn : n ∣ q) (hm : m ∣ q)
    (he : n.lcm m = q) {f : (ZMod n)ˣ → ℝ} {g : (ZMod m)ˣ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) :
    (∑ x : (ZMod q)ˣ, f (ZMod.unitsMap hn x) * g (ZMod.unitsMap hm x)) ≤
      (∑ i, f i) * (∑ j, g j) := by
  let L (x : (ZMod q)ˣ) := (ZMod.unitsMap hn x,ZMod.unitsMap hm x)
  let F (p : (ZMod n)ˣ × (ZMod m)ˣ) := f p.1*g p.2
  rw [sum_mul_sum,← sum_product']
  change ∑ x, F (L x) ≤ ∑ p ∈ univ ×ˢ univ, F p
  rw [← sum_image (reduce_inj hn hm he).injOn]
  exact sum_le_sum_of_subset_of_nonneg (by simp) fun p _ _ => mul_nonneg (hf _) (hg _)

theorem reduce_turn [NeZero q] [NeZero n] (hd : n ∣ q) (a k : ℤ)
    (d i : ℕ) (x : (ZMod q)ˣ) :
    phase (i*turn n d a k (rep x)) = phase (i*turn n d a k (rep (ZMod.unitsMap hd x))) := by
  have h := FreeNumerator.e_eq_of_mod (u:=a*(rep x:ℤ)) (v:=a*(rep (ZMod.unitsMap hd x):ℤ))
    (NeZero.pos n) (by simp only [Int.cast_mul,Int.cast_natCast,reduce_rep hd x])
  simp only [FreeNumerator.e,Int.cast_mul,Int.cast_natCast] at h
  rw [phase_nat_mul,phase_nat_mul,turn,turn,phase_add,phase_add,h]

end
end
end Collisions.Levels

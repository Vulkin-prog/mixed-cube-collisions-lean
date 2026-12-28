module

public import MixedCube.ModeTable
public import KloostermanComplements.ContentSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Factoring an integral character through a primitive row -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e : ℕ} {u v w l α β γ : Point} {D₀ : ℤ}


theorem strip_row (β : Point) :
    ∃ γ : Point, primitive γ ∧ (content β:ℤ) • γ = β := by
  by_cases h : β = 0
  · subst β
    exact ⟨(1,0),⟨1,0,by simp⟩,by simp [content]⟩
  obtain ⟨γ,hγ⟩ := divides_split (dvd_refl (content β))
  refine ⟨γ,primitive_iff_content.mpr ?_,hγ⟩
  apply Nat.eq_of_mul_eq_mul_left (content_pos h)
  rw [← content_multiple,hγ,mul_one]

structure PrimitiveAxis (m : ℕ) (β : Point) where
  row : Point
  prim : primitive row
  d : ℕ
  hd : 0 < d
  le : d ≤ m
  g : ℕ
  hg : 0 < g
  k : ℕ
  gcd : Nat.Coprime d k
  scale : m = g*d
  form : β = ((g:ℤ)*k) • row

variable [NeZero m]

def reduceAxis (m : ℕ) [NeZero m] (β : Point) : PrimitiveAxis m β :=
  let v := (strip_row β).choose
  let c := content β
  let g := m.gcd c
  have hm := NeZero.pos m
  have hg := Nat.gcd_pos_of_pos_left c hm
  ⟨v,(strip_row β).choose_spec.1,m/g,Nat.div_gcd_pos_of_pos_left _ hm,
    Nat.div_le_self _ _,g,hg,c/g,Nat.coprime_div_gcd_div_gcd hg,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left m c)).symm,
    by rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right m c)]
       exact (strip_row β).choose_spec.2.symm⟩

theorem divisor_drop (hd : 0 < d) {a : ℤ} :
    (d:ℤ) ∣ b*a ↔ (↑(d/d.gcd b.natAbs):ℤ) ∣ a := by
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natCast_dvd]
  let r := b.natAbs
  have hg := Nat.gcd_pos_of_pos_left r hd
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have he : d ∣ r*a.natAbs ↔ (d/d.gcd r) ∣ (r/d.gcd r)*a.natAbs := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg,← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d r),Nat.mul_div_cancel' (Nat.gcd_dvd_right d r)]
  exact he.trans ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

omit [NeZero m] in
theorem PrimitiveAxis.test (B : PrimitiveAxis m β) (x : Point) :
    ((dot β x:ℤ):ZMod m) = 0 ↔ ((dot B.row x:ℤ):ZMod B.d) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he : dot β x = B.g * (B.k * dot B.row x : ℤ) := by
    calc
      _ = dot (((B.g:ℤ)*B.k) • B.row) x := congrArg (fun z => dot z x) B.form
      _ = _ := by rw [dot_scale_row,mul_assoc]
  have hg : (B.g:ℤ) ≠ 0 := by have := B.hg;positivity
  have hh : (m:ℤ) = B.g * (B.d:ℤ) := by exact_mod_cast B.scale
  rw [he,hh,mul_dvd_mul_iff_left hg,divisor_drop B.hd,Int.natAbs_natCast,
    B.gcd.gcd_eq_one,Nat.div_one]

instance (B : PrimitiveAxis m β) : NeZero B.d := ⟨B.hd.ne'⟩

theorem PrimitiveAxis.phase (B : PrimitiveAxis m β) (y : Point) :
    ZMod.stdAddChar ((dot β y:ℤ):ZMod m) =
      ZMod.stdAddChar ((B.k:ZMod B.d)*dot (red B.d B.row) (red B.d y)) := by
  have he : dot β y = B.g * (B.k * dot B.row y : ℤ) := by
    calc
      _ = dot (((B.g:ℤ)*B.k) • B.row) y := congrArg (fun z => dot z y) B.form
      _ = _ := by rw [dot_scale_row,mul_assoc]
  have hg : (B.g:ℝ) ≠ 0 := by have := B.hg;positivity
  have hh : (m:ℝ) = B.g * (B.d:ℝ) := by exact_mod_cast B.scale
  rw [red_dot,← Int.cast_natCast,← Int.cast_mul,additive_iff_char,additive_iff_char,he]
  push_cast
  rw [hh,mul_div_mul_left _ _ hg]

end
end
end Collisions.Zero

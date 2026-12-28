module

public import MixedCube.SecondConclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The content bound follows from a single nonvanishing coefficient -/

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


theorem gcd_factor (hd : c ∣ a*d) : c ∣ (c.gcd a:ℤ)*d := by
  rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm a]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (dvd_mul_of_dvd_left hd _)

def height (w : Stage) (z : Row × Row) := Columns.content (Zcol w z)
def admitted (w : Stage) (G R : ℝ) :=
  (live w G R).filter fun z => (height w z:ℝ) ≤ w.A*|(minor z:ℝ)|

theorem mem_admitted : z₃ ∈ admitted w G R ↔ Live w G R z₃ ∧
    (height w z₃:ℝ) ≤ w.A*|(minor z₃:ℝ)| := by
  rw [admitted,mem_filter,live_iff]

namespace Live
variable (h₁ : Live w G R z₃)
include h₁

theorem cpos : 0 < height w z₃ := by
  by_contra! h
  have hd : (height w z₃:ℤ) ∣ z₃.1.b w := Int.gcd_dvd_left _ _
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_dvd_iff] at hd
  exact h₁.fst.bp.ne' hd

theorem cdiv : (height w z₃:ℤ) ∣ w.a*minor z₃ := by
  rw [← h₁.determinant,det]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _)

theorem included (hf : Controlled w F) (hn : F z₃.1.m ≠ 0) : z₃ ∈ admitted w G R := by
  let c := (height w z₃:ℤ)
  have he := (h₁.fst.htest (le_refl _) (Int.gcd_dvd_right c w.a)
    (dvd_trans (Int.gcd_dvd_left c w.a) (Int.gcd_dvd_left _ _))).2
  rw [Int.natAbs_natCast] at he
  have ht := (Nat.cast_le (α := ℝ)).mpr he |>.trans (hf.2 _ hn).2
  have hp := h₁.cpos
  have hq : 0 < c.gcd w.a := by
    have := Int.gcd_dvd_left c w.a
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_dvd_iff] at this
    exact (by unfold c;positivity : 0 < c).ne' this
  refine mem_admitted.mpr ⟨h₁,?_⟩
  have hh := step_bound (gcd_factor h₁.cdiv) (mul_ne_zero
    (by positivity : (c.gcd w.a:ℤ) ≠ 0) h₁.dne)
  rw [Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),
    Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right ht (abs_nonneg _))

end Live

theorem admitted_bound (h₀ : Band w G R J) (hz : z₃ ∈ admitted w G R) :
    (height w z₃:ℝ) ≤ w.L^2 := by
  obtain ⟨hi,hc⟩ := mem_admitted.mp hz
  refine hc.trans ((mul_le_mul_of_nonneg_left (hi.d_size h₀) w.ap.le).trans ?_)
  convert h₀.minor_safe (by decide : 1 ≤ 90000) using 1
  ring

theorem restrict_sum (hf : Controlled w F) (G R : ℝ) :
    ∑ z ∈ live w G R, doubled (Row.value F) z =
    ∑ z ∈ admitted w G R, doubled (Row.value F) z := by
  symm
  apply sum_subset (filter_subset _ _)
  intro z hz hn
  have he := not_not.mp (mt ((live_iff.mp hz).included hf) hn)
  simp [doubled,Row.value,he]

end
end
end Collisions.Bilinear

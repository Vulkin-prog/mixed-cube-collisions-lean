module

public import MixedCube.LinearFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Clearing the denominators in both full-modulus lifts -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column Determinant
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

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}

variable {θ θ₁ θ₂ : Packet} {σ₀ σ₁ : (Bool × Bool) × (Bool × Bool)} {x y : Point}
    {B₁ B₂ : Finset (Point × Point)}

variable {φ φ₁ φ₂ : (ℕ × ℕ) × (ℕ × ℕ)} {f₁ f₂ : ℕ × ℕ}
    {d₁ d₂ d₃ d₄ : ℕ}

variable {M₀ : ℕ} {S₀ T₀ : Point → Point → Prop} {W₀ : Point → Point → ℂ}
  {α β : Point} {a₁ a₂ a₃ a₄ : ℤ}


def liftingAt (p : Pattern) (h : Arm) (j : ℤ) (Z X : Point) :=
  (det p.offsets X*h.p-det p.offsets Z)*h.r+j*diffAt p h Z X

def lifted (p : Pattern) (d : ℤ) (h : Arm) (Z X : Point) :=
  d*h.r*(p.g*p.ell) ∣ liftingAt p h h.j Z X ∧
  d*h.r*(p.g*h.p) ∣ liftingAt p h h.k Z X

def avoided (p : Pattern) (d q : ℤ) (Z X : Point) :=
  ¬ d*q ∣ p.cross X ∧ ¬ p.minor*q ∣ p.cross Z

def included (p : Pattern) (d : ℤ) (f : ℕ × ℕ) (Z X : Point) :=
  d*f.1 ∣ p.cross X ∧ p.minor*f.2 ∣ p.cross Z

def congruences (p : Pattern) (d : ℤ) (f : ℕ × ℕ) (Z X : Point) :=
  Integral p d Z X ∧ included p d f Z X ∧ avoided p d p.ell Z X ∧
  avoided p d p.left.p Z X ∧ avoided p d p.right.p Z X ∧
  lifted p d p.left Z X ∧ lifted p d p.right Z X

namespace seen
variable (h₁ : seen w G R d π₁) (hr : Reads π₁ d Z X v₄)
include h₁ hr

theorem lifting_at (hn : diffAt π₁ v₁ Z X = d*v₁.r*n) (j : ℤ) :
    liftingAt π₁ v₁ j Z X = d*v₁.r*lifting π₁.ell v₁.p v₄.u v₄.v j n := by
  rw [liftingAt,hr.vEq,hr.u,h₁.factor,hn,lifting];ring

theorem lifted_iff (hn : diffAt π₁ v₁ Z X = d*v₁.r*n) (hh : v₁.r ≠ 0) :
    lifted π₁ d v₁ Z X ↔ lifts π₁.g π₁.ell v₁ v₄ n := by
  have he := mul_ne_zero h₁.dne hh
  rw [lifted,h₁.lifting_at hr hn,h₁.lifting_at hr hn,
    mul_dvd_mul_iff_left he,mul_dvd_mul_iff_left he];rfl

theorem avoided_iff (q : ℤ) : avoided π₁ d q Z X ↔ passes q v₄ := by
  rw [avoided,hr.s,hr.t,mul_dvd_mul_iff_left h₁.dne,mul_dvd_mul_iff_left h₁.den];rfl

theorem included_iff (f : ℕ × ℕ) : included π₁ d f Z X ↔ divides₂ f v₄ := by
  rw [included,hr.s,hr.t,mul_dvd_mul_iff_left h₁.dne,mul_dvd_mul_iff_left h₁.den];rfl

omit hr in
theorem congruence_iff (f : ℕ × ℕ) (Z X : Point) : congruences π₁ d f Z X ↔
    Integral π₁ d Z X ∧ Arithmetic π₁ (readout π₁ d Z X) ∧ divides₂ f (readout π₁ d Z X) := by
  have hp : π₁.left.r ≠ 0 ∧ π₁.right.r ≠ 0 := by
    obtain ⟨_,hz,_,rfl⟩ := h₁
    exact ⟨hz.fst.rn,hz.snd.rn⟩
  apply and_congr_right
  intro hi
  have hh := hi.reads
  rw [h₁.included_iff hh,h₁.avoided_iff hh,h₁.avoided_iff hh,h₁.avoided_iff hh,
    h₁.lifted_iff hh hh.n hp.1,h₁.lifted_iff hh hh.n' hp.2]
  exact ⟨fun ⟨a,b,c,d,e,g⟩ => ⟨⟨b,c,d,e,g⟩,a⟩,fun ⟨h,a⟩ =>
    ⟨a,h.middle,h.left,h.right,h.lift,h.lift'⟩⟩

end seen

end
end
end Collisions.Bilinear

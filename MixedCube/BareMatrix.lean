module

public import MixedCube.DominantDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # A single pattern determines the matrix without the large coprimality tests -/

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

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}

variable {θ θ₁ θ₂ : Packet} {σ₀ σ₁ : (Bool × Bool) × (Bool × Bool)} {x y : Point}
    {B₁ B₂ : Finset (Point × Point)}

variable {φ φ₁ φ₂ : (ℕ × ℕ) × (ℕ × ℕ)} {f₁ f₂ : ℕ × ℕ}
    {d₁ d₂ d₃ d₄ : ℕ}


def reading (θ : Packet) (p : Pattern) (z : Point × Point) :=
  readout p θ.d (θ.Z₀ z.1) z.2

structure Bare (w : Stage) (θ : Packet) (p : Pattern) (η : Bool × Bool) (z : Point × Point) :
    Prop where
  read : Reads p θ.d (θ.Z₀ z.1) z.2 (reading θ p z)
  eq : det z.2 (θ.Z₀ z.1) = w.a*θ.d
  bounds : Windows w p η (θ.Z₀ z.1) z.2 (reading θ p z)

theorem Packet.Raw.first (h : Packet.Raw w θ x X) (h₃ : Present w G R θ) :
    Bare w θ θ.tags.1 θ.signs.1 (x,X) := ⟨h.in₁.reads,h₃.det_iff.mp h.det_eq,h.win₁⟩
theorem Packet.Raw.second (h : Packet.Raw w θ x X) (h₃ : Present w G R θ) :
    Bare w θ θ.tags.2 θ.signs.2 (x,X) := ⟨h.in₂.reads,h₃.det_iff.mp h.det_eq,h.win₂⟩

namespace Bare
variable (h₅ : Bare w θ π₁ η₁ z₉) (hp : seen w G R θ.d π₁)
include h₅ hp

theorem bez :
    (reading θ π₁ z₉).s*(reading θ π₁ z₉).u-(reading θ π₁ z₉).t*(reading θ π₁ z₉).v =
      w.a := hp.bezout h₅.read h₅.eq

omit h₅ in
theorem main_bound (h : π₁.g*m ∈ dyad w.Q) : 0 < m ∧ (m:ℝ) ≤ 2*w.Q := by
  have ha := pos_of_mul_pos_right (pos_dyad h) hp.gp.le
  refine ⟨ha,(le_mul_of_one_le_left (by exact_mod_cast ha.le : 0 ≤ (m:ℝ))
    (show (1:ℝ) ≤ π₁.g by exact_mod_cast hp.gp)).trans ?_⟩
  rw [← Int.cast_mul];exact (mem_dyad.mp h).2

theorem s_size : 0 < (reading θ π₁ z₉).s ∧ ((reading θ π₁ z₉).s:ℝ) ≤ 2*w.Q :=
  main_bound hp h₅.bounds.q

theorem t_size : 0 < (reading θ π₁ z₉).t ∧ ((reading θ π₁ z₉).t:ℝ) ≤ 2*w.Q :=
  main_bound hp h₅.bounds.q'

theorem unique (hc : 0 < θ.c) (h₆ : Bare w θ π₁ η₁ z₁₀)
    (hs : (reading θ π₁ z₉).s = (reading θ π₁ z₁₀).s)
    (ht : (reading θ π₁ z₉).t = (reading θ π₁ z₁₀).t)
    (hu : (reading θ π₁ z₉).u = (reading θ π₁ z₁₀).u) : z₉ = z₁₀ := by
  have hv : (reading θ π₁ z₉).v = (reading θ π₁ z₁₀).v := by
    have hh := h₅.bez hp
    rw [hs,ht,hu] at hh
    exact mul_left_cancel₀ (h₆.t_size hp).1.ne' (by linarith [h₆.bez hp])
  have ha := hp.inverse_X h₅.read
  have hb := hp.inverse_Z h₅.read
  rw [hs,hv] at ha
  rw [ht,hu] at hb
  obtain ⟨hx,hy⟩ := hp.inverse_X h₆.read
  obtain ⟨hx',hy'⟩ := hp.inverse_Z h₆.read
  have hn : (θ.c:ℤ) ≠ 0 := by positivity
  exact Prod.ext (Prod.ext (mul_left_cancel₀ hn (hb.1.trans hx'.symm))
    (mul_left_cancel₀ hn (hb.2.trans hy'.symm))) (Prod.ext
      (mul_left_cancel₀ hp.lp.ne' (ha.1.trans hx.symm))
      (mul_left_cancel₀ hp.lp.ne' (ha.2.trans hy.symm)))

end Bare

end
end
end Collisions.Bilinear

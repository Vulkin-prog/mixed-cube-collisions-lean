module

public import MixedCube.PacketSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The matrix sum before removing the four large coprimality tests -/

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


namespace Packet

structure Raw (w : Stage) (θ : Packet) (x X : Point) : Prop where
  prim : primitive x
  det_eq : det x X = θ.target w
  in₁ : Integral θ.tags.1 θ.d (θ.Z₀ x) X
  in₂ : Integral θ.tags.2 θ.d (θ.Z₀ x) X
  ar₁ : Arithmetic θ.tags.1 (θ.one x X)
  ar₂ : Arithmetic θ.tags.2 (θ.two x X)
  win₁ : Windows w θ.tags.1 θ.signs.1 (θ.Z₀ x) X (θ.one x X)
  win₂ : Windows w θ.tags.2 θ.signs.2 (θ.Z₀ x) X (θ.two x X)
  y₁ : supportedY w (θ.one x X)
  y₂ : supportedY w (θ.two x X)

def arena (w : Stage) (θ : Packet) :=
  (square (w.Y^2) ×ˢ square (w.Y^2)).filter fun z => Raw w θ z.1 z.2
def proper (w : Stage) (θ : Packet) (z : Point × Point) :=
  copair w.a (θ.one z.1 z.2) ∧ copair w.a (θ.two z.1 z.2)
def points (w : Stage) (θ : Packet) :=
  (arena w θ).filter (proper w θ)

def eval (F : ℤ → ℂ) (v : Values) := conj (F v.y.1)*F v.y.2
def weight (θ : Packet) (F : ℤ → ℂ) (z : Point × Point) :=
  eval F (θ.one z.1 z.2) * conj (eval F (θ.two z.1 z.2))

theorem weight_le (hf : Controlled w F) (θ : Packet) (z : Point × Point) :
    ‖θ.weight F z‖ ≤ 1 := by
  have he (v : Values) : ‖eval F v‖ ≤ 1 := by
    rw [eval,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.1 _)).trans (hf.1 _)
  rw [weight,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (he _)).trans (he _)

end Packet

namespace Present
variable (h₃ : Present w G R θ)
include h₃

theorem mem_arena : z₉ ∈ Packet.arena w θ ↔ Packet.Raw w θ z₉.1 z₉.2 := by
  rw [Packet.arena,mem_filter]
  exact ⟨And.right,fun h => ⟨h.win₁.small h₃.cp,h⟩⟩

theorem mem_points : z₉ ∈ Packet.points w θ ↔ Packet.Solution w θ z₉.1 z₉.2 := by
  rw [Packet.points,mem_filter,h₃.mem_arena]
  constructor
  · rintro ⟨h,ha,hb⟩
    have hd := h₃.det_iff.mp h.det_eq
    exact ⟨h.prim,⟨h.in₁.reads,hd,h.ar₁,h.win₁,ha,h.y₁⟩,
      ⟨h.in₂.reads,hd,h.ar₂,h.win₂,hb,h.y₂⟩⟩
  intro h
  exact ⟨⟨h.prim,h₃.det_iff.mpr h.left.det_eq,h.left.read.integral,h.right.read.integral,
    h.left.arith,h.right.arith,h.left.window,h.right.window,h.left.support,h.right.support⟩,
    h.left.cop,h.right.cop⟩

theorem bundle_sum (F : ℤ → ℂ) :
    ∑ i ∈ bundle w G R θ, cost F i =
      Complex.ofReal |(θ.d:ℝ)| * ∑ z ∈ Packet.points w θ, θ.weight F z := by
  rw [mul_sum]
  symm
  refine sum_bij (fun i _ => θ.restoreFour i) (fun i hi =>
    fixed_iff.mpr ((h₃.mem_points.mp hi).fixed h₃)) ?_ ?_ ?_
  · intro i hi j hj he
    exact (h₃.mem_points.mp hi).injective h₃ (h₃.mem_points.mp hj) he
  · intro i hi
    obtain ⟨x,hx,he⟩ := (fixed_iff.mp hi).has_frame
    exact ⟨(x,Xcol i.1),h₃.mem_points.mpr hx,he⟩
  intro i hi
  rw [cost,((h₃.mem_points.mp hi).fixed h₃).d]
  rfl

end Present

end
end
end Collisions.Bilinear

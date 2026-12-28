module

public import MixedCube.InverseRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Fixing the minor, content, orientations and both parameter patterns -/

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


structure Packet where
  d : ℤ
  c : ℕ
  signs : (Bool × Bool) × (Bool × Bool)
  tags : Pattern × Pattern
  deriving DecidableEq

variable {θ θ₁ θ₂ : Packet} {σ₀ σ₁ : (Bool × Bool) × (Bool × Bool)} {x y : Point}
    {B₁ B₂ : Finset (Point × Point)}


def packet (w : Stage) (z : Four) : Packet :=
  ⟨minor z.1,height w z.1,(bearing w z.1,bearing w z.2),(pairTag w z.1,pairTag w z.2)⟩

def bundle (w : Stage) (G R : ℝ) (θ : Packet) :=
  (fresh w G R).filter fun z => packet w z = θ

theorem mem_bundle : z₆ ∈ bundle w G R θ ↔ z₆ ∈ fresh w G R ∧ packet w z₆ = θ :=
  mem_filter

def Present (w : Stage) (G R : ℝ) (θ : Packet) := (bundle w G R θ).Nonempty

theorem packet_present (hz : z₆ ∈ fresh w G R) : Present w G R (packet w z₆) :=
  ⟨z₆,mem_bundle.mpr ⟨hz,rfl⟩⟩

structure Fixed (w : Stage) (G R : ℝ) (θ : Packet) (z : Four) : Prop where
  firstMem : z.1 ∈ admitted w G R
  lastMem : z.2 ∈ admitted w G R
  X : Xcol z.1 = Xcol z.2
  Z : Zcol w z.1 = Zcol w z.2
  d : minor z.1 = θ.d
  d' : minor z.2 = θ.d
  c : height w z.1 = θ.c
  s : bearing w z.1 = θ.signs.1
  t : bearing w z.2 = θ.signs.2
  tag : pairTag w z.1 = θ.tags.1
  tag' : pairTag w z.2 = θ.tags.2
  distinct : ¬repeats θ.tags.1 θ.tags.2

theorem fixed_iff : z₆ ∈ bundle w G R θ ↔ Fixed w G R θ z₆ := by
  rw [mem_bundle,mem_fresh,mem_third]
  constructor
  · rintro ⟨⟨⟨ha,hb,hc⟩,hd⟩,rfl⟩
    obtain ⟨hx,hz,he⟩ := Code.mk.inj hc
    exact ⟨ha,hb,hx,hz,rfl,he.symm,rfl,rfl,rfl,rfl,rfl,hd⟩
  intro hi
  refine ⟨⟨⟨hi.firstMem,hi.lastMem,Code.mk.injEq .. |>.mpr ⟨hi.X,hi.Z,hi.d.trans hi.d'.symm⟩⟩,
    by rw [hi.tag,hi.tag'];exact hi.distinct⟩,?_⟩
  exact Packet.mk.injEq .. |>.mpr ⟨hi.d,hi.c,Prod.ext hi.s hi.t,Prod.ext hi.tag hi.tag'⟩

theorem Fixed.left (hi : Fixed w G R θ z₆) : Live w G R z₆.1 :=
  (mem_admitted.mp hi.firstMem).1
theorem Fixed.right (hi : Fixed w G R θ z₆) : Live w G R z₆.2 :=
  (mem_admitted.mp hi.lastMem).1

def Packet.target (w : Stage) (θ : Packet) := -(w.a*θ.d)/(θ.c:ℤ)

namespace Present
variable (h₃ : Present w G R θ)
include h₃

theorem witness : ∃ z, Fixed w G R θ z := by
  obtain ⟨z,hz⟩ := h₃;exact ⟨_,fixed_iff.mp hz⟩

theorem left : seen w G R θ.d θ.tags.1 := by
  obtain ⟨z,hz⟩ := h₃.witness;exact ⟨_,hz.left,hz.d,hz.tag⟩
theorem right : seen w G R θ.d θ.tags.2 := by
  obtain ⟨z,hz⟩ := h₃.witness;exact ⟨_,hz.right,hz.d',hz.tag'⟩
theorem distinct : ¬repeats θ.tags.1 θ.tags.2 := by
  obtain ⟨_,hz⟩ := h₃.witness;exact hz.distinct
theorem dne : θ.d ≠ 0 := h₃.left.dne
theorem cp : 0 < θ.c := by
  obtain ⟨_,hz⟩ := h₃.witness;rw [← hz.c];exact hz.left.cpos
theorem div : (θ.c:ℤ) ∣ w.a*θ.d := by
  obtain ⟨_,hz⟩ := h₃.witness;rw [← hz.c,← hz.d];exact hz.left.cdiv
theorem content : (θ.c:ℝ) ≤ w.A*|(θ.d:ℝ)| := by
  obtain ⟨_,hz⟩ := h₃.witness;rw [← hz.c,← hz.d];exact (mem_admitted.mp hz.firstMem).2
theorem short (h₀ : Band w G R J) : (θ.c:ℝ) ≤ w.L^2 := by
  obtain ⟨_,hz⟩ := h₃.witness;rw [← hz.c];exact admitted_bound h₀ hz.firstMem
theorem d_size (h₀ : Band w G R J) : |(θ.d:ℝ)| ≤ w.x*R*J/w.L := by
  obtain ⟨_,hz⟩ := h₃.witness;rw [← hz.d];exact hz.left.d_size h₀
theorem d_upper (h₀ : Band w G R J) : |(θ.d:ℝ)| ≤ w.x^3*w.L*w.S^2 := by
  obtain ⟨_,hz⟩ := h₃.witness;rw [← hz.d];exact h₀.upper_minor hz.left
theorem D_mul : (θ.c:ℤ)*θ.target w = -(w.a*θ.d) :=
  Int.mul_ediv_cancel' (dvd_neg.mpr h₃.div)
theorem D_ne : θ.target w ≠ 0 :=
  right_ne_zero_of_mul (ne_of_eq_of_ne h₃.D_mul (neg_ne_zero.mpr (mul_ne_zero w.ne h₃.dne)))

end Present

end
end
end Collisions.Bilinear

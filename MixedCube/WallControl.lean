module

public import MixedCube.PacketScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Confinement after a common shift of the thresholds -/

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

variable {v₀ : (ZMod M₀)ˣ} {τ : Residue M₀} {E₀ : Finset (Residue M₀)}

variable {Q₁ Q₂ : Quad p₀} {i i₁₀ : Fin 4} {e₁₀ : Equiv.Perm (Fin 4)}

variable {Γ Γ₁ Γ₂ : Finset Gate} {gate₀ : Gate} {F₂₀ : Tube}
  {P₁ P₂ P₃ : Point → Point → Prop} {b₅ b₆ b₇ : ℕ}


theorem shifted_b (h : ∀ b ∈ bPair w A, b.gap d x u < (i₀:ℝ)) (hi : i₀ < levels w) :
    w.L*w.M/8 ≤ ((dot A x:ℤ):ℝ) ∧ |((dot A x:ℤ):ℝ)| ≤ 1024*w.L*w.M := by
  have ha := h (ceilingGate (-A) 0 (-(w.L*w.M/4))) (mem_insert_self ..)
  have hb := h (ceilingGate A 0 (512*w.L*w.M)) (mem_insert_of_mem (mem_singleton_self _))
  simp only [Gate.gap,ceilingGate,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,zero_mul,add_zero,
    Int.cast_add,Int.cast_one,flip_dot,Int.cast_neg] at ha hb
  have ht := (Nat.cast_le (α := ℝ)).mpr (show i₀+1 ≤ levels w from hi)
  rw [Nat.cast_add,Nat.cast_one] at ht
  have he := mul_le_mul_of_nonneg_right w.lone w.mp.le
  have hc := Int.floor_le (-(w.L*w.M/4))
  have hd := Int.floor_le (512*w.L*w.M)
  rw [abs_le]
  refine ⟨?_,?_,?_⟩ <;> linarith [w.levels_bound,w.mp]

theorem shifted_x (h : ∀ b ∈ xPair w (1,0), b.gap d x u < (i₀:ℝ)) (hi : i₀ < levels w) :
    |(u:ℝ)| ≤ 4*w.M := by
  have ha := h (floorGate 0 (1,0) w.M) (mem_insert_self ..)
  have hb := h (ceilingGate 0 (1,0) (2*w.M)) (mem_insert_of_mem (mem_singleton_self _))
  simp [Gate.gap,ceilingGate,floorGate,dot] at ha hb
  have ht := (Nat.cast_le (α := ℝ)).mpr (show i₀+1 ≤ levels w from hi)
  rw [Nat.cast_add,Nat.cast_one] at ht
  rw [abs_le]
  constructor <;> linarith [w.levels_bound,w.mone,Int.lt_floor_add_one w.M,Int.floor_le (2*w.M)]

theorem Encloses.confines (h₂ : Encloses w θ Γ) (h₃ : Present w G R θ)
    (x : Point) (u : ℤ) (i : Fin (levels w)) (h : check Γ (θ.target w) i x u) :
    innerSize w θ ≤ (x.1:ℝ) ∧ size x ≤ outerSize w θ ∧ |(u:ℝ)| ≤ 4*w.M := by
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  have ha := shifted_b (A := ((θ.c:ℤ),0)) (fun b hb =>
    h.2 b (h₂.subset (mem_union_left _ (mem_union_left _ hb)))) i.isLt
  have hb := shifted_b (A := (0,(θ.c:ℤ))) (fun b hb =>
    h.2 b (h₂.subset (mem_union_left _ (mem_union_right _ hb)))) i.isLt
  have he := shifted_x (fun b hb =>
    h.2 b (h₂.subset (mem_union_right _ (mem_union_left _ hb)))) i.isLt
  simp [dot,abs_mul] at ha hb
  unfold innerSize size outerSize
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,max_le ?_ ?_,he⟩
  · linarith
  · rw [le_div_iff₀ hc,mul_comm];exact ha.2
  rw [le_div_iff₀ hc,mul_comm];exact hb.2

end
end
end Collisions.Bilinear

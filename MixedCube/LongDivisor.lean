module

public import MixedCube.BareCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # All four long-divisor errors without coprimality -/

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


def brief (w : Stage) (f : ℕ × ℕ) :=
  (f.1:ℝ) ≤ w.L^20 ∧ (f.2:ℝ) ≤ w.L^20

theorem long_pair (hp : seen w G R θ.d π₁) (hc : 0 < θ.c)
    (hi : ∀ i ∈ B₁, Bare w θ π₁ η₁ i)
    (hd : ∀ i ∈ B₁, divides₂ f₁ (reading θ π₁ i))
    (hl : ¬brief w f₁) : (B₁.card:ℝ) ≤ w.x^2*w.Y^2/w.L^19 := by
  let S (i) := (reading θ π₁ i).s
  let T (i) := (reading θ π₁ i).t
  have hs (i) (h : i ∈ B₁) := (hi _ h).s_size hp
  have ht (i) (h : i ∈ B₁) := (hi _ h).t_size hp
  rcases not_and_or.mp hl with ha|hb
  · refine divisor_count w S T hs ht ?_ (lt_of_not_ge ha) (fun _ h => (hd _ h).1)
    intro i h I hI he k hk J hJ he'
    rw [Int.gcd_comm]
    exact u_count hp hc (fun _ hj => hi _ (hI (hJ hj))) (ht _ (hI hk)).1
      (fun _ hj => he _ (hJ hj)) he'
  refine divisor_count w T S ht hs ?_ (lt_of_not_ge hb) (fun _ h => (hd _ h).2)
  intro i h I hI he k hk J hJ he'
  exact u_count hp hc (fun _ hj => hi _ (hI (hJ hj))) (ht _ h).1 he'
    (fun _ hj => he _ (hJ hj))

def shortList (w : Stage) (φ : (ℕ × ℕ) × (ℕ × ℕ)) := brief w φ.1 ∧ brief w φ.2

theorem Present.long (h₃ : Present w G R θ) (hf : Controlled w F) (hl : ¬shortList w φ) :
    ‖∑ z ∈ selected w θ φ, θ.weight F z‖ ≤ w.x^2*w.Y^2/w.L^19 := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1
    (fun z _ => Packet.weight_le hf θ z)).trans ?_)
  rw [nsmul_eq_mul,mul_one]
  have hi (i) (h : i ∈ selected w θ φ) := h₃.mem_arena.mp (mem_filter.mp h).1
  rcases not_and_or.mp hl with ha|hb
  · exact long_pair h₃.left h₃.cp (η₁ := θ.signs.1) (fun i h => (hi _ h).first h₃)
      (fun _ h => (mem_filter.mp h).2.1) ha
  exact long_pair h₃.right h₃.cp (η₁ := θ.signs.2) (fun i h => (hi _ h).second h₃)
    (fun _ h => (mem_filter.mp h).2.2) hb

end
end
end Collisions.Bilinear

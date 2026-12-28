module

public import MixedCube.LevelCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A uniform bound on the number of matrices near a nonconstant face -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {I₁ I₂ : Finset ι} {r₁ r₂ r₃ r₄ f₁ f₂ : ι → ℤ}
  {c₁ c₂ c₃ c₄ l₀ η₀ : ℤ} {Λ : Finset (Point × Point)}


def Gate.moving (b : Gate) := b.left ≠ 0 ∨ b.right ≠ 0

def Gate.bounded (b : Gate) (Y : ℝ) :=
  size b.left ≤ Y^2 ∧ size b.right ≤ Y^2

def Enclosed (R : ℝ) (D₀ : ℤ) (Λ : Finset (Point × Point)) :=
  ∀ i ∈ Λ, size i.1 ≤ R ∧ size i.2 ≤ R ∧ det i.1 i.2 = D₀

theorem gate_level (hb : Budget Y T) (hy : 2 ≤ Y) (hr : 1 ≤ R) (hy' : R ≤ Y^2)
    (hn : D₀ ≠ 0) (hd' : |(D₀:ℝ)| ≤ Y^4) (hm : b₁.moving) (hg : b₁.bounded Y)
    (hs : Enclosed R D₀ Λ) (he : ∀ i ∈ Λ, b₁.levelAt i.1 i.2 = l₀) :
    (Λ.card:ℝ) ≤ 18*R*T := by
  have a1 (i) (hi : i ∈ Λ) := (size_fst _).trans (hs i hi).1
  have a2 (i) (hi : i ∈ Λ) := (size_snd _).trans (hs i hi).1
  have a3 (i) (hi : i ∈ Λ) := (size_fst _).trans (hs i hi).2.1
  have a4 (i) (hi : i ∈ Λ) := (size_snd _).trans (hs i hi).2.1
  have hd (i) (hi : i ∈ Λ) := (hs i hi).2.2
  have b1 := (size_fst _).trans hg.1
  have b2 := (size_snd _).trans hg.1
  have b3 := (size_fst _).trans hg.2
  have b4 := (size_snd _).trans hg.2
  have hz : b₁.left.1 ≠ 0 ∨ b₁.left.2 ≠ 0 ∨ b₁.right.1 ≠ 0 ∨ b₁.right.2 ≠ 0 := by
    by_contra! h
    exact hm.elim (fun h₀ => h₀ (Prod.ext h.1 h.2.1)) (fun h₀ => h₀ (Prod.ext h.2.2.1 h.2.2.2))
  rcases hz with ha|ha|ha|ha
  · refine level_card (r₁ := fun i => i.1.1) (c₄ := b₁.right.2) (l₀ := l₀)
      hb hy hr hy' ha hn b1 b2 b3 hd'
      a2 a3 a4 ?_ ?_ ?_
    · intro u hu
      rw [← hd u hu,det]
    · intro u hu
      rw [← he u hu,Gate.levelAt,dot,dot];ring
    · intro i _ j _ h1 h2 h3 h4
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
  · refine level_card (r₁ := fun i => i.1.2) (c₄ := b₁.right.1) (l₀ := l₀)
      hb hy hr hy' ha (neg_ne_zero.mpr hn) b2 b1 b4 (by rw [Int.cast_neg,abs_neg];exact hd')
      a1 a4 a3 ?_ ?_ ?_
    · intro u hu
      rw [← hd u hu,det];ring
    · intro u hu
      rw [← he u hu,Gate.levelAt,dot,dot];ring
    · intro i _ j _ h2 h1 h4 h3
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
  · refine level_card (r₁ := fun i => i.2.1) (c₄ := b₁.left.2) (l₀ := l₀)
      hb hy hr hy' ha (neg_ne_zero.mpr hn) b3 b4 b1 (by rw [Int.cast_neg,abs_neg];exact hd')
      a4 a1 a2 ?_ ?_ ?_
    · intro u hu
      rw [← hd u hu,det];ring
    · intro u hu
      rw [← he u hu,Gate.levelAt,dot,dot];ring
    · intro i _ j _ h3 h4 h1 h2
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
  · refine level_card (r₁ := fun i => i.2.2) (c₄ := b₁.left.1) (l₀ := l₀)
      hb hy hr hy' ha hn b4 b3 b2 hd'
      a3 a2 a1 ?_ ?_ ?_
    · intro u hu
      rw [← hd u hu,det];ring
    · intro u hu
      rw [← he u hu,Gate.levelAt,dot,dot];ring
    · intro i _ j _ h4 h3 h2 h1
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)

theorem gate_near (hb : Budget Y T) (hy : 2 ≤ Y) (hr : 1 ≤ R) (hy' : R ≤ Y^2)
    (hn : D₀ ≠ 0) (hd' : |(D₀:ℝ)| ≤ Y^4) (hm : b₁.moving) (hg : b₁.bounded Y)
    (hs : Enclosed R D₀ Λ) (he : 1 ≤ E)
    (hc : ∀ i ∈ Λ, |((b₁.levelAt i.1 i.2 - b₁.level:ℤ):ℝ)| ≤ E) :
    (Λ.card:ℝ) ≤ 3*E*(18*R*T) := by
  have ht := hb.pos
  refine by_fibres (ways_abs _ he hc) (by positivity) ?_
  intro j hj S hs' he'
  exact gate_level hb hy hr hy' hn hd' hm hg (fun i hi => hs i (hs' hi))
    (l₀ := b₁.levelAt j.1 j.2) (fun i hi => sub_left_inj.mp (he' i hi))

end
end
end Collisions.Determinant

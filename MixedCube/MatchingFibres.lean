module

public import MixedCube.SmallClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting a matched pair after fixing the moduli and primes -/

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


def outer (e : Link) := ((e.1.q,e.2.q),(e.1.p,e.2.p))
def middles (e : Link) := (e.1.m,e.2.m)

theorem Stage.pool_global (hp : p ∈ w.pool) : |(p:ℝ)| ≤ w.Y^2 :=
  (pool_le hp).trans ((mul_le_mul (by linarith [w.reserve.ylarge] : 64 ≤ w.Y)
    w.ly w.lp.le w.yp.le).trans_eq (sq _).symm)

namespace Sample
variable (h₁ : Sample w z₁)
include h₁

theorem qglob : |(z₁.q:ℝ)| ≤ w.Y^2 := w.dyad_le w.q_high h₁.q
theorem nglob : |(z₁.n:ℝ)| ≤ w.Y^2 := w.dyad_le w.n_global h₁.n
theorem mglob : |(z₁.m:ℝ)| ≤ w.Y^2 := w.dyad_le w.m_high h₁.m
theorem pglob : |(z₁.p:ℝ)| ≤ w.Y^2 := Stage.pool_global h₁.p
theorem product : |((z₁.q*z₁.p:ℤ):ℝ)| ≤ w.Y^4 := short_bound h₁.qglob h₁.pglob
theorem diff_size : |((z₁.m*z₁.n-w.a:ℤ):ℝ)| ≤ w.Y^20 :=
  (narrow_diff w.reserve.ytwo (short_bound h₁.mglob h₁.nglob) w.a_le).trans (w.ymono (by decide))

end Sample

theorem Match.gap (h : Match w e₁) : |(productDiff e₁:ℝ)| ≤ w.Y^20 :=
  (narrow_diff w.reserve.ytwo h.left.product h.right.product).trans (w.ymono (by decide))

theorem outer_same (he : outer e₁ = outer e₂) :
    e₁.1.q = e₂.1.q ∧ e₁.2.q = e₂.2.q ∧ e₁.1.p = e₂.1.p ∧ e₁.2.p = e₂.2.p := by
  simp only [outer,Prod.mk.injEq] at he
  exact ⟨he.1.1,he.1.2,he.2⟩

theorem match_finish (hi : ∀ i ∈ I₁, Match w i) (hj : Match w e₁)
    (he : ∀ i ∈ I₁, outer i = outer e₁) (hn : ∀ i ∈ I₁, i.1.n = n) :
    (I₁.card:ℝ) ≤ 4*w.U^2 := by
  have ha (i) (hi' : i ∈ I₁) : i.2.n = n := (hi i hi').same.symm.trans (hn i hi')
  rcases I₁.eq_empty_or_nonempty with h|⟨j,hj'⟩
  · rw [h,card_empty,Nat.cast_zero];positivity
  have h₁ : IsCoprime e₁.1.q n := by
    rw [← (outer_same (he j hj')).1,← hn j hj'];exact (hi j hj').left.qn
  have h₂ : IsCoprime e₁.2.q n := by
    rw [← (outer_same (he j hj')).2.1,← ha j hj'];exact (hi j hj').right.qn
  have H := ways_arguments (s₀ := I₁) (fun i => i.1.m) hj.left.q h₁
    (fun i hm => (hi i hm).left.m) fun i hm => by
      rw [← hn i hm,← (outer_same (he i hm)).1];exact (hi i hm).left.rel
  have H' := ways_arguments (s₀ := I₁) (fun i => i.2.m) hj.right.q h₂
    (fun i hm => (hi i hm).right.m) fun i hm => by
      rw [← ha i hm,← (outer_same (he i hm)).2.1];exact (hi i hm).right.rel
  rw [show 4*w.U^2 = (2*w.U)*(2*w.U) by ring]
  refine (H.pair H').finish fun i hi' k hk heq => ?_
  obtain ⟨a,b,c,d⟩ := outer_same ((he i hi').trans (he k hk).symm)
  exact Prod.ext (Atom.ext a ((hn i hi').trans (hn k hk).symm) (Prod.mk.inj heq).1 c)
    (Atom.ext b ((ha i hi').trans (ha k hk).symm) (Prod.mk.inj heq).2 d)

theorem match_off (hi : ∀ i ∈ I₁, Match w i) (hj : Match w e₁) (hz : productDiff e₁ ≠ 0)
    (he : ∀ i ∈ I₁, outer i = outer e₁) : (I₁.card:ℝ) ≤ (2*w.x)*(4*w.U^2) := by
  have ht := signed_ways (S := I₁) w.budget (fun i => i.1.n) hz hj.gap fun i hm => by
    obtain ⟨a,b,c,d⟩ := outer_same (he i hm)
    rw [productDiff,← a,← b,← c,← d]
    exact (hi i hm).congr
  exact by_fibres ht (by positivity) fun j _ S hs hn =>
    match_finish (fun i hm => hi i (hs hm)) hj (fun i hm => he i (hs hm)) hn

end
end
end Collisions.Bilinear

module

public import MixedCube.LevelFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting a fixed level with the first coefficient nonzero -/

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


theorem level_card (hb : Budget Y T) (hy : 2 ≤ Y) (hr : 1 ≤ R) (hy' : R ≤ Y^2)
    (ha : c₁ ≠ 0) (hn : D₀ ≠ 0)
    (h₁ : |(c₁:ℝ)| ≤ Y^2) (h₂ : |(c₂:ℝ)| ≤ Y^2) (h₃ : |(c₃:ℝ)| ≤ Y^2)
    (h₄ : |(D₀:ℝ)| ≤ Y^4)
    (hx : ∀ i ∈ I₁, |(r₂ i:ℝ)| ≤ R) (hu : ∀ i ∈ I₁, |(r₃ i:ℝ)| ≤ R)
    (hv : ∀ i ∈ I₁, |(r₄ i:ℝ)| ≤ R)
    (hd : ∀ i ∈ I₁, r₁ i*r₄ i-r₂ i*r₃ i = D₀)
    (he : ∀ i ∈ I₁, c₁*r₁ i+c₂*r₂ i+c₃*r₃ i+c₄*r₄ i = l₀)
    (hin : ∀ i ∈ I₁, ∀ j ∈ I₁, r₁ i = r₁ j → r₂ i = r₂ j → r₃ i = r₃ j →
      r₄ i = r₄ j → i = j) :
    (I₁.card:ℝ) ≤ 18*R*T := by
  let f := lhs c₁ c₃ r₂ r₄
  let g := lhs c₁ c₂ r₃ r₄
  have hp (i) (hi : i ∈ I₁) : f i*g i = rhs c₁ c₂ c₃ c₄ l₀ D₀ (r₄ i) :=
    level_product (hd i hi) (he i hi)
  have hi' (i) (hi : i ∈ I₁) (j) (hj : j ∈ I₁)
      (hk : r₄ i = r₄ j) (hf : f i = f j) (hg : g i = g j) : i = j := by
    have hu := lhs_same ha hk hf
    have hv := lhs_same ha hk hg
    apply hin i hi j hj _ hu hv hk
    have hh := (he i hi).trans (he j hj).symm
    rw [hu,hv,hk] at hh
    exact mul_left_cancel₀ ha (add_right_cancel (add_right_cancel (add_right_cancel hh)))
  have ht := hb.pos
  have hY := hb.scale
  rw [show 18*R*T = 3*R*(2*T)+(2*T*(3*R)+2*T*(3*R)) by ring]
  refine partition_count (fun i => f i*g i ≠ 0) ?_ ?_
  · intro J hJ h
    refine product_choices hb (ways_abs r₄ hr fun i hi => hv i (hJ hi))
      (fun i hi j hj hk => by rw [hp i (hJ hi),hp j (hJ hj),hk]) ?_ h
      (fun i hi j hj => hi' i (hJ hi) j (hJ hj))
    intro i hi
    rw [Int.cast_mul,abs_mul]
    have hz := (hv i (hJ hi)).trans hy'
    refine (mul_le_mul (lhs_small hy h₁ h₃ ((hx i (hJ hi)).trans hy') hz)
      (lhs_small hy h₁ h₂ ((hu i (hJ hi)).trans hy') hz) (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add];exact pow_le_pow_right₀ hY (by decide)
  intro J hJ h
  have hk (i) (hi : i ∈ J) : f i*g i = 0 := not_ne_iff.mp (h i hi)
  have hdiv (i) (hi : i ∈ J) : r₄ i ∣ c₁^2*D₀ := by
    have hz := hk i hi
    rw [hp i (hJ hi),rhs,sub_eq_zero] at hz
    exact ⟨_,hz.symm⟩
  have hc : |((c₁^2*D₀:ℤ):ℝ)| ≤ Y^20 := by
    rw [Int.cast_mul,Int.cast_pow,abs_mul,abs_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h₁ 2) h₄ (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul,← pow_add];exact pow_le_pow_right₀ hY (by decide)
  have hW (K : Finset ι) (hK : K ⊆ J) :=
    signed_ways (S := K) hb r₄ (mul_ne_zero (pow_ne_zero 2 ha) hn) hc fun i hi => hdiv i (hK hi)
  refine partition_count (fun i => f i = 0) ?_ ?_
  · intro K hK h₀
    have hs := hK.trans hJ
    refine ((hW K hK).pair (ways_abs r₃ hr fun i hi => hu i (hs hi))).finish ?_
    intro i hi j hj heq
    obtain ⟨hk,hu⟩ := Prod.mk.inj heq
    exact hi' i (hs hi) j (hs hj) hk ((h₀ i hi).trans (h₀ j hj).symm)
      (by unfold g lhs;rw [hk,hu])
  intro K hK h₀
  have hs := hK.trans hJ
  have hg (i) (hi : i ∈ K) : g i = 0 := (mul_eq_zero.mp (hk i (hK hi))).resolve_left (h₀ i hi)
  refine ((hW K hK).pair (ways_abs r₂ hr fun i hi => hx i (hs hi))).finish ?_
  intro i hi j hj heq
  obtain ⟨hk,hx⟩ := Prod.mk.inj heq
  exact hi' i (hs hi) j (hs hj) hk (by unfold f lhs;rw [hk,hx]) ((hg i hi).trans (hg j hj).symm)

end
end
end Collisions.Determinant

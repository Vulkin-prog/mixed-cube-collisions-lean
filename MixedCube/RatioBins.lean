module

public import MixedCube.RatioCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Only two dyadic indices for the nonzero rows -/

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


def index (k : ℤ) := Nat.log 2 k.natAbs

def across (G : ℝ) (k : ℤ) := G ≤ |(k:ℝ)| ∧ |(k:ℝ)| < 2*G

theorem at_index (hk : k ≠ 0) : across (2^index k) k := by
  constructor
  · have hh := Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hk)
    simpa [index] using (Nat.cast_le (α := ℝ)).mpr hh
  rw [← pow_succ']
  simpa [index] using (Nat.cast_lt (α := ℝ)).mpr
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k.natAbs)

theorem index_iff (hk : k ≠ 0) : index k = i₀ ↔ across (2^i₀) k := by
  refine ⟨fun h => h ▸ at_index hk,fun h => ?_⟩
  have ht := at_index hk
  by_contra he
  rcases ne_iff_lt_or_gt.mp he with e|e
  · have hl := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e
    rw [pow_succ'] at hl
    exact ht.2.not_ge (hl.trans h.1)
  have hl := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e
  rw [pow_succ'] at hl
  exact h.2.not_ge (hl.trans ht.1)

theorem small_index (hk : k ≠ 0) (hh : |(k:ℝ)| ≤ w.Y^20) :
    index k ∈ range ⌊w.x⌋₊ := by
  have he : (2^index k:ℕ).divisors.card = index k + 1 := by
    simpa using Nat.sum_divisors_prime_pow (k := index k) (f := fun _ => (1:ℕ)) Nat.prime_two
  have hi := w.budget.tau (2^index k) (by push_cast;exact (at_index hk).1.trans hh)
  rw [mem_range]
  apply Nat.le_floor
  rwa [he] at hi

def block (o : Row) := (index o.g,index o.r)

theorem Row.Valid.g_le (h : o.Valid w) : |(o.g:ℝ)| ≤ w.Y^20 :=
  (step_bound (dvd_mul_right _ o.s) (mul_pos h.gp h.sp).ne').trans
    ((w.dyad_le w.q_high h.q).trans (w.ymono (by decide)))

theorem Row.Valid.r_le (h : o.Valid w) : |(o.r:ℝ)| ≤ w.Y^20 := by
  have hh : 1 ≤ (o.g:ℝ) := by exact_mod_cast h.gp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine (le_mul_of_one_le_left (abs_nonneg _) hh).trans (h.grow.trans ?_)
  calc
    _ ≤ w.Y^2*w.Y*w.Y*w.Y := by
      gcongr
      · exact w.xy
      · exact w.ly
      · exact w.sl.trans w.ly
      · exact w.tl.trans w.ly
    _ ≤ _ := by rw [← pow_succ,← pow_succ,← pow_succ];exact w.ymono (by decide)

theorem block_ways (w : Stage) : Ways (keptRows w) block (w.x^2) := by
  have hh : ((range ⌊w.x⌋₊).card:ℝ) ≤ w.x := by rw [card_range];exact Nat.floor_le w.xp.le
  rw [sq]
  have hi (i) (hm : i ∈ keptRows w) := (mem_keptRows.mp hm).1
  refine ways block (t := range ⌊w.x⌋₊ ×ˢ range ⌊w.x⌋₊) ?_ ?_
  · rw [card_product,Nat.cast_mul]
    exact mul_le_mul hh hh (by positivity) w.xp.le
  intro i hm
  exact mem_product.mpr ⟨small_index (w := w) (hi i hm).gp.ne' (hi i hm).g_le,
    small_index (w := w) (hi i hm).rn (hi i hm).r_le⟩

def part (w : Stage) (G R : ℝ) :=
  (keptRows w).filter fun o => across G o.g ∧ across R o.r

theorem mem_part : o ∈ part w G R ↔
    o.Valid w ∧ w.cut ≤ |(o.r:ℝ)| ∧ across G o.g ∧ across R o.r := by
  rw [part,mem_filter,mem_keptRows,and_assoc]

theorem part_index (w : Stage) (i j : ℕ) :
    part w (2^i) (2^j) = (keptRows w).filter fun o => block o = (i,j) := by
  ext o
  rw [part,mem_filter,mem_filter]
  refine and_congr_right (fun h => ?_)
  have hv := (mem_keptRows.mp h).1
  rw [block,Prod.mk.injEq,index_iff hv.gp.ne',index_iff hv.rn]

end
end
end Collisions.Bilinear

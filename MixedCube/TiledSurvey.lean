module

public import MixedCube.AlteredRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The cost of all short arguments and one pair of divisibilities -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Fact p.Prime] {F G : ZMod p → ℂ} {Q : Quad p} {s : Finset Point}
  {t : ℝ × ℝ} {u v w l : Residue p} {A : Form} {a₁ a₂ a₃ : Point}

variable {V : Point → ℂ} {i : Fin 4} {A₀ : ℝ × ℝ × ℝ} {h₃ h₄ : ZMod p → ℂ}


def sharp (Q : Quad p) (V : Point → ℂ) (x : Point) := V x * Q.weight x

def Represents (Q : Quad p) (V : Point → ℂ) (s : Finset Point) (B : ℝ) :=
  ∃ (w : Residue p) (h k : ZMod p → ℂ),
    Independent (line Q 0) (line Q 1) w (line Q 3) ∧ l2 h * l2 k ≤ B ∧
      ∀ x ∈ s, permitted Q x → sharp Q V x = realization Q w h k (red p x)

def block (p m : ℕ) (R : ℝ) (y : Point) := divisible (tile p y ∩ square R) m

def basic (Q : Quad p) (n : ℕ) := overhead n ^ 12 * ticket p * two Q

theorem basic_nn (Q : Quad p) (n : ℕ) : 0 ≤ basic Q n :=
  mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_overhead _)) _)
    (ticket_nn _)) (two_nn _)

theorem Chart.survey (hq : Chart Q H) (hy : y ∈ square (R/p+1))
    (hm : 0 < m) (hn : R+2*p ≤ n) (hu : 4*H*R ≤ n)
    (hv : Represents Q V (block p m R y) B) :
    Survey hq.triple (block p m R y) (sharp Q V) (basic Q n * B) := by
  obtain ⟨w,h,k,hi,hl,he⟩ := hv
  have hs : block p m R y ⊆ square R :=
    fun _ hx => (mem_inter.mp (mem_filter.mp hx).1).2
  have ht := mul_le_mul_of_nonneg_left hl (basic_nn Q n)
  refine survey_of_tests fun A => ?_
  have htest := hq.legal hs hu ((hq.chunk hy hn hi h k A).divisible hm)
  intro t
  refine le_trans (le_trans (le_of_eq ?_) (htest t)) (le_trans (le_of_eq ?_) ht)
  · congr 1
    rw [sum_filter]
    refine sum_congr rfl fun x hx => ?_
    split
    · next ha => dsimp only; rw [hq.rows_eq ha,he x hx ha]
    · next ha =>
      have hz : Q.weight x = 0 := by
        by_contra hb
        exact ha (fun i _ => Q.active x hb i)
      simp [sharp,hz]
  · unfold basic;ring

def cost (Q : Quad p) (n : ℕ) (R : ℝ) := 9*(R/p+1)^2*basic Q n

theorem cost_nn (Q : Quad p) (n : ℕ) (R : ℝ) : 0 ≤ cost Q n R :=
  mul_nonneg (by positivity) (basic_nn _ _)

theorem Chart.full (hq : Chart Q H) (hr : 0 ≤ R) (hm : 0 < m)
    (hn : R+2*p ≤ n) (hu : 4*H*R ≤ n) (hb : 0 ≤ B)
    (hv : ∀ y, Represents Q V (block p m R y) B) :
    Survey hq.triple (divisible (square R) m) (sharp Q V) (cost Q n R * B) := by
  intro P hp
  have he (y : Point) : tile p y ∩ divisible (square R) m = block p m R y := by
    ext x; simp [block,divisible,and_assoc]
  have hs : divisible (square R) m ⊆ square R := filter_subset _ _
  rw [← tile_sum (by have := hq.prime;omega : 3 ≤ p) hs,cost,mul_assoc]
  simp_rw [he]
  refine (norm_sum_le _ _).trans ?_
  have ht := sum_le_sum (s := square (R/p+1)) (fun y hy =>
    hq.survey hy hm hn hu (hv y) P hp)
  rw [sum_const,nsmul_eq_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (square_size (by linarith [div_nonneg hr (Nat.cast_nonneg (α := ℝ) p)]))
    (mul_nonneg (basic_nn Q n) hb))

end
end
end Collisions.Zero

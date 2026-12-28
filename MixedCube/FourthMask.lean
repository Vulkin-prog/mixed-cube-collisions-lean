module

public import MixedCube.OffsetMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Placing a coefficient on the last row -/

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


def Attached (Q : Quad p) (m : ℕ) (V : Point → ℂ) (k : ZMod p → ℂ) :=
  ∀ x : Point, m ∣ content x → permitted Q x →
    k (dot (line Q 3) (red p x)) = V x * Q.f 3 (dot (line Q 3) (red p x))

theorem Chart.represents (hq : Chart Q H) (hm : 0 < m) (hp : m ≤ p) (y : Point)
    (R : ℝ) (ha : Attached Q m V h₄) :
    Represents Q V (block p m R y) (spread m (Q.a 2).den * l2 h₄) := by
  by_cases h : det (line Q 2) (line Q 3) = 0
  · obtain ⟨i,hi,hw⟩ := hq.extra
    obtain ⟨c,hc⟩ := collapse (hq.indep 0 3 (by decide) (by decide)) h
    obtain ⟨g,hg,he⟩ := auxiliary hi hm hp (Q.a 2).den y R
    refine ⟨_,g,fun z => Q.f 2 (c*z)*h₄ z,hw,
      mul_le_mul hg (l2_le ?_) (l2_nonneg _) (spread_nn _ _),?_⟩
    · exact fun z => (norm_mul _ _).le.trans
        (mul_le_of_le_one_left (norm_nonneg _) (Q.unit 2 _))
    intro x hx hx'
    rw [sharp,hq.weight hx']
    unfold realization atRows
    dsimp only
    rw [he x hx,hc,ha x (mem_filter.mp hx).2 hx']
    ring
  · have hw : Independent (line Q 0) (line Q 1) (line Q 2) (line Q 3) :=
      ⟨hq.indep 0 1 (by decide) (by decide),hq.indep 0 2 (by decide) (by decide),
       hq.indep 1 2 (by decide) (by decide),hq.indep 0 3 (by decide) (by decide),
       hq.indep 1 3 (by decide) (by decide),h⟩
    refine ⟨_,_,h₄,hw,mul_le_mul_of_nonneg_right
      (restrict_l2 hm hp _ (Q.unit 2)) (l2_nonneg _),?_⟩
    intro x hx hx'
    have hm' := (mem_filter.mp hx).2
    rw [sharp,hq.weight hx']
    unfold realization atRows
    dsimp only
    rw [hq.kept hx' hm' 2,ha x hm' hx']
    ring

theorem Chart.attached (hq : Chart Q H) (hr : 0 ≤ R) (hm : 0 < m) (hp : m ≤ p)
    (hn : R+2*p ≤ n) (hu : 4*H*R ≤ n) (ha : Attached Q m V h₄) :
    Survey hq.triple (divisible (square R) m) (sharp Q V)
      (cost Q n R * (spread m (Q.a 2).den * l2 h₄)) :=
  hq.full hr hm hn hu (mul_nonneg (spread_nn _ _) (l2_nonneg _))
    (fun y => hq.represents hm hp y R ha)

end
end
end Collisions.Zero

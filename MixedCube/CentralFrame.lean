module

public import MixedCube.CentralScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Simultaneous control of the two product dyads -/

namespace Collisions.Projection
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Bilinear Central
open FreeNumerator (freeRate primary)

variable {M₀ E : ℝ} {a₁ a₂ : ℕ → ℂ}

structure Frame (ρ Y Z M N Q : ℝ) : Prop extends Ready ρ Y Z where
  size : Sizes ρ Y Z M N Q

theorem widen (hy : 0 < Y) (hs : Sizes ρ Y B M N Q) (hc : B ≤ Z) : Sizes ρ Y Z M N Q := by
  have hm := hs.m;have hn := hs.n
  exact ⟨hs.constant.trans hc,hm,hn,hs.q,hs.lo.trans (by gcongr),hs.hi.trans (by gcongr),
    hs.mlo.trans (by gcongr),hs.mhi.trans (by gcongr),
    hs.qlo,hs.qhi.trans (by gcongr)⟩

namespace Frame
variable (h₀ : Frame ρ Y Z M N Q)
include h₀

theorem enlarge (hl : M ≤ M₀) (hu : M₀ ≤ 2*M) : Sizes ρ Y (2*Z) M₀ N Q := by
  have hz := h₀.zp
  have hm := h₀.size.m;have hn := h₀.size.n
  have hy := h₀.pos
  have hc : Z ≤ 2*Z := by linarith
  refine ⟨h₀.logs.one.trans hc,hm.trans_le hl,hn,h₀.size.q,h₀.size.lo.trans (by gcongr),
    ?_,h₀.size.mlo.trans (by gcongr),?_,h₀.size.qlo,h₀.size.qhi.trans (by gcongr)⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hu hn.le).trans (by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left h₀.size.hi (by norm_num))
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left h₀.size.mhi (by norm_num))

theorem goal (ha : Target Z M N a) (hl : M ≤ M₀) : Target (2*Z) M₀ N a := by
  have hz := h₀.zp;have hm := h₀.size.m;have hn := h₀.size.n
  exact ⟨ha.1,ha.2.trans (by gcongr;linarith)⟩

theorem mlo : Y^(1-loss ρ) ≤ M := by
  rw [Real.rpow_sub h₀.pos,Real.rpow_one,← h₀.exact,div_le_iff₀ h₀.zp,mul_comm]
  exact h₀.size.mlo

theorem error : Z/M^(1/480:ℝ) ≤ Y^(6*room ρ-1/480) := by
  refine ((h₀.budget.div (below_power h₀.mlo (by norm_num : (0:ℝ) ≤ 1/480)
    h₀.pos) h₀.pos).weaken h₀.one ?_).le
  unfold loss
  linarith [room_pos h₀.season.upper]

theorem raw (ha : Target Z M N a) (hl : M ≤ M₀) (hu : M₀ ≤ 2*M) :
    RawCriterion M₀ N Q (Z/M^(1/480:ℝ)) (saved ρ Y) a := by
  intro P _ F G f hm hg ht
  have hh : (P:ℝ) ≤ 2*Z*M₀ := hm.upper.le.trans
    (mul_le_mul_of_nonneg_right (by linarith [h₀.big]) (h₀.size.m.le.trans hl))
  exact h₀.season.raw_bound h₀.reserve (h₀.enlarge hl hu) (h₀.goal ha hl)
    (fun m h => (hm.agree m h).symm) hm.unit hm.lower hh (ht.trans h₀.error) hg

end Frame

end
end
end Collisions.Projection

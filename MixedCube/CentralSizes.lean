module

public import MixedCube.CentralFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Numerical envelopes for the balanced range -/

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

namespace Frame
variable (h₀ : Frame ρ Y Z M N Q)
include h₀

theorem mp : 0 < M := h₀.size.m
theorem np : 0 < N := h₀.size.n
theorem qp : 0 < Q := h₀.size.q

theorem unit : Cover Y Y 1 := ⟨h₀.pos.le,(Real.rpow_one _).symm.le⟩

theorem constant {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 10^6) : Cover Y t (1/10^7) :=
  ⟨ht,ht'.trans (h₀.big.trans h₀.loose.le)⟩

theorem volume : Cover Y (M*N) (2+1/10^7) :=
  ⟨(mul_pos h₀.mp h₀.np).le,h₀.size.hi.trans
    ((h₀.loose.mul (h₀.unit.nat 2 h₀.pos) h₀.pos).weaken h₀.one (by norm_num)).le⟩

theorem volume_min : Y^(2-1/10^7:ℝ) ≤ M*N := by
  rw [Real.rpow_sub h₀.pos,Real.rpow_two,div_le_iff₀ (by have := h₀.pos;positivity),mul_comm]
  exact h₀.size.lo.trans (mul_le_mul_of_nonneg_right h₀.loose.le (mul_pos h₀.mp h₀.np).le)

theorem bound {t : ℝ} (hp : 0 < t) (hh : t ≤ Z*Y^(1+radius ρ)) :
    Cover Y t (1+1/8000) := by
  refine ⟨hp.le,hh.trans ((h₀.loose.mul (same h₀.pos _) h₀.pos).weaken h₀.one ?_).le⟩
  unfold radius
  linarith [h₀.season.upper]

theorem mhi : Cover Y M (1+1/8000) := h₀.bound h₀.mp h₀.size.mhi
theorem qhi : Cover Y Q (1+1/8000) := h₀.bound h₀.qp h₀.size.qhi
theorem qlo : Y^(1-1/7000:ℝ) ≤ Q :=
  (Real.rpow_le_rpow_of_exponent_le h₀.one (show 1-1/7000 ≤ 1-below ρ by unfold below;linarith [h₀.season.positive])).trans
    h₀.size.qlo

theorem mmin : Y^(1-1/7000:ℝ) ≤ M :=
  (Real.rpow_le_rpow_of_exponent_le h₀.one (show 1-1/7000 ≤ 1-loss ρ by linarith [loss_small h₀.season.positive])).trans h₀.mlo

theorem nlo : Y^(1-1/7000:ℝ) ≤ N := by
  apply le_of_mul_le_mul_left _ h₀.mp
  exact ((h₀.mhi.mul (same h₀.pos (1-1/7000)) h₀.pos).weaken (s := 2-1/10^7) h₀.one (by norm_num)).le.trans h₀.volume_min

theorem nhi : Cover Y N (1+1/7000) := by
  refine ⟨h₀.np.le,?_⟩
  have he := h₀.volume.div h₀.mlo h₀.pos
  rw [mul_div_cancel_left₀ _ h₀.mp.ne'] at he
  exact (he.weaken h₀.one (by linarith [loss_small h₀.season.positive])).le

theorem mone : 1 ≤ M := (Real.one_le_rpow h₀.one (by norm_num : (0:ℝ) ≤ 1-1/7000)).trans h₀.mmin
theorem none : 1 ≤ N := (Real.one_le_rpow h₀.one (by norm_num : (0:ℝ) ≤ 1-1/7000)).trans h₀.nlo
theorem qone : 1 ≤ Q := (Real.one_le_rpow h₀.one (by norm_num : (0:ℝ) ≤ 1-1/7000)).trans h₀.qlo

theorem dyad (hu : M₀ ≤ 2*M) (hl : 0 < M₀) : Cover Y M₀ (1+1/7000) :=
  ⟨hl.le,hu.trans (((h₀.constant (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul h₀.mhi
    h₀.pos).weaken h₀.one (by norm_num)).le⟩

theorem m2 : M ≤ Y^2 := by
  rw [← Real.rpow_two]
  exact (h₀.mhi.weaken h₀.one (by norm_num)).le

theorem q4 : 2*Q ≤ Y^4 := by
  rw [← Real.rpow_natCast Y 4]
  exact (((h₀.constant (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul h₀.qhi
    h₀.pos).weaken h₀.one (by norm_num)).le

theorem p4 (hh : (p:ℝ) ≤ 8000*M) : (p:ℝ) ≤ Y^4 := by
  rw [← Real.rpow_natCast Y 4]
  exact hh.trans (((h₀.constant (by norm_num : (0:ℝ) ≤ 8000) (by norm_num)).mul h₀.mhi
    h₀.pos).weaken h₀.one (by norm_num)).le
end Frame

end
end
end Collisions.Projection

module

public import MixedCube.CentralMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Absorbing the three projection costs by a common power saving -/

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

theorem model_charge (hm : M ≤ M₀) (hu : M₀ ≤ 2*M) :
    charge Q N M₀ (high Y) (Z*M^(1/120:ℝ)) Z Z ≤ saved ρ Y := by
  have hp := h₀.pos
  have h₂ := h₀.constant (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hM := h₀.dyad hu (h₀.mp.trans_le hm)
  have hz := h₀.loose
  have h₁ := hz.mul (h₀.mhi.real (by norm_num : (0:ℝ) ≤ 1/120) hp) hp
  have h₃ := h₀.merge ((h₂.mul hM hp).div h₀.qlo hp) (h₂.mul hz hp)
  have h₄ := h₀.merge (h₀.constant (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) (hz.nat 2 hp)
  have h₅ := ((((h₂.mul hz hp).mul h₀.qhi hp).mul h₀.nhi hp).mul hz hp).mul h₀.rate hp
  exact h₀.enough (((h₁.mul h₃ hp).mul h₄ hp).mul h₅ hp) (by norm_num)

theorem conductor_charge (hm : M ≤ M₀) (hu : M₀ ≤ 2*M) :
    2*Z^7*(2*Z^2)*M₀*N/low M ≤ saved ρ Y := by
  have hp := h₀.pos
  have h₂ := h₀.constant (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hM := h₀.dyad hu (h₀.mp.trans_le hm)
  have hz := h₀.loose
  have h₁ := (h₂.mul (hz.nat 7 hp) hp).mul (h₂.mul (hz.nat 2 hp) hp) hp
  apply h₀.enough (((h₁.mul hM hp).mul h₀.nhi hp).div h₀.bottom hp)
  norm_num

theorem error_charge (hu : (p:ℝ) ≤ 8000*M) :
    4*N*Z*(Z/M^(1/480:ℝ)*p*(3*Z))*Z^2*low M^2 ≤ saved ρ Y := by
  have hp := h₀.pos
  have hz := h₀.loose
  have h₄ := h₀.constant (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have h₃ := h₀.constant (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have hc := (h₀.constant (by norm_num : (0:ℝ) ≤ 8000) (by norm_num)).mul h₀.mhi hp
  have hP : Cover Y (p:ℝ) (1/10^7 + (1+1/8000)) := ⟨Nat.cast_nonneg _,hu.trans hc.le⟩
  have h₁ := hz.div (below_power h₀.mmin (by norm_num : (0:ℝ) ≤ 1/480) hp) hp
  have h₂ := (h₁.mul hP hp).mul (h₃.mul hz hp) hp
  have h₅ := ((h₄.mul h₀.nhi hp).mul hz hp).mul h₂ hp
  exact h₀.enough ((h₅.mul (hz.nat 2 hp) hp).mul (h₀.cut.nat 2 hp) hp) (by norm_num)
end Frame

end
end
end Collisions.Projection

module

public import MixedCube.CentralDyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Trilinear estimate before restricting the product -/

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

theorem model_size : M^(loss ρ/2) ≤ Z := by
  refine ((h₀.mhi.real (show 0 ≤ loss ρ/2 by linarith [loss_pos h₀.season.upper])
    h₀.pos).weaken h₀.one ?_).le.trans_eq h₀.exact.symm
  linarith [loss_pos h₀.season.upper]

theorem ordered (hU : M^(2/15:ℝ) ≤ U) (ho : U ≤ V) (he : U*V = M)
    (hu : Point U 1 u) (hv : Point V 1 v) (hg : Point N Z G) (ha : Target Z M N a) :
    triple a (low M) Q U V N u v G ≤ Z^3*saved ρ Y := by
  have hh : Y^(1/2:ℝ) ≤ M :=
    (Real.rpow_le_rpow_of_exponent_le h₀.one
      (show (1:ℝ)/2 ≤ 1-1/7000 by norm_num)).trans h₀.mmin
  obtain ⟨p,hp,F,H,hs⟩ := h₀.split _ hh h₀.m2 he hU ho hu hv
  have h₂ : M ≤ 2*M := by linarith [h₀.mp]
  have h₁ : 0 < U := (by have := h₀.mp;positivity : 0 < M^(2/15:ℝ)).trans_le hU
  rw [triple_eq h₁ (h₁.trans_le ho) he]
  refine (discrepancy_bands ..).trans ((add_le_add
    (h₀.dyad_bound hs h₀.model_size hg ha le_rfl h₂)
    (h₀.dyad_bound hs h₀.model_size hg ha h₂ le_rfl)).trans ?_)
  rw [← add_mul]
  have hh : 10 ≤ Z := by linarith [h₀.big]
  have hx : 1 ≤ Z^2 := one_le_pow₀ h₀.logs.one
  have hn := mul_le_mul_of_nonneg_right hh (sq_nonneg Z)
  rw [pow_succ' Z 2]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hx,hn]) (zero_le_one.trans h₀.price)

theorem normalized (hU : M^(2/15:ℝ) ≤ U) (hV : M^(2/15:ℝ) ≤ V) (he : U*V = M)
    (hu : Point U 1 u) (hv : Point V 1 v) (hg : Point N Z G) (ha : Target Z M N a) :
    triple a (low M) Q U V N u v G ≤ Z^3*saved ρ Y := by
  rcases le_total U V with ho|ho
  · exact h₀.ordered hU ho he hu hv hg ha
  refine le_trans (le_of_eq ?_) (h₀.ordered hV ho ((mul_comm ..).trans he) hv hu hg ha)
  refine sum_congr rfl fun q _ => congrArg norm (sum_congr rfl fun n _ => ?_)
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm (u i),mul_comm i j]

theorem trilinear (hU : M^(2/15:ℝ) ≤ U) (hV : M^(2/15:ℝ) ≤ V) (he : U*V = M)
    (hu : Point U Z u) (hv : Point V Z v) (hg : Point N Z G) (ha : Target Z M N a) :
    triple a (low M) Q U V N u v G ≤ Z^5*saved ρ Y := by
  have hz := h₀.zp
  have hz' : (Z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hu' : Point U 1 (fun i => (Z:ℂ)⁻¹*u i) := fun i h => scale_value hz (hu i h)
  have hv' : Point V 1 (fun i => (Z:ℂ)⁻¹*v i) := fun i h => scale_value hz (hv i h)
  have hh := h₀.normalized hU hV he hu' hv' hg ha
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hh (sq_nonneg Z)).trans_eq (by ring))
  rw [triple,triple,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← abs_of_pos (pow_pos hz 2),← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,
    Complex.ofReal_pow,mul_sum]
  refine congrArg norm (sum_congr rfl fun n _ => ?_)
  rw [mul_left_comm,mul_sum _ _ ((Z:ℂ)^2)]
  refine congrArg (G n * ·) (sum_congr rfl fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by field_simp
end Frame

end
end
end Collisions.Projection

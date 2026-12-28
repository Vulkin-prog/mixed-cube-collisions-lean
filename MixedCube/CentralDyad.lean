module

public import MixedCube.CentralCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Combining the three estimates on either product dyad -/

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

theorem at_modulus (q : ℕ) (hq : q ∈ box Q) : tau q ≤ Z :=
  h₀.divisor q (((inside h₀.qp.le).mp hq).2.trans h₀.q4)

theorem model [NeZero p] (hG : Point N Z G)
    (hH : ∀ i, ‖G₀ i‖ ≤ Z) (hmass : Separate.cost G₀ ≤ Z*M^(1/120:ℝ))
    (hl : M ≤ M₀) (hu : M₀ ≤ 2*M) (a : ℤ) :
    discrepancy a (low M) Q (box N) (box M₀) (sampled G₀) G ≤
      saved ρ Y + saved ρ Y := by
  have hp := h₀.pos
  have hn := h₀.np
  have hz := h₀.zp
  have hm := h₀.mp.trans_le hl
  have hq : Q ≤ Y^4 := by linarith [h₀.q4,h₀.qp]
  have hw : high Y ≤ 2*Y^4 := by
    have hh : high Y ≤ Y^4 := by
      rw [← Real.rpow_natCast Y 4]
      exact Real.rpow_le_rpow_of_exponent_le h₀.one (by norm_num)
    linarith [h₀.top]
  refine (cutoff_change h₀.logs h₀.qp hq (h₀.mone.trans hl) h₀.none
    (zero_lt_one.trans_le h₀.floor) h₀.top hw h₀.above (h₀.admissible.1.trans hl)
    h₀.admissible.2 (by positivity) (dyad_energy hm.le (fun i _ => hH i))
    (dyad_energy hn.le hG) a).trans ?_
  exact add_le_add ((spectral_box h₀.logs h₀.free_bound h₀.qp hq hn hm
    (zero_lt_one.trans_le h₀.top) h₀.at_modulus hz.le hG hmass a).trans (h₀.model_charge hl hu))
    (h₀.conductor_charge hl hu)

theorem dyad_bound [Fact p.Prime] (hs : Split p M U V E u v F₀ G₀) (he : E ≤ Z)
    (hG : Point N Z G) (ha : Target Z M N a) (hl : M ≤ M₀) (hu : M₀ ≤ 2*M) :
    discrepancy a (low M) Q (box N) (box M₀) (productSeq U V u v) G ≤
      (2*Z*Z+3)*saved ρ Y := by
  have hp := h₀.pos
  have hm := h₀.mp
  have hh := residual_projection h₀.logs h₀.qp h₀.np h₀.at_modulus h₀.floor h₀.zp hG
    (hm.trans_le hl) (by linarith [hs.lower] : 10*M₀ < p) (by linarith [hs.upper])
    ((h₀.p4 hs.upper).trans (by linarith [show 0 ≤ Y^4 by positivity]))
    (by linarith [h₀.two] : 1 ≤ 2*Z) (fun i => (hs.tail i).trans (by gcongr))
    (hs.small.trans (div_le_div_of_nonneg_right he (by positivity))) (h₀.raw ha hl hu)
  have he' := h₀.model hG (fun i => (hs.point i).trans he)
    (hs.mass.trans (mul_le_mul_of_nonneg_right he (by positivity))) hl hu a
  refine (discrepancy_add fun m h => hs.agree m (dyad_band hm.le hl hu h)).trans
    ((add_le_add (hh.trans (add_le_add le_rfl (h₀.error_charge hs.upper))) he').trans_eq ?_)
  ring
end Frame

end
end
end Collisions.Projection

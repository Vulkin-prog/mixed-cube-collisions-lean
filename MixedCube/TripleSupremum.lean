module

public import MixedCube.TripleCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniformity in the endpoints for each signed target -/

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

theorem four : 4 ≤ Y^4 := by
  rw [← Real.rpow_natCast Y 4]
  exact ((h₀.constant (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).weaken h₀.one (by norm_num)).le

theorem eight : 8*(M*N) ≤ Y^4 := by
  rw [← Real.rpow_natCast Y 4]
  exact (((h₀.constant (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).mul h₀.volume h₀.pos).weaken
    h₀.one (by norm_num)).le

theorem factor_one (hu : M^(2/15:ℝ) ≤ U) : 1 ≤ U :=
  (Real.one_le_rpow h₀.mone (by norm_num : (0:ℝ) ≤ 2/15)).trans hu

theorem supported (hU : M^(2/15:ℝ) ≤ U) (hV : M^(2/15:ℝ) ≤ V) (he : U*V = M) :
    support (Y^4) U V N :=
  support_of (zero_le_one.trans (h₀.factor_one hU)) (zero_le_one.trans (h₀.factor_one hV))
    h₀.np.le (by rw [he];exact h₀.eight)

theorem each (hU : M^(2/15:ℝ) ≤ U) (hV : M^(2/15:ℝ) ≤ V) (he : U*V = M)
    (hu : Point U Z u) (hv : Point V Z v) (hg : Point N Z G) (ha : Target Z M N a) :
    ∑ q ∈ moduli a Q, maximum q a (low M) U V N u v G ≤ Z^7 * saved ρ Y := by
  rw [show Z^7 * saved ρ Y = Z^2 * (Z^5 * saved ρ Y) by ring]
  exact cut_triple h₀.four h₀.logs (h₀.supported hU hV he)
    (fun s => h₀.trilinear hU hV he (point_factor hu _ s) (point_factor hv _ s)
      (point_factor hg _ s) ha)
    (mul_nonneg (pow_nonneg h₀.zp.le _) (zero_le_one.trans h₀.price))

theorem spent : Z^7 * saved ρ Y ≤ Y^(2-beta ρ) := by
  have hr := h₀.season.upper
  exact (((h₀.budget.nat 7 h₀.pos).mul (same h₀.pos (2-improved ρ)) h₀.pos).weaken
    h₀.one (by unfold beta improved loss room;linarith)).le

theorem sum_over {S : Finset ℤ}
    (hU : M^(2/15:ℝ) ≤ U) (hV : M^(2/15:ℝ) ≤ V) (he : U*V = M)
    (hu : Point U Z u) (hv : Point V Z v) (hg : Point N Z G)
    (hs : ∀ a ∈ S, Target Z M N a) :
    ∑ q ∈ box Q, ∑ a ∈ S with IsCoprime (q:ℤ) a, maximum q a (low M) U V N u v G ≤
      S.card * (Z^7 * saved ρ Y) := by
  simp only [sum_filter]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => Z^7 * saved ρ Y) ?_).trans_eq (by simp)
  intro a ha
  rw [← sum_filter]
  exact h₀.each hU hV he hu hv hg (hs a ha)

end Frame

end
end
end Collisions.Projection

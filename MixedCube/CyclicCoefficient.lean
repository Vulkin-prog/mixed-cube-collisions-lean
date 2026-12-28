module

public import MixedCube.SpectralProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Bounding every cyclic Fourier coefficient by the U³ norm -/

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

open Spectrum
variable [NeZero p]

theorem sum_u (F : ZMod p → ℂ) : ‖∑ z, F z‖ ≤ (p:ℝ)*gowersNorm 3 F := by
  let T (a x : ZMod p) := F (a+x)
  have he (x : ZMod p) : ∑ a, T a x = ∑ a, F a :=
    Fintype.sum_equiv (Equiv.addRight x) _ _ fun _ => rfl
  have hc : gowersNorm 3 (fun _ : ZMod p => ∑ z, F z) = ‖∑ z, F z‖ := by
    simpa only [mul_one,gowersNorm_const_one] using
      gowersNorm_const_mul 2 (∑ z, F z) (fun _ : ZMod p => 1)
  have hv (a) : gowersNorm 3 (T a) = gowersNorm 3 F := gowersNorm_translate 3 F a
  simpa only [show 2+1 = (3:ℕ) by rfl,he,hc,hv,sum_const,card_univ,ZMod.card,nsmul_eq_mul] using
    (gowersNorm_sum 2 T)

theorem ft_u (F : ZMod p → ℂ) (z : ZMod p) : ‖ft F z‖ ≤ gowersNorm 3 F := by
  have he := sum_u (fun x => wave (-z) x * F x)
  rw [gowersNorm_mul_character 1 (wave (-z)) F (wave_shift _) (wave_norm _)] at he
  rw [ft,Fintype.expect_eq_sum_div_card,ZMod.card,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast NeZero.pos p : (0:ℝ) < p),mul_comm]
  simpa only [wave_neg,mul_comm (star (wave z _))] using he

theorem read_shift (F : ZMod p → ℂ) (J : Finset ℕ) (ξ : ℝ) :
    ∑ m ∈ J, Central.sampled F m * phase (-ξ*m) =
      ∑ z, ft F z * ((p:ℂ)*conj (FreeNumerator.waveWeight p ξ J z.val)) := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have hx (z : ZMod p) : (p:ℂ)*conj (FreeNumerator.waveWeight p ξ J z.val) =
      ∑ m ∈ J, wave z m * phase (-ξ*m) := by
    rw [FreeNumerator.waveWeight,map_mul,map_inv₀,map_natCast,mul_inv_cancel_left₀ hp,map_sum]
    refine sum_congr rfl fun m _ => ?_
    have he : wave z m = phase (m*((z.val:ℝ)/p)) := by
      simpa only [Int.cast_natCast,frac,additive,phase] using wave_frac z (m:ℤ)
    rw [← FreeNumerator.phase_neg,he,← FreeNumerator.phase_add]
    congr 1
    ring
  simp only [hx,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,inversion,Central.sampled]

end
end
end Collisions.Projection

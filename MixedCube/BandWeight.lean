module

public import MixedCube.Profiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The height coefficient and its weighted mass -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}


def weight (Y : Series ι) (W : ℝ → ℂ) (T : ℝ) (s : Band) (t : ℝ) :=
  W (t/T) * (ratioPhi s * conj (gauss s)) * spectral Y s t

theorem weight_cont (hw : Continuous W) (Y : Series ι) (T : ℝ) (s : Band) :
    Continuous (weight Y W T s) := by
  exact Continuous.mul (by fun_prop) (spectral_continuous Y s)

theorem weight_eq (hr : 0 < s.1) (Y : Series ι) (W : ℝ → ℂ) (T t : ℝ) :
    weight Y W T s t =
      W (t/T)*ratioPhi s*∑ i ∈ Y.support, Y.amount i/(Y.place i:ℂ) *
        conj (profile s (Y.place i))*additive (-(t*log (Y.place i))) := by
  simp only [profile_eq hr,weight,spectral,map_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem weight_score (hr : 0 < s.1) (Y : Series ι) (W : ℝ → ℂ) (T t : ℝ) (z : ℕ) :
    weight Y W T s t * profile s z =
      W (t/T)*density s*spectral Y s t*score s z := by
  rw [profile_eq hr,weight,density_eq hr]
  ring

def massAt (Y : Series ι) (W : ℝ → ℂ) (T H : ℝ) (r d : ℕ) : ℝ :=
  √(r:ℝ) * ∑ f ∈ group d, amount H (weight Y W T (r,f))

theorem mass_nn (Y : Series ι) (W : ℝ → ℂ) (T H : ℝ) (r d : ℕ) :
    0 ≤ massAt Y W T H r d :=
  mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun _ _ => amount_nn ..)

theorem mass_bound (hw : Continuous W) (hK : ∀ t, ‖W t‖ ≤ K)
    (hr : 0 < r) (hd : ((r*d).divisors.card:ℝ) ≤ D) (Y : Series ι) (T H : ℝ) :
    massAt Y W T H r d ≤ K*D*raw Y r d H := by
  have hh := (norm_nonneg _).trans (hK 0)
  rw [massAt,raw,mul_sum,mul_sum]
  refine sum_le_sum fun f hf => ?_
  have hD : ((levelOf (r,f)).divisors.card:ℝ) ≤ D := by
    simpa only [levelOf,mem_group.mp hf] using hd
  have he : ∀ t, ‖W (t/T) * (ratioPhi (r,f) * conj (gauss (r,f)))‖ ≤
      K * (D*(1/√(r:ℝ))) := by
    intro t
    rw [norm_mul,norm_mul,RCLike.norm_conj,gauss_norm hr]
    exact mul_le_mul (hK _) (mul_le_mul_of_nonneg_right (ratio_le hr hD) (by positivity))
      (by positivity) hh
  exact (mul_le_mul_of_nonneg_left (amount_product (by fun_prop)
    (spectral_continuous Y (r,f)) he H) (Real.sqrt_nonneg r)).trans_eq (by field_simp)

end
end
end Collisions.Mass

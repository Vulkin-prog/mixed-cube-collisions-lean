module

public import MixedCube.TailNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The two eighth-power savings multiply on the discarded region -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Peaks Shifts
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


theorem eventual_cutoff (hw : Arc.Windows W Ψ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, Cutoff Ψ (X^ε) := by
  obtain ⟨L,hl⟩ := hw.toTests.cutoff
  filter_upwards [(tendsto_rpow_atTop he).eventually (eventually_ge_atTop L)] with X hx
  exact ⟨hl.positive.trans hx,hl.support,fun y => (hl.bounded y).trans hx,
    fun x y => (hl.lip _ _).trans (mul_le_mul_of_nonneg_right hx (abs_nonneg _))⟩

theorem product_fee (hr : 0 < r) (hd : 0 < d) (hz : 1 ≤ Z) (hD : 4 ≤ D)
    (ht : t ∉ keep Z r d) (hf : 0 ≤ A) (hv : 0 ≤ H)
    (ha : A * (1+|t|) ≤ D^11) (hb : H ≤ 4*D^11/((r:ℝ)^2*d)) :
    A * H ≤ D^23/Z := by
  have hp := zero_lt_one.trans_le hz
  have hh : Z ≤ (r:ℝ)^2*d*(1+|t|) := le_of_lt (not_le.mp ht)
  have he : 0 < D := by linarith
  rw [le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hf hv)).trans ?_
  have hw := (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2*d)).mp hb
  calc
    _ = A * (1+|t|) * (H * ((r:ℝ)^2*d)) := by ring
    _ ≤ D^11 * (4*D^11) := mul_le_mul ha hw (by positivity) (by positivity)
    _ ≤ _ := by
      exact le_trans (le_of_eq (by ring : D^11 * (4*D^11) = 4*D^22))
        ((mul_le_mul_of_nonneg_right hD (by positivity)).trans_eq (by ring))

variable (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)
    (hX : 10^26 ≤ X) (hΨ : Cutoff Ψ D)

include h hC hX hΨ

theorem arch_cube [NeZero p] (ht : |t| ≤ 100*B) :
    gowersNorm 3 (archTerm p X Ψ t)^8*(1+|t|) ≤ D^11 := by
  have hd := hC.pos
  have hx : 0 < X := by linarith
  have he : archTerm p X Ψ t = fun x => (D:ℂ)*Mellin.twist t (sampled p Ψ D X) x := by
    funext x
    unfold archTerm Mellin.twist sampled
    field_simp
  have hh := uniform_height (hΨ.window hx h.lo h.hi).1 hC.big hC.log
    (height_room h.size h.sixth hX h.lo ht)
  rw [he,scale_eighth,Complex.norm_real,Real.norm_of_nonneg hd.le,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ D^8)).trans_eq (by ring)

theorem tail_member [NeZero p] [NeZero q] (hz : 1 ≤ Z)
    (hr : r ∈ Icc 1 ⌊B⌋₊) (hd : d ∈ Icc 1 ⌊B/r⌋₊) (hq : r*d ∣ q)
    (hf : f ∈ group d) (ht : |t| ≤ 100*B) (ht' : t ∉ keep Z r d) :
    (fun z => ((Separate.fee r:ℂ)⁻¹) * atom p X Ψ (r,f) t z) ∈
      factors X B C 1 (cubeCost p q (D^23/Z)) (r*d) := by
  have hm := mem_group.mp hf
  subst d
  have hk := (mem_Icc.mp (row_pos hr hd)).2
  have hp := (mem_Icc.mp hr).1
  have hd' := (mem_Icc.mp hd).1
  have he : (f.modulus.divisors.card:ℝ) ≤ D :=
    hC.div _ (mem_Icc.mpr ⟨hd',(mem_Icc.mp hd).2.trans (row_cap hr)⟩)
  let _ : NeZero (levelOf (r,f)) := ⟨(Nat.mul_pos hp hd').ne'⟩
  have hq' : levelOf (r,f) ∣ q := hq
  have hb : (levelOf (r,f):ℝ) ≤ B := (Nat.le_floor_iff (zero_le_one.trans h.size)).mp hk
  refine ⟨archTerm p X Ψ t, rescaled (periodicProfile hq') r,hC.uniform _ ht,
    (lift_pure hq' (gaussWave_pure (lifted _) hb)).shrink hp,?_,?_⟩
  · exact product_fee hp hd' hz (by linarith [hC.big]) ht' (by positivity) (by positivity)
      (arch_cube h hC hX hΨ ht) (normalized_cube hq' hp (hC.div r hr) he)
  intro x
  simp only [rescaled,periodic_nat,Mass.atom]
  ring

end
end
end Collisions.Mass

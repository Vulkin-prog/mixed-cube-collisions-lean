module

public import MixedCube.LowWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The short model is independent of every admissible outer window -/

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


def short (p : ℕ) (X Z U V : ℝ) (a b : ℤ → ℂ) (Ψ : ℝ → ℂ) :=
  synthesis p (input U V a b) X Z (fun _ => 1) (fun _ => 1) Ψ (keep Z)

theorem low_equal (ha : safe Z τ) (hw : Arc.plateau W) (hr : 0 < r) (hd : 0 < d)
    (X : ℝ) (Y : Series ι) (Ψ : ℝ → ℂ) (x : ZMod p) :
    component p Y X (τ (r*d)) W Ψ (keep Z r d) r d x =
      component p Y X 1 (fun _ => 1) Ψ (keep Z r d) r d x := by
  refine sum_congr rfl fun f _ => setIntegral_congr_fun (measurable_keep ..) fun t ht => ?_
  simp only [weight,safe_flat ha hw hr hd ht]

theorem low_empty (hr : 0 < r) (hd : 0 < d) (hk : ¬r*d ≤ ⌊Z⌋₊)
    (X T : ℝ) (Y : Series ι) (W Ψ : ℝ → ℂ) (x : ZMod p) :
    component p Y X T W Ψ (keep Z r d) r d x = 0 := by
  have he : keep Z r d = ∅ := Set.eq_empty_of_forall_notMem fun _ ht => hk (low_level hr hd ht)
  simp [component,he]

theorem short_eq (ha : safe Z τ) (hw : Arc.plateau W) (hb : Z ≤ B) (X U V : ℝ)
    (a b : ℤ → ℂ) (Ψ : ℝ → ℂ) (x : ZMod p) :
    synthesis p (input U V a b) X B τ W Ψ (keep Z) x = short p X Z U V a b Ψ x := by
  have he := Nat.floor_mono hb
  unfold short synthesis
  symm
  refine Eq.trans ?_ (sum_subset (Icc_subset_Icc_right he) ?_)
  · refine sum_congr rfl fun r hr => ?_
    have hp := (mem_Icc.mp hr).1
    have hu := Nat.floor_mono (div_le_div_of_nonneg_right hb (Nat.cast_nonneg r))
    refine Eq.trans ?_ (sum_subset (Icc_subset_Icc_right hu) ?_)
    · exact sum_congr rfl fun d hd => (low_equal ha hw hp (mem_Icc.mp hd).1 ..).symm
    intro d hd hk
    exact low_empty hp (mem_Icc.mp hd).1
      (fun hl => hk (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(factor_floor hp).mp hl⟩)) ..
  intro r hr hn
  refine sum_eq_zero fun d hd => ?_
  exact low_empty (mem_Icc.mp hr).1 (mem_Icc.mp hd).1 (fun hl => hn (mem_Icc.mpr
    ⟨(mem_Icc.mp hr).1,(Nat.le_mul_of_pos_right _ (mem_Icc.mp hd).1).trans hl⟩)) ..

theorem atom_cont (X : ℝ) (Ψ : ℝ → ℂ) (s : Band) (x : ZMod p) :
    Continuous (fun t => atom p X Ψ s t x) := by
  unfold atom archTerm additive
  fun_prop

theorem tail_eq (ha : safe Z τ) (hw : Arc.Windows W Ψ) (hb : Z ≤ B) (X U V : ℝ)
    (a b : ℤ → ℂ) (p : ℕ) :
    synthesis p (input U V a b) X B τ W Ψ (tail Z τ) =
      synthesis p (input U V a b) X B τ W Ψ (allTimes τ) - short p X Z U V a b Ψ := by
  funext x
  rw [Pi.sub_apply,← short_eq ha hw.flat hb]
  unfold synthesis component tail
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun r hr => sum_congr rfl fun d hd => sum_congr rfl fun f _ => ?_
  exact setIntegral_sdiff (measurable_keep ..)
    ((weight_cont hw.smooth.continuous _ _ _).mul (atom_cont _ _ _ x)).integrableOn_Icc
    (safe_keep ha (mem_Icc.mp hr).1 (mem_Icc.mp hd).1)

end
end
end Collisions.Mass

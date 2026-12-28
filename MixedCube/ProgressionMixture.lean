module

public import MixedCube.ProgressionExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Passing a conductor slice to the mixed fourth-moment theorem -/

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


def valid (p : ℕ) (X B C : ℝ) (Ψ : ℝ → ℂ) :=
  ∀ t : ℝ, |t| ≤ 100*B → Sample X C (slope X B) 68 (archTerm p X Ψ t)

theorem sample_valid [NeZero p] (hw : Arc.Windows W Ψ) (hx : 136 < X)
    (hp : 4000*X ≤ p) (hB : 1 ≤ B) (hc : 1 ≤ C) (hr : ∀ j ≤ 68, Regular Ψ j C) :
    valid p X B C Ψ := fun t ht =>
  (bump_windows hw).sample (by linarith) (by linarith) (by norm_num;linarith)
    (zero_le_one.trans hc) hr (by linarith)

theorem time_upper (hb : 1 ≤ B) (hr : 0 < r) (hd : 0 < d) :
    largeTime B r d ≤ 100*B := by
  have he : (1:ℝ) ≤ ((r*d:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hr hd
  exact div_le_self (by linarith) he

theorem entry_amount (hr : 0 < r) (hl : 0 < l) (hw : Continuous W) (Y : Series ι)
    (T : ℝ) (f : Frequency) :
    amount T (fun t => weight Y W T (r,f) t * entry l (r,f)) ≤
      √(r:ℝ)*amount T (weight Y W T (r,f)) := by
  simp_rw [mul_comm _ (entry l (r,f))]
  exact amount_product continuous_const (weight_cont hw _ _ _) (fun _ => entry_norm hr hl) _

theorem part_mixture [NeZero p] [NeZero q] (hs : valid p X B C Ψ) (hw : Continuous W)
    (hT : T ≤ 100*B) (hq : l*d ∣ q) (hk : ((l*d:ℕ):ℝ) ≤ B)
    (hr : 0 < r) (hl : 0 < l) (Y : Series ι) :
    Mixture (factors X B C l (maskCost p q l) d) (massAt Y W T T r d)
      (partAt p Y X T W Ψ r l d) := by
  let _ : NeZero l := ⟨hl.ne'⟩
  let b f t := weight Y W T (r,f) t * entry l (r,f)
  refine mixture_sum (group d) (fun f z => ∫ t in Mellin.window T, b f t *
    maskedTerm p X Ψ l f t z) (fun f => amount T (b f)) (fun f hf => ?_) ?_
  · refine mixture_integral (b := b f) (f := maskedTerm p X Ψ l f)
      ((weight_cont hw _ _ _).mul continuous_const).integrableOn_Icc
      (fun z => (entry_cont hw ..).integrableOn_Icc) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Mellin.window T) measurableSet_Icc]
      with t ht
    have hm := mem_group.mp hf
    rw [← hm] at hk hq ⊢
    exact term_member hq hk (hs _ ((mem_time.mp ht).trans hT))
  rw [massAt,mul_sum]
  exact sum_le_sum fun f _ => entry_amount hr hl hw _ _ _

end
end
end Collisions.Mass

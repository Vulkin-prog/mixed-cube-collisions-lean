module

public import MixedCube.AdditiveEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # A hybrid sieve with just one conductor -/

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


theorem group_values (hd : 0 < d) (H : (ℕ → ℂ) → ℝ) :
    ∑ f ∈ group d, H f.value =
      ∑ u : Characters (fun _ : Unit => d), H (values (fun _ : Unit => d) u) := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [sum_group hd,Fintype.sum_sigma,Fintype.sum_unique]
  rfl

theorem single_local (hd : 0 < d) : LocalSieve (group d) Frequency.value d := by
  let : NeZero d := ⟨hd.ne'⟩
  have h := local_fixed (fun _ : Unit => 1) (fun _ _ _ => Subsingleton.elim _ _)
    (le_refl (1:ℝ)) (by norm_num) d univ
  rw [show (fun _ : Unit => 1*d) = fun _ : Unit => d from funext fun _ => Nat.one_mul _] at h
  simp only [one_mul,one_pow] at h
  refine ⟨by exact_mod_cast hd,?_,?_⟩
  · intro f i j
    simp only [Frequency.value,Nat.cast_mul,map_mul]
  intro s N q hn hs a
  rw [group_values hd (fun y => ‖∑ j ∈ s, a j * y j‖^2)]
  exact h.bound hn hs a

theorem block_grid (hi : Block I L) (hl : 0 < L)
    (hp : LocalSieve P Frequency.value D) (hj : 0 < J) :
    SieveBound (heights J ×ˢ P) I (film Frequency.value)
      (hybridConstant*(J*D+2*L)) := by
  have h : Within I (2*L) := by
    intro i hi'
    obtain ⟨ha,hb⟩ := hi i hi'
    exact ⟨by exact_mod_cast hl.trans ha,hb⟩
  apply hp.hybrid (x := log L) hj (by positivity) h
  intro i hi'
  obtain ⟨ha,hb⟩ := hi i hi'
  have hu := Real.log_le_log (hl.trans ha) hb
  rw [Real.log_mul (by norm_num) hl.ne'] at hu
  unfold PrimeVariance.Height.point
  constructor
  · linarith [Real.log_le_log hl ha.le]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

end
end
end Collisions.Mass

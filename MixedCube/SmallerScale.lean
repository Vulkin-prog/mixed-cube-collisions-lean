module

public import MixedCube.WitnessGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Applying the collision bound at the actual reciprocal density -/

namespace Collisions.Cube
open Finset Complements Rows Amplification Sampling.Cubes Spectrum Products Insertion
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}
  {m n i j k v r s : ℤ} {S : Finset ℤ}

variable {p : ℕ} [NeZero p] {h y l t x : ZMod p} {F G : ZMod p → ℂ}
  {H : Finset (ZMod p)} {ξ : ZMod p → ZMod p}


theorem scale_down (h : Graph.Scale M N R T) (ha : 1 ≤ A) (hr : A ≤ R) :
    Graph.Scale M N A T := by
  have := h.tp
  refine ⟨h.big,ha,h.order,?_,?_,?_,h.budget,h.log⟩
  · exact le_trans (by gcongr) h.left
  · exact le_trans (by gcongr) h.right
  · exact le_trans (by gcongr) h.full

omit [NeZero p] in
theorem limits_down (h : Graph.Scale M N A T) (hp : Labels.Limits M N R T p) :
    Labels.Limits M N A T p := by
  refine ⟨h.m1,h.n1,?_,Labels.limits_upper h,Labels.limits_small h,?_,hp.big,hp.pos,
    hp.upper,hp.lower,hp.log,hp.powers,hp.budget,hp.layers⟩
  all_goals exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one) (one_le_pow₀ h.density)

theorem local_density (hm : 0 < M) (hr : 0 < R) (he : M^2/R < X)
    (hu : X ≤ 24*M^2) (hd : 1 ≤ R) :
    ∃ A : ℝ, 1 ≤ A ∧ A ≤ R ∧ M^2/A ≤ X ∧ X ≤ 24*M^2/A := by
  have hx : 0 < X := lt_trans (by positivity) he
  by_cases hh : M^2 ≤ X
  · exact ⟨1,le_rfl,hd,by rwa [div_one],by rwa [div_one]⟩
  refine ⟨M^2/X,(one_le_div hx).mpr (by linarith),
    (div_le_iff₀ hx).mpr (by linarith [(div_lt_iff₀ hr).mp he]),?_,?_⟩
  · field_simp
    exact le_rfl
  · field_simp
    norm_num

end
end
end Collisions.Cube

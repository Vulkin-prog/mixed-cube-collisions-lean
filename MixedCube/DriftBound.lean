module

public import MixedCube.DriftVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Two-sided Lipschitz bound for the full displacement -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {E T C A Q O α β γ : ℝ} {w : Point} {D₀ k₀ : ℤ} {b₁ b₂ : Frame p}
  {l : Fin 4 → Point} {G : Data d 4} {Ψ : Point → ℂ} {s : Finset (Frame p)}
    {t : Finset Point}

theorem drift₁ (hf : b₁.Fits M) (hx : 0 < size x) (hy : 0 < size y) (hz : 0 < size z) :
    |drift b₁ x z - drift b₁ y z| ≤ 16*M*size (x-y)/(size x*size y*size z) := by
  rw [drift_left hx hy hz]
  exact drift_reduce hx hy hz ((det_bound (diff_size ..) (hf.pull le_rfl)).trans_eq (by ring))

theorem drift₂ (hf : b₁.Fits M) (hx : 0 < size x) (hy : 0 < size y) (hz : 0 < size z) :
    |drift b₁ z x - drift b₁ z y| ≤ 16*M*size (x-y)/(size x*size y*size z) := by
  rw [drift_right hx hy hz]
  exact drift_reduce hx hy hz ((det_bound le_rfl (hf.pull (diff_size ..))).trans_eq (by ring))

theorem drift_bound (hf : b₁.Fits M) (hm : 0 < M) (ht : 0 < T)
    (hu : T ≤ size (b₁.apply x)) (hv : T ≤ size (b₁.apply y))
    (hw : size (x-y) ≤ W) :
    |drift b₁ x (b₁.apply x) - drift b₁ y (b₁.apply y)| ≤ 128*M^3*W/T^3 := by
  have hw' := (size_nonneg _).trans hw
  have hx : T/(2*M) ≤ size x := by rw [div_le_iff₀ (by positivity),mul_comm];exact hu.trans (hf.image le_rfl)
  have hy : T/(2*M) ≤ size y := by rw [div_le_iff₀ (by positivity),mul_comm];exact hv.trans (hf.image le_rfl)
  have hx' := lt_of_lt_of_le (by positivity) hx
  have hy' := lt_of_lt_of_le (by positivity) hy
  have hz : size (b₁.apply x - b₁.apply y) ≤ 2*M*W := by rw [frame_sub];exact hf.image hw
  refine (abs_sub_le _ (drift b₁ y (b₁.apply x)) _).trans ?_
  have h₀ := ht.trans_le hu
  have h₁ := drift₁ hf hx' hy' (ht.trans_le hu)
  have h₂ := drift₂ hf (ht.trans_le hu) (ht.trans_le hv) hy'
  have ha := mul_le_mul (mul_le_mul hx hy (by positivity) hx'.le) hu ht.le (by positivity)
  have hb := mul_le_mul (mul_le_mul hu hv ht.le (ht.trans_le hu).le) hy
    (by positivity) (mul_nonneg (ht.trans_le hu).le (ht.trans_le hv).le)
  refine (add_le_add (h₁.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ha)))
    (h₂.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity))
      ((by positivity : 0 ≤ T*T*(T/(2*M))).trans hb)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hb)))).trans_eq ?_
  field_simp
  ring

end
end
end Collisions.Axes

module

public import MixedCube.ModeBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Lemma 10.1 for a Lipschitz annular weight and arbitrary coherent complements -/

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

variable {ρ : Residue d} {u₁ u₂ : Residue p} {A₁ A₂ : Fin 4 → Point}
    {f₁ f₂ : Fin 4 → ℤ → ℂ} {c : ZMod p} {ω : Residue d → ℂ}

variable [Fact p.Prime] [NeZero d]

omit [Fact p.Prime] [NeZero d] in
theorem choose_bands (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∃ (W : ℝ) (n : ℕ), 1 ≤ W ∧ W^n = L^5 ∧
      200000000*((n:ℝ)+1)*W^2 ≤ L^δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (10/δ)
  have hp : (0:ℝ) < n := lt_trans (by positivity) hn
  have he : 5/(n:ℝ)*↑(2:ℕ) < δ := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
    push_cast
    linarith [(div_lt_iff₀ hδ).mp hn]
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_rpow_dominates (200000000*((n:ℝ)+1)) he] with L hl hh
  refine ⟨L^(5/(n:ℝ)),n,Real.one_le_rpow hl (by positivity),?_,?_⟩
  · rw [← Real.rpow_mul_natCast (zero_le_one.trans hl),div_mul_cancel₀ _ hp.ne']
    norm_num
  · rwa [← Real.rpow_mul_natCast (zero_le_one.trans hl)]

theorem mode_bound (hp : PrimeBand L p) (hS : Scaled G L T R H U)
    (hv : Valid G p U) (hΨ : Annular T R H Ψ)
    (hw : 1 ≤ W) (hn : W^n = L^5) :
    ‖total G Ψ R‖ ≤ 200000000*((n:ℝ)+1)*W^2*aim p R (mass G) := by
  refine le_trans (finite_mode hv hΨ (Scaled.fits_period hp hS) n hw ?_)
    (bill_price hp (mass_pos G) R hw hn)
  intro J hj hj'
  exact scaled_motion hp hS hj (hj'.trans_eq hn)

omit [Fact p.Prime] [NeZero d] in
theorem lemma_10_1 (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ {p d : ℕ} [Fact p.Prime] [NeZero d] {G : Data d 4}
        {T R H U : ℝ} {Ψ : Point → ℂ},
      PrimeBand L p → Scaled G L T R H U → Valid G p U → Annular T R H Ψ →
      ‖total G Ψ R‖ ≤ L^δ *
        (R^2*((p:ℝ)^(-(1/256:ℝ)) * ((∑ α, ‖G.A α‖)/(d:ℝ)^2) + 1/√(p:ℝ))) := by
  filter_upwards [choose_bands hδ] with L he p d hp hd G T R H U Ψ hb hs hv hw
  obtain ⟨W,n,hW,hn,ht⟩ := he
  exact (mode_bound hb hs hv hw hW hn).trans
    (mul_le_mul_of_nonneg_right ht (aim_nonneg p R (mass_pos G)))

end
end
end Collisions.Axes

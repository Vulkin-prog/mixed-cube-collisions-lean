module

public import MixedCube.BandPeriodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting points on every line with the periodic density -/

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
theorem red_pair (hd : d.Coprime p) (h₁ : red d x = red d y) (h₂ : red p x = red p y) :
    red (d*p) x = red (d*p) y := by
  have hh (i j : ℤ) (hx : (i:ZMod d) = j) (hy : (i:ZMod p) = j) :
      (i:ZMod (d*p)) = j := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Nat.cast_mul]
    exact hd.isCoprime.mul_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp hx)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp hy)
  exact Prod.ext (hh _ _ (congrArg Prod.fst h₁) (congrArg Prod.fst h₂))
    (hh _ _ (congrArg Prod.snd h₁) (congrArg Prod.snd h₂))

theorem line_slice (hR : (d:ℝ)*p ≤ R) (hd : d.Coprime p)
    (B : Frame p) (ρ : Residue d) :
    (((B.points (square R)).filter (fun x => red d x = ρ)).card:ℝ) ≤
      9*R^2/((d:ℝ)^2*p) := by
  let t := (B.points (square R)).filter (fun x => red d x = ρ)
  have he : Amplification.Ways t (red p) p := by
    let s := (univ : Finset (ZMod p)).image (fun c => c • red p B.b)
    have ht : s.card ≤ p := card_image_le.trans (by rw [card_univ,ZMod.card])
    refine Amplification.ways _ (Nat.cast_le.mpr ht) ?_
    intro x hx
    obtain ⟨c,hc⟩ := proportional B.prim.red_ne (Frame.mem_points.mp (mem_filter.mp hx).1).2
    exact mem_image.mpr ⟨c,mem_univ _,hc.symm⟩
  have hp := (Fact.out : p.Prime).pos
  have h := NeZero.pos d
  refine le_trans (Column.by_fibres he (by positivity : 0 ≤ 9*R^2/((d*p:ℕ):ℝ)^2) ?_) ?_
  · intro j hj S hS he'
    have hm : S ⊆ slice R (red (d*p) j) := by
      intro i hi
      obtain ⟨ha,hb⟩ := mem_filter.mp (hS hi)
      exact mem_filter.mpr ⟨(Frame.mem_points.mp ha).1.1,red_pair hd
        (hb.trans (mem_filter.mp hj).2.symm) (he' i hi)⟩
    exact (Nat.cast_le.mpr (card_le_card hm)).trans
      (slice_count (Nat.mul_pos h hp) (by rwa [Nat.cast_mul]) _)
  · rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)

theorem one_output (hR : (d:ℝ)*p ≤ R) (hd : d.Coprime p)
    (hΨ : Annular T R H Ψ) (B : Frame p) (G : Data d 4) :
    ‖∑ x ∈ B.points (square R), summand G x*Ψ x‖ ≤
      9*R^2/p*mass G := by
  have hp := (Fact.out : p.Prime).pos
  have h := NeZero.pos d
  rw [← sum_fiberwise (B.points (square R)) (red d)]
  refine (norm_sum_le ..).trans ?_
  have he (ρ : Residue d) :
      ‖∑ x ∈ B.points (square R) with red d x = ρ, summand G x*Ψ x‖ ≤
        9*R^2/((d:ℝ)^2*p)*‖G.A ρ‖ := by
    refine le_trans (bounded_sum _ _ _ ?_)
      (mul_le_mul_of_nonneg_right (line_slice hR hd B ρ) (norm_nonneg _))
    intro x hx
    rw [norm_mul,← (mem_filter.mp hx).2]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hΨ.bound _)).trans (summand_le _ _)
  refine (sum_le_sum (fun ρ _ => he ρ)).trans_eq ?_
  rw [← mul_sum,mass]
  field_simp

end
end
end Collisions.Axes

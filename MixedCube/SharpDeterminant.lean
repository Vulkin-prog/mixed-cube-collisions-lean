module

public import MixedCube.ShiftDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Returning to the original strict integral inequalities -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks Axes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}

variable {f : ℝ} {a₁ a₂ : ℝ} {i : Fin F.levels}

variable [NeZero m] {R₀ : Finset (Residue m)} {I₀ : Finset ℤ}
  {j₀ : ZMod m} {τ : Residue m} {v₀ : (ZMod m)ˣ}

variable {W₀ : Point → Point → ℂ} {χ : Point → ℂ}

variable {p₁ : ℕ} [Fact p₁.Prime]

variable [Fact p.Prime]


def edgeCost (F : Tube) (T R E : ℝ) :=
  F.gates.card * (3*E*(18*R*T))

theorem Boundary.count (h : Boundary F Y R E) (hb : Budget Y T) :
    (((slab F R).filter fun z => discrepancy F z.1 z.2 ≠ 0).card:ℝ) ≤
      edgeCost F T R E := by
  let V (b : Gate) := (slab F R).filter fun z => b.near z.1 z.2 E
  refine of_cover V ?_ ?_
  · intro z hz
    obtain ⟨hu,he⟩ := mem_filter.mp hz
    obtain ⟨b,hb,hc⟩ := h.support (mem_slab.mp hu).2.2.2 he
    exact ⟨b,hb,mem_filter.mpr ⟨hu,hc⟩⟩
  intro b hg
  have hr : 1 ≤ R := by linarith [h.room.wide,F.length]
  refine gate_near hb h.scale hr h.side h.nonzero h.height (h.normals b hg).1
    (h.normals b hg).2 ?_ h.thickness (fun _ hz => (mem_filter.mp hz).2)
  intro z hz
  obtain ⟨_,hx,hw,hd⟩ := mem_slab.mp (mem_filter.mp hz).1
  exact ⟨hx.trans h.room.outer,hw,hd⟩

omit [Fact p.Prime] in
theorem Boundary.error (h : Boundary F Y R E) (hb : Budget Y T) (hs : Smooth F L)
    (m : ℕ) [NeZero m] (hw : ∀ x w, ‖W₀ x w‖ ≤ 1) (Q : Quad p) :
    ‖sharpSum F R W₀ Q - (∑ x ∈ visible (square F.outer), fibre F x m W₀ * Q.weight x)‖ ≤
      edgeCost F T R E := by
  rw [shift_cost hs h.room]
  let V := (slab F R).filter fun z => discrepancy F z.1 z.2 ≠ 0
  rw [← sum_subset (show V ⊆ slab F R from filter_subset _ _)
    (fun z hz hn => by
      have he : discrepancy F z.1 z.2 = 0 := by_contra fun he => hn (mem_filter.mpr ⟨hz,he⟩)
      simp [he])]
  refine (norm_sum_le _ _).trans (le_trans ?_ (h.count hb))
  exact (sum_le_sum (g := fun _ => (1:ℝ)) fun z _ => by
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (Q.bound _)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hw _ _)).trans (discrepancy_le ..))).trans_eq (by simp [V])

theorem determinant_bound (rule : ModeRule L T) (ht : 0 ≤ T) (hc : Clearance F Q L p₁ m)
    (hr : stable R₀) (hz : Zero.Ready (Q.multiple c) H F.outer U m n j)
    (hh : Height F n) (hw : Supported R₀ F W₀) (hb : Fourier m W₀ B)
    (hd : Boundary F Y R E) (hV : Budget Y V) (hu : ∀ x w, ‖W₀ x w‖ ≤ 1) :
    ‖sharpSum F R W₀ (Q.multiple c)‖ ≤ edgeCost F V R E +
      B*smoothCost F (Q.multiple c) R₀ p₁ n j L T U :=
  (norm_le_norm_sub_add _ _).trans (add_le_add (hd.error hV hc.smooth m hu _)
    (smoothed rule ht hc hr hz hh hw hb))

end
end
end Collisions.Determinant

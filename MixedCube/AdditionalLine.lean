module

public import MixedCube.DensityLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A spare line among four small slopes -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Fact p.Prime] {F G : ZMod p → ℂ} {Q : Quad p} {s : Finset Point}
  {t : ℝ × ℝ} {u v w l : Residue p} {A : Form} {a₁ a₂ a₃ : Point}

variable {V : Point → ℂ} {i : Fin 4} {A₀ : ℝ × ℝ × ℝ} {h₃ h₄ : ZMod p → ℂ}


theorem line_ne {u v : Residue p} (h : det u v ≠ 0) : u ≠ 0 := by
  rintro rfl; simp [det] at h

theorem off_slope (hu : u ≠ 0) {z : ZMod p} (hz : z ≠ u.2/u.1) :
    det u (1,z) ≠ 0 := by
  simp only [det,mul_one,ne_eq,sub_eq_zero]
  intro he
  by_cases h : u.1 = 0
  · rw [h,zero_mul] at he
    exact hu (Prod.ext h he.symm)
  exact hz ((eq_div_iff h).mpr (by rw [mul_comm,he]))

theorem fresh (hp : 5 ≤ p) (hu : u ≠ 0) (hv : v ≠ 0) (hl : l ≠ 0) :
    ∃ i : ℕ, i < 4 ∧ det u (1,(i:ZMod p)) ≠ 0 ∧ det v (1,(i:ZMod p)) ≠ 0 ∧
      det (1,(i:ZMod p)) l ≠ 0 := by
  let t : Finset (ZMod p) := {u.2/u.1,v.2/v.1,l.2/l.1}
  have ht : t.card ≤ 3 := by
    refine le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) ?_))
    simp
  have hh : ¬ ∀ i ∈ range 4, (i:ZMod p) ∈ t := by
    intro he
    have hc := card_le_card_of_injOn (s := range 4) (t := t) (fun i => (i:ZMod p))
      (fun i hi => he i hi) (by
        intro a ha b hb heq
        have ha' : a < p := (mem_range.mp ha).trans_le (by omega)
        have hb' : b < p := (mem_range.mp hb).trans_le (by omega)
        exact (ZMod.val_natCast_of_lt ha').symm.trans
          ((congrArg ZMod.val heq).trans (ZMod.val_natCast_of_lt hb')))
    rw [card_range] at hc
    omega
  push Not at hh
  obtain ⟨i,hi,he⟩ := hh
  simp [t] at he
  exact ⟨i,mem_range.mp hi,off_slope hu he.1,off_slope hv he.2.1,by
    rw [det_swap];exact neg_ne_zero.mpr (off_slope hl he.2.2)⟩

theorem Chart.extra (hq : Chart Q H) :
    ∃ i : ℕ, i < 4 ∧ Independent (line Q 0) (line Q 1) (1,(i:ZMod p)) (line Q 3) := by
  have hu := hq.indep 0 1 (by decide) (by decide)
  have hv := hq.indep 1 3 (by decide) (by decide)
  have hl := hq.indep 0 3 (by decide) (by decide)
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := fresh hq.prime (line_ne hu) (line_ne hv)
    (line_ne (show det (line Q 3) (line Q 0) ≠ 0 by rw [det_swap];exact neg_ne_zero.mpr hl))
  exact ⟨i,h₁,hu,h₂,h₃,hl,hv,h₄⟩

theorem collapse (hl : det u l ≠ 0) (hw : det w l = 0) :
    ∃ c : ZMod p, ∀ z, dot w z = c * dot l z := by
  refine ⟨det u w / det u l,fun z => ?_⟩
  rw [split_twist hl w z,hw,zero_div,zero_mul,zero_add]

end
end
end Collisions.Zero

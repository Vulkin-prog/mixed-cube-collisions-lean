module

public import MixedCube.ProgressionRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The hyperbola bound for two independently translated residue classes -/

namespace Collisions.Bezout
open Finset Real Filter Residues.Hyperbola
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {q d i j m n r s k u v : ℕ} {a : (ZMod q)ˣ}
    {X Y Z A B C D E H K M N L U V Δ δ σ ε : ℝ} {S T : Finset ℤ}
    {b w x y : ℤ} {P : Finset (ℤ × ℤ)} {ι : Type*}

variable [NeZero q]

theorem completion_bound (hd : 0 < d) (hc : d.Coprime q)
    (hs : Progression d H S) (ht : Progression d K T)
    (hp : P ⊆ S ×ˢ T) (ha : ∀ z ∈ P, (z.1:ZMod q)*(z.2:ZMod q) = a.val)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hx : (q:ℝ)+1+H/d ≤ X) (hy : (q:ℝ)+1+K/d ≤ Y) :
    (P.card:ℝ) ≤ (1+H/d)*(1+K/d)/q + 4*cost q X Y := by
  obtain ⟨i,m,f,hi,hm,hu,hf,h₁⟩ := placement hd hc hs hH
  obtain ⟨j,n,g,hj,hn,hv,hg,h₂⟩ := placement hd hc ht hK
  let w := (ZMod.unitOfCoprime d hc)⁻¹
  let F (z : ℤ × ℤ) := (f z.1,g z.2)
  have he : ((P.image F).card:ℝ) ≤ rectangle i m j n (a*w*w) := by
    refine box_card _ ?_
    intro y hy₁
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy₁
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp (hp hz)
    refine ⟨(h₁ z.1 hz₁).1,(h₂ z.2 hz₂).1,?_⟩
    change (f z.1:ZMod q)*(g z.2:ZMod q) = _
    rw [(h₁ z.1 hz₁).2,(h₂ z.2 hz₂).2,Units.val_mul,Units.val_mul,← ha z hz]
    unfold w
    ring
  rw [card_image_of_injOn (pair_injection hf hg hp)] at he
  exact he.trans ((box_upper hi hj (hm.trans hx) (hn.trans hy) _).trans
    (add_le_add (div_le_div_of_nonneg_right (mul_le_mul hu hv
      (sub_nonneg.mpr (Nat.cast_le.mpr hj)) (by positivity)) (Nat.cast_nonneg _)) le_rfl))

theorem common_cap (hd : 0 < d) (hC : 1 ≤ C) (hH : 0 ≤ H) (h : H ≤ C*q) :
    (q:ℝ)+1+H/d ≤ 3*C*q := by
  have hh : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have ht := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) q) hC
  linarith [div_le_self hH (by exact_mod_cast hd : (1:ℝ) ≤ d)]

end
end
end Collisions.Bezout

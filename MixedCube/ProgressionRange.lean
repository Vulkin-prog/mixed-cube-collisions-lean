module

public import MixedCube.ProgressionSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Fitting a bounded congruence class into a translated natural interval -/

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

theorem placement (hd : 0 < d) (hc : d.Coprime q) (hs : Progression d H S) (hH : 0 ≤ H) :
    ∃ (i m : ℕ) (f : ℤ → ℕ), i ≤ m ∧ (m:ℝ) ≤ q+1+H/d ∧ (m:ℝ)-i ≤ 1+H/d ∧
      Set.InjOn f S ∧ ∀ x ∈ S, f x ∈ Ioc i m ∧
        (f x:ZMod q) = (x:ZMod q)*((ZMod.unitOfCoprime d hc)⁻¹).val := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    refine ⟨0,0,fun _ => 0,le_rfl,?_,?_,by simp,by simp⟩ <;> simp only [Nat.cast_zero,sub_zero] <;> positivity
  let b := S.min' h
  let i := originAt q b (ZMod.unitOfCoprime d hc)
  let m := i+1+⌊H/d⌋₊
  have he : b ∈ S := S.min'_mem h
  have hf (x : ℤ) (hx : x ∈ S) : b ≤ x := S.min'_le x hx
  have hi : (i:ℝ) ≤ q := by exact_mod_cast (ZMod.val_lt (n := q)
    ((b:ZMod q)*((ZMod.unitOfCoprime d hc)⁻¹).val-1)).le
  have hm : (m:ℝ)-i ≤ 1+H/d := by
    unfold m
    push_cast
    linarith [Nat.floor_le (show 0 ≤ H/d by positivity)]
  refine ⟨i,m,loc i d b,by unfold m;omega,by linarith,hm,?_,fun x hx =>
    ⟨loc_range i hd (hf _ hx) (hs x hx b he).1 (hs x hx b he).2,
      loc_cast hd hc (hf _ hx) (hs x hx b he).1⟩⟩
  intro x hx y hy hxy
  have ha := loc_eq i hd (hf x hx) (hs x hx b he).1
  have hb := loc_eq i hd (hf y hy) (hs y hy b he).1
  rw [hxy,hb] at ha
  omega

theorem pair_injection {f g : ℤ → ℕ} (hf : Set.InjOn f S) (hg : Set.InjOn g T)
    (hp : P ⊆ S ×ˢ T) :
    Set.InjOn (fun z : ℤ × ℤ => (f z.1,g z.2)) P := by
  intro x hx y hy h
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp (hp hx)
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp (hp hy)
  exact Prod.ext (hf hx₁ hy₁ (congrArg Prod.fst h)) (hg hx₂ hy₂ (congrArg Prod.snd h))

end
end
end Collisions.Bezout

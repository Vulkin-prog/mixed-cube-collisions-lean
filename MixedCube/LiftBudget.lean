module

public import MixedCube.JointDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Lifts of one class to a product modulus without coprimality -/

namespace Collisions.Second
open Finset Real Filter Complements Plane Rows Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {M₀ D₀ E₀ s₀ h : ℕ} {P : Finset Point} {B₀ : ℝ} {a₁ a₂ : ℤ}

def atMod (M₀ : ℕ) (f : ι → ℤ) (i : ι) := (f i:ZMod M₀)

theorem atMod_iff {f : ι → ℤ} {i j : ι} :
    atMod M₀ f i = atMod M₀ f j ↔ (M₀:ℤ) ∣ f i-f j := by
  rw [eq_comm]
  exact ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _

theorem ways_lifts (f : ι → ℤ) (b : ℤ) (_hm : 0 < M₀) (he : 0 < E₀) (hd : D₀ = M₀*E₀)
    (hs : ∀ i ∈ S, (M₀:ℤ) ∣ f i-b) : Ways S (atMod D₀ f) E₀ := by
  let : NeZero E₀ := ⟨he.ne'⟩
  let q (i : ι) := (f i-b)/(M₀:ℤ)
  let lift (u : ZMod E₀) := ((b+M₀*(u.val:ℤ):ℤ):ZMod D₀)
  have hc : (((univ : Finset (ZMod E₀)).image lift).card:ℝ) ≤ E₀ := by
    exact_mod_cast card_image_le.trans (by simp [ZMod.card])
  refine ways _ hc ?_
  intro i hi
  refine mem_image.mpr ⟨(q i:ZMod E₀),mem_univ _,?_⟩
  have hx : (M₀:ℤ)*q i = f i-b := Int.mul_ediv_cancel' (hs i hi)
  have hy : (E₀:ℤ) ∣ q i-((q i:ZMod E₀).val:ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
  unfold lift
  rw [atMod,ZMod.intCast_eq_intCast_iff_dvd_sub,hd,Nat.cast_mul]
  convert mul_dvd_mul (dvd_refl (M₀:ℤ)) hy using 1
  linear_combination -hx

theorem ways_class (f : ι → ℤ) (hm : 0 < M₀) (he : 0 < E₀) (hd : D₀ = M₀*E₀)
    (hs : ∀ i ∈ S, ∀ j ∈ S, (M₀:ℤ) ∣ f i-f j) :
    Ways S (atMod D₀ f) E₀ := by
  rcases S.eq_empty_or_nonempty with h₀|⟨j,hj⟩
  · simp [h₀,Ways]
  exact ways_lifts f (f j) hm he hd fun i hi => hs i hi j hj

end
end
end Collisions.Second

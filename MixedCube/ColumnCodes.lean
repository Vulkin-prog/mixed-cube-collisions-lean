module

public import MixedCube.MinorSum
public import MixedCube.LineSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Counting the column data at fixed minor -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}


structure Code where
  X : Point
  Z : Point
  d : ℤ
  deriving DecidableEq

def code (w : Stage) (z : Row × Row) : Code := ⟨Xcol z,Zcol w z,minor z⟩

structure Code.Valid (w : Stage) (i : Code) : Prop where
  one : i.X.1 ∈ dyad w.M
  two : i.X.2 ∈ dyad w.M
  band : Row.band w i.Z.1
  det_eq : det i.X i.Z = w.a*i.d
  ne : i.d ≠ 0
  size : |(i.d:ℝ)| ≤ w.Y^20

theorem Live.minor_short (h₁ : Live w G R z₃) (h₀ : Band w G R J) :
    |(minor z₃:ℝ)| ≤ w.L^2 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine (h₁.d_size h₀).trans (le_trans ?_ (h₀.minor_safe (by decide : 1 ≤ 90000)))
  rw [pow_one,← mul_div_assoc,mul_assoc w.x R J]
  gcongr
  exact le_mul_of_one_le_right w.xp.le w.aone

theorem Live.valid (h₁ : Live w G R z₃) (h₀ : Band w G R J) : (code w z₃).Valid w :=
  ⟨h₁.fst.m,h₁.snd.m,h₁.fst.band,h₁.determinant,h₁.dne,
    (h₁.minor_short h₀).trans ((w.yl (by decide)).trans
      (le_self_pow₀ w.yone (by decide)))⟩

variable {I₄ : Finset Code} {i₁ : Code}

theorem count_Z (hi : ∀ i ∈ I₄, i.Valid w) (hm : m ∈ dyad w.M)
    (hx : ∀ i ∈ I₄, i.X.1 = m) (hy : ∀ i ∈ I₄, i.X.2 = n)
    (hd : ∀ i ∈ I₄, i.d = d) :
    (I₄.card:ℝ) ≤ 2*(512*w.L)*(m.gcd n:ℝ) := by
  have he (i) (h : i ∈ I₄) : m*i.Z.2-n*i.Z.1 = w.a*d := by
    simpa only [det,hx i h,hy i h,hd i h] using (hi i h).det_eq
  refine line_spacing (fun i => i.Z.1) (pos_dyad hm) (by linarith [w.lone]) ?_ ?_ ?_
  · intro i hi' j hj
    have := mul_pos w.lp w.mp
    linarith [(hi i hi').band.2,(hi j hj).band.1,
      mul_lt_mul_of_pos_left (mem_dyad.mp hm).1 w.lp]
  · intro i hi' j hj
    exact ⟨i.Z.2-j.Z.2,by linear_combination he j hj - he i hi'⟩
  intro i hi' j hj hij
  change i.Z.1 = j.Z.1 at hij
  have h₂ : i.Z.2 = j.Z.2 :=
    mul_left_cancel₀ (pos_dyad hm).ne' (by linear_combination he i hi' - he j hj + n*hij)
  exact Code.mk.injEq .. |>.mpr ⟨Prod.ext ((hx i hi').trans (hx j hj).symm)
    ((hy i hi').trans (hy j hj).symm), Prod.ext hij h₂,(hd i hi').trans (hd j hj).symm⟩

theorem count_XZ (hi : ∀ i ∈ I₄, i.Valid w) (hd : ∀ i ∈ I₄, i.d = d) :
    (I₄.card:ℝ) ≤ w.x^2*w.M^2*w.L := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine le_trans ?_ (show 6*w.M*(2*w.x*(3*(2*w.M)*(2*(512*w.L)))) ≤ w.x^2*w.M^2*w.L by
    linarith [mul_le_mul_of_nonneg_right (by linarith [w.large] : 73728 ≤ w.x)
      (show 0 ≤ w.x*w.M^2*w.L by positivity)])
  refine by_fibres (dyad_ways _ w.mone (fun i hi' => (hi i hi').one)) (by positivity) ?_
  intro i hi' I hI he
  have hm := (hi i hi').one
  refine variable_gcd w (fun j => j.X.2) (pos_dyad hm)
    ((w.dyad_le w.m_high hm).trans (w.ymono (by decide))) (by positivity) (by positivity) ?_ ?_
  · intro j hj
    have hh := (hi _ (hI hj)).two
    exact ⟨pos_dyad hh,(mem_dyad.mp hh).2⟩
  intro j hj S hS hs
  exact count_Z (fun _ hk => hi _ (hI (hS hk))) hm
    (fun _ hk => he _ (hS hk)) hs (fun _ hk => hd _ (hI (hS hk)))

theorem price_codes (h₀ : Band w G R J) :
    ∑ i ∈ (admitted w G R).image (code w), |(i.d:ℝ)|⁻¹ ≤ w.x^13*w.M^2*w.L := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  let I := (admitted w G R).image (code w)
  have hi (i) (h : i ∈ I) : i.Valid w := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (mem_admitted.mp hz).1.valid h₀
  have hh (d) (h : d ∈ I.image Code.d) : d ≠ 0 ∧ |(d:ℝ)| ≤ w.Y^20 := by
    obtain ⟨i,hi',rfl⟩ := mem_image.mp h
    exact ⟨(hi _ hi').ne,(hi _ hi').size⟩
  have hz := harmonic_minor w _ hh
  refine le_trans ?_ (show 2*w.x^10*(w.x^2*w.M^2*w.L) ≤ w.x^13*w.M^2*w.L by
    linarith [mul_le_mul_of_nonneg_right (by linarith [w.large] : 2 ≤ w.x)
      (show 0 ≤ w.x^12*w.M^2*w.L by positivity)])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (by positivity))
  simpa only [mul_one] using scale_choices (s₀ := I) Code.d (fun d => |(d:ℝ)|⁻¹)
    (fun _ => 1) (fun _ _ => by positivity) (M := w.x^2*w.M^2*w.L)
    (fun i _ S hS hs => by simpa using count_XZ (fun _ hj => hi _ (hS hj)) hs)

end
end
end Collisions.Bilinear

module

public import MixedCube.SwGoLanes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Coprimality on both sides of the switched equation -/

namespace Collisions.Switch
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
variable {A₀ : ℕ × ℕ → ℂ} {χ₀ : ℕ → ℕ → ℂ}
variable {E₀ L₁ : Finset ℕ}
variable {S₄ : ℕ → Finset (ℕ × ℕ)} {A₄ : ℕ → ℕ × ℕ → ℂ}
variable {J₄ : ℕ → ℕ → ℕ → Finset ℕ}
open Marked (invN invN_mul invN_coe spin spin_norm spin_crt spin_replace phase_motion)
open Progressions (Thin)
variable {σ₀ τ₀ a₀' η₀ : ℤ} {b₀' y₁ y₂ y₃ c₂ c₃ t₄ e₃ q₀ q₁ q₂ : ℕ}
variable {F₀ G₀ U₀ V₀ : ℕ → ℂ} {K₀ L₂ R₁ Y₁ N₂ : ℝ}

theorem Differs.congr (h : Differs b c k l q r e σ₀) :
    k*l ≡ b*c [MOD q*r*e] := by
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  exact ⟨σ₀,by rw [show (b:ℤ)*c-k*l = σ₀*q*r*e from h];ring⟩

theorem Differs.units (h : Differs b c k l q r e σ₀) (hc : (b*c).Coprime (k*l)) :
    (b*c).Coprime (q*r*e) ∧ (k*l).Coprime (q*r*e) := by
  have he : (k*l).gcd (q*r*e) = (b*c).gcd (q*r*e) := h.congr.gcd_eq
  have hg := Nat.gcd_dvd_left (k*l) (q*r*e)
  rw [he] at hg
  have ht := Nat.dvd_gcd (Nat.gcd_dvd_left _ (q*r*e)) hg
  rw [hc.gcd_eq_one] at ht
  exact ⟨Nat.eq_one_of_dvd_one ht,he.trans (Nat.eq_one_of_dvd_one ht)⟩

theorem Differs.gate (h : Differs b c k l q r e σ₀) (hc : (b*c).Coprime (k*l))
    (hs : σ₀ ∈ polarity) (hr : 0 < r) (he : 0 < e) (hy : (q:ZMod w) = c*y₁) :
    Gate b w r e l c k (σ₀*y₁) ∧ c.Coprime r ∧ b.Coprime r ∧ l.Coprime (r*e) := by
  obtain ⟨h₁,h₂⟩ := h.units hc
  have hh := (h.meets_iff hs hr he).mpr hy
  simp only [Gate,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_left] at h₁ h₂ hc ⊢
  exact ⟨⟨h₁.2.2,hc.2.2,hc.1.2.symm,hh⟩,h₁.1.2.2,h₁.1.2.1,h₂.1.2.2,h₂.2.2⟩

def ratioN (q c w : ℕ) := ((q:ZMod w)*(c:ZMod w)⁻¹).val

theorem ratio_spec (hw : 0 < w) (hc : c.Coprime w) (q : ℕ) :
    ratioN q c w < w ∧ (q:ZMod w) = c * ratioN q c w := by
  have : NeZero w := ⟨hw.ne'⟩
  refine ⟨ZMod.val_lt _,?_⟩
  rw [ratioN,ZMod.natCast_zmod_val,mul_left_comm,ZMod.mul_inv_of_unit _
    ((ZMod.isUnit_iff_coprime ..).mpr hc),mul_one]

theorem ratio_eq (hw : 0 < w) (hc : c.Coprime w) (hy : y₁ < w)
    (he : (q:ZMod w) = c*y₁) : ratioN q c w = y₁ := by
  have hu := (ZMod.isUnit_iff_coprime ..).mpr hc
  have hh := hu.mul_right_inj.mp ((ratio_spec hw hc q).2.symm.trans he)
  exact (Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff ..).mp hh)
    (ratio_spec hw hc q).1 hy)

theorem ratio_unit (hc : c.Coprime w) (he : (q:ZMod w) = c*y₁) :
    q.Coprime w ↔ y₁.Coprime w := by
  rw [← Nat.cast_mul] at he
  rw [Nat.coprime_iff_gcd_eq_one,((ZMod.natCast_eq_natCast_iff ..).mp he).gcd_eq,
    ← Nat.coprime_iff_gcd_eq_one,Nat.coprime_mul_iff_left,and_iff_right hc]

end
end
end Collisions.Switch

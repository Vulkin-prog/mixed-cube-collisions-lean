module

public import MixedCube.TrPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # From the real length to the unrestricted sum of log primes -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)

theorem class_one (hu : 1 ≤ U) : 0 ∈ Classes 1 U := by
  refine mem_classes.mpr ⟨by decide,by decide,1,1,1,dvd_refl 1,by decide,?_,?_,?_⟩
  · simpa using hu
  · exact ⟨by decide,by simpa using hu,by decide,by simpa using hu⟩
  exact ⟨by decide,by rw [Nat.div_one]; exact Subsingleton.elim ..⟩

theorem Control.centre (h₀ : Control X Y U A φ) (hx : Ambient X ε) (hl : 1 ≤ Y)
    (hy : Y ≤ 2*X) (hu : 1 ≤ U)
    (hs : ∀ (y : ℝ) (q c : ℕ), φ₁ y q c = φ y q c - (q.totient:ℂ)⁻¹ * φ y 1 0) :
    Control X Y U (A+(X^ε)^2*X^ε*A) φ₁ := by
  obtain ⟨E,hn,ht,he⟩ := h₀
  have hm : 1 ∈ upto Y := (mem_upto (zero_le_one.trans hl)).mpr ⟨by decide,by simpa using hl⟩
  have hh := (single_le_sum hn hm).trans ht
  have ha := (hn 1 hm).trans hh
  refine Control.perturb (φ:=φ) ⟨E,hn,ht,he⟩ hx hy ha ?_
  intro q hq c _ y h₁ h₂
  rw [hs]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((he 1 hm 0 (class_one hu) y h₁ h₂).trans hh) (by positivity)

def rawTheta (y : ℝ) (q c : ℕ) : ℂ := ↑(theta (slice (upto y) q c) - y/q.totient)

def thetaError (y : ℝ) (q c : ℕ) : ℂ :=
  ↑(theta (slice (upto y) q c) - theta (upto y)/q.totient)

theorem slice_one (I : Finset ℕ) : slice I 1 0 = I := by
  ext n
  simp [slice,Nat.ModEq,Nat.mod_one]

theorem theta_split (y : ℝ) (q c : ℕ) :
    thetaError y q c = rawTheta y q c - (q.totient:ℂ)⁻¹ * rawTheta y 1 0 := by
  simp only [thetaError,rawTheta,slice_one,Nat.totient_one,Nat.cast_one,div_one,
    Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

theorem theta_drop (hu : y ≤ X) (q c : ℕ) :
    ‖rawTheta y q c‖ ≤ ‖psiError y q c‖ + √(energy (upto X) residuePower q) := by
  refine (norm_le_norm_add_norm_sub (psiError y q c) _).trans (add_le_add le_rfl ?_)
  rw [psiError,rawTheta,← Complex.ofReal_sub,sub_sub_sub_cancel_right,
    Complex.norm_real,Real.norm_eq_abs,psi,← power_sum,abs_of_nonneg
      (sum_nonneg fun n _ => residuePower_nn n)]
  exact Real.le_sqrt_of_sq_le (energy_point residuePower_nn (Ioc_subset_Ioc le_rfl (Nat.floor_mono hu)) q c)

theorem Control.drop (h₀ : Control X Y U A psiError)
    (ht : ∑ q ∈ upto Y, √(energy (upto X) residuePower q) ≤ B) :
    Control X Y U (A+B) rawTheta := by
  obtain ⟨E,hn,hs,hh⟩ := h₀
  refine ⟨fun q => E q+√(energy (upto X) residuePower q),
    fun q hq => add_nonneg (hn q hq) (Real.sqrt_nonneg _),?_,?_⟩
  · rw [sum_add_distrib]
    exact add_le_add hs ht
  intro q hq c hc y hl hu
  exact (theta_drop hu q c).trans (add_le_add (hh q hq c hc y hl hu) le_rfl)

theorem theta_saving (hl : 0 < η) (hu : η < 1/19200) : Saving η thetaError := by
  obtain ⟨γ,σ,hg,hs,h⟩ := psi_saving hl hu
  let δ := min (σ/2) (1/30)
  let ε := min (δ/10) (1/10^6)
  have he : 0 < δ := by unfold δ;positivity
  have he' : 0 < ε := by unfold ε;positivity
  refine ⟨γ,δ,hg,he,?_⟩
  filter_upwards [h,power_loss hl hu,ambient_eventually he' (min_le_right ..)] with X hh ht hx
  obtain ⟨hy,hY⟩ := level_range hx.one hl hu
  have hp := hx.xp
  refine ((hh.drop ht).centre hx hy (by linarith) (Real.one_le_rpow hx.one hg.le)
    theta_split).mono le_rfl ?_
  have hd : δ ≤ σ/2 := min_le_left ..
  have hd' : δ ≤ 1/30 := min_le_right ..
  have he'' : ε ≤ δ/10 := min_le_left ..
  have hz := ((hx.pow ε).nat 2 hp).mul (hx.pow ε) hp
  have hb := hx.pair (hx.pow (1-σ)) (hx.pow 0.9)
  exact ((hx.pair hb (hz.mul hb hp)).weaken hx.one (by
    push_cast
    rw [max_eq_right (by linarith),add_comm (ε*2+ε)]
    rcases le_total (1-σ) (0.9:ℝ) with h'|h'
    · rw [max_eq_right h'];linarith
    rw [max_eq_left h'];linarith)).le

end
end
end Collisions.Transfer

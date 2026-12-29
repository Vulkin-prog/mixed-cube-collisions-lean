module

public import MixedCube.TrCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The prime count at all endpoints with one common majorant -/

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

theorem Control.pi (h₀ : Control X Y U A thetaError) : Control X Y U (4*A) piError := by
  obtain ⟨E,hn,hs,hh⟩ := h₀
  refine ⟨fun q => 4*E q,fun q hq => mul_nonneg (by norm_num) (hn q hq),?_,?_⟩
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  intro q hq c hc y hl hu
  have hp (j : ℕ) (hj : j ∈ Ioc 0 ⌊y⌋₊) : ‖∑ n ∈ Ioc 0 j, logSingle q c n‖ ≤ E q := by
    have he := hh q hq c hc j (by positivity)
      (((mem_upto hl).mp hj).2.trans hu)
    rwa [← sum_logSingle,FreeNumerator.upto,Nat.floor_natCast] at he
  have ha := (invLog_samples ⌊y⌋₊).abel (logSingle q c) (hn q hq) hp
  rw [← sum_single,FreeNumerator.upto]
  simpa only [remove_log,show (2:ℝ)*2 = 4 by norm_num,mul_comm (E q)] using ha

theorem pi_saving (hl : 0 < η) (hu : η < 1/19200) : Saving η piError := by
  obtain ⟨γ,σ,hg,hs,h⟩ := theta_saving hl hu
  refine ⟨γ,σ/2,hg,by positivity,?_⟩
  filter_upwards [h,ambient_eventually (by positivity : 0 < min (σ/2) (1/10^6))
    (min_le_right ..)] with X hh hx
  refine hh.pi.mono le_rfl ?_
  exact (((hx.fix (c:=4) (by norm_num) (by norm_num)).mul (hx.pow _) hx.xp).weaken
    hx.one (by linarith [min_le_left (σ/2) ((1:ℝ)/10^6)])).le

end
end
end Collisions.Transfer

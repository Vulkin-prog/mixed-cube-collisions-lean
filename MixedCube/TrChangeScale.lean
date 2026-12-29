module

public import MixedCube.TrDivide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A common control for a divided residue class at either scale -/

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
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}
open FreeNumerator (sum_pos_bound sieve_identity mu_bound split_factors sum_upto_mul upto_pos)
open FreeNumerator.Conduct (lift_sum twistI)
variable {v₃ : ι → ℂ} {b₁ : ι → ℕ} {u₁ : ι → ℕ → ℂ} {ψ₀ : ℕ → ℂ}
open ArithmeticFunction (moebius)
open Terms (Valid)
variable {E₀ : Terms ι} {G : ℕ → Terms ι}

theorem scaled_unit (hq : 0 < q) (hb : b.Coprime q) (hc : c.Coprime q)
    (j d : ℕ) (y : ℝ) :
    scaled j d b y q c = response (divisor j) 1 (y/d/b) q (divided q b c) := by
  rw [response_one hq (divided_unit hq hb hc)]
  exact sum_congr rfl fun n _ => by rw [delta_divided hq hb]

theorem Control.by_division (h₀ : Control (X/d/b) Y ((b:ℝ)*U) B (response (divisor j) 1))
    (hb : 0 < b) (hu : 0 ≤ U) : Control X Y U B (scaled j d b) := by
  obtain ⟨E,hn,hs,hh⟩ := h₀
  refine ⟨E,hn,hs,?_⟩
  intro q hq c hc y hl ht
  have hp := upto_pos hq
  have hi := (mem_classes.mp hc).2.1
  by_cases hk : b.Coprime q
  · rw [scaled_unit hp hk hi]
    refine hh q hq _ (divided_member hp hk hc
      (le_mul_of_one_le_left hu (by exact_mod_cast hb)) le_rfl) _ (by positivity) ?_
    gcongr
  rw [scaled_zero hk hi,norm_zero]
  exact hn q hq

theorem trivial_control (hx : Ambient X ε) (hy : 0 ≤ Y) (hu : Y ≤ X)
    (hh : 0 ≤ H) (ht : H ≤ X) (j : ℕ) (U : ℝ) :
    Control H Y U ((1+(X^ε)^2)*((Y+H*X^ε)*(X^ε)^(2*j))) (response (divisor j) 1) := by
  have hp := hx.xp
  refine ⟨edgeCost H ((X^ε)^(2*j)),fun _ _ => edge_nn hh (by positivity) _,
    sum_edge hx hy hu hh (by positivity),?_⟩
  intro q hq c hc y hl hr
  have hi : span (upto y) H := by
    intro i hi k _
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (((mem_upto hl).mp hi).2.trans hr)
  exact local_price (upto_pos hq) (mem_classes.mp hc).2.1 hh hi (by positivity)
    (u:=fun n => (divisor j n:ℂ)) (fun n hn => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact divisor_bound hx ((((mem_upto hl).mp hn).2.trans hr).trans ht) j) _

end
end
end Collisions.Transfer

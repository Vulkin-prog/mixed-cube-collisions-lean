module

public import MixedCube.TrSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Principal character and the real endpoint in the Mangoldt discrepancy -/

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

def slice (I : Finset ℕ) (q c : ℕ) := I.filter fun n => n ≡ c [MOD q]

def psi (I : Finset ℕ) (q c : ℕ) : ℝ := ∑ n ∈ slice I q c, Λ n

def psiError (y : ℝ) (q c : ℕ) : ℂ := ↑(psi (upto y) q c - y/q.totient)

theorem sum_delta (I : Finset ℕ) (f : Fn) (q c : ℕ) :
    ∑ n ∈ I, (f n:ℂ)*delta q c n =
      ↑(∑ n ∈ slice I q c, f n) - (q.totient:ℂ)⁻¹ * readChar (probe I f) (1:DC q) := by
  simp only [delta,mul_sub,sum_sub_distrib,slice,Complex.ofReal_sum,readChar,probe_apply,
    mul_sum,sum_filter,ZMod.natCast_eq_natCast_iff,mul_ite_zero,mul_one,apply_ite Complex.ofReal,Complex.ofReal_zero]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.Coprime q
  · rw [ite_eq_left hn,MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr hn),mul_one,mul_comm]
  rw [ite_eq_right hn,MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime ..).mp hn),mul_zero,mul_zero]

theorem psi_split (hq : 0 < q) (hc : c.Coprime q) (y : ℝ) :
    psiError y q c = response ArithmeticFunction.vonMangoldt 1 y q c +
      (q.totient:ℂ)⁻¹ * (readChar (probe (upto y) ArithmeticFunction.vonMangoldt) (1:DC q) - y) := by
  rw [response_one hq hc,sum_delta,psiError,psi,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_natCast,div_eq_mul_inv]
  ring

theorem Control.toPsi (h₀ : Control X Y U A (response ArithmeticFunction.vonMangoldt 1))
    (hx : Ambient X ε) (hy : Y ≤ X) (h : SharpTwists (2*X) B) :
    Control X Y U (A+(X^ε)^2*X^ε*(B+1)) psiError := by
  have hb := h.nonneg
  refine h₀.perturb hx (by linarith [hx.xp]) (by positivity) ?_
  intro q hq c hc y hl hu
  rw [psi_split (FreeNumerator.upto_pos hq) (mem_classes.mp hc).2.1]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (pole_error h hx.one hy hq hl hu) (by positivity)

end
end
end Collisions.Transfer

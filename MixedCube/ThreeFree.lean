module

public import MixedCube.UnitTransfer
public import KloostermanComplements.BoxClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Three free intervals and an arbitrary auxiliary weight -/

namespace Collisions.Progressions
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

open Complements.RoughBox
variable {l₁ l₂ l₃ u₁ u₂ u₃ T₀ : ℕ} {I₁ I₂ I₃ : Finset ℕ}


def tripleFree (P : Test) (I J K : Finset ℕ) :=
  combine P (combine (combine (onSet I 1) (onSet J 1)) (onSet K 1))

theorem delta_weight (q c n : ℕ) :
    FreeNumerator.delta q c n = RoughBox.weight c q n := by
  simp only [FreeNumerator.delta,RoughBox.weight,Δ,class_cast,Int.cast_natCast,eq_comm (a:=(c:ZMod q)) (b:=(n:ZMod q)),
    Complex.ofReal_sub,apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one,
    Complex.ofReal_inv,Complex.ofReal_natCast,one_div]

theorem tripleFree_error (hq : 0 < q) (hc : c.Coprime q) (G : ℕ → ℂ) (I J K B : Finset ℕ) :
    error (tripleFree (onSet B G) I J K) 1 q c =
      ∑ n ∈ B, G n * disc c q n I J K := by
  rw [principal hq hc]
  simp only [tripleFree,combine_apply,onSet_apply,Pi.one_apply,one_mul,delta_weight,disc]

theorem tripleFree_raw (h : Comparison C) (hC : 0 ≤ C) (ht : 2 ≤ T₀)
    (hq : 0 < q) (hc : c.Coprime q) (hQ : (q:ℝ) ≤ (T₀:ℝ)^(101/200:ℝ))
    (hprod : u₁*u₂*u₃ ≤ T₀) (hG : ∀ i ∈ I, ‖G i‖ ≤ A)
    (l₁ l₂ l₃ : ℕ) :
    ‖error (tripleFree (onSet I G) (Ioc l₁ u₁) (Ioc l₂ u₂) (Ioc l₃ u₃)) 1 q c‖ ≤
      I.card*(A*(C*(T₀:ℝ)^(493/1000:ℝ))) := by
  rw [tripleFree_error hq hc]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← nsmul_eq_mul,← sum_const (s:=I)]
  refine sum_le_sum fun d hd => ?_
  rw [norm_mul]
  exact mul_le_mul (hG _ hd) (h.bound hC ht hq (by simpa using hc.symm : q.Coprime (c:ℤ).natAbs)
    hQ hprod d l₁ l₂ l₃) (norm_nonneg _) ((norm_nonneg _).trans (hG _ hd))

theorem tripleFree_all (h : Comparison C) (hC : 0 ≤ C) (ht : 2 ≤ T₀)
    (hq : 0 ≤ Q) (hQ : 2*Q ≤ (T₀:ℝ)^(101/200:ℝ))
    (hprod : u₁*u₂*u₃ ≤ T₀) (ha : 0 ≤ A) (hG : ∀ i ∈ I, ‖G i‖ ≤ A)
    (l₁ l₂ l₃ : ℕ) (hw : 1 ≤ W) (hz : ∀ q ∈ box Q, tau q ≤ Z) :
    All (tripleFree (onSet I G) (Ioc l₁ u₁) (Ioc l₂ u₂) (Ioc l₃ u₃)) Q W
      (Z^2*(2*Q*(I.card*(A*(C*(T₀:ℝ)^(493/1000:ℝ)))))) := by
  apply All.transfer _ hw hz
  refine ⟨fun _ => I.card*(A*(C*(T₀:ℝ)^(493/1000:ℝ))),fun _ _ => by positivity,?_,
    fun q hq' c hc => tripleFree_raw h hC ht (in_box hq') hc
      (((inside hq).mp hq').2.trans hQ) hprod hG l₁ l₂ l₃⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (FreeNumerator.card_box hq) (by positivity)

end
end
end Collisions.Progressions

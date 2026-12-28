module

public import MixedCube.ConductorBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Dyadic ranges without losing cancellation between the two lengths -/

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

open FreeNumerator.Conduct (twistI chare chare_nn in_window window one_dyad)
open FreeNumerator (cover cover_mem cover_pos)

theorem cover_charge (P : Test) (W D : ℝ) (q : ℕ) :
    charge P (window W D) q ≤ ∑ R ∈ cover W D, charge P (box R) q := by
  unfold charge
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [pool,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun χ _ => ?_
  split
  next h =>
    have hp := (mem_Ioc.mp (mem_filter.mp h).1).1
    obtain ⟨hl,hh⟩ := (in_window hp).mp h
    obtain ⟨R,hr,hb⟩ := cover_mem hp hl.le hh
    exact le_trans (le_of_eq (ite_eq_left hb).symm)
      (single_le_sum (f:=fun r => if χ.conductor ∈ box r then ‖readChar P χ‖ else 0)
        (fun _ _ => by split <;> positivity) hr)
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem charge_square (hx : Logs X Z) (hq : 0 < Q) (hu : Q ≤ X)
    (I : Finset ℕ) (M N : ℝ) (F G : ℕ → ℂ) :
    (∑ q ∈ box Q, charge (pair M N F G) I q)^2 ≤ (Z^2/Q)^2 *
      ((∑ q ∈ box Q, chare I F (box M) q) * ∑ q ∈ box Q, chare I G (box N) q) := by
  let V q := ∑ χ ∈ pool I q, ‖twistI F (box M) χ‖ * ‖twistI G (box N) χ‖
  have he : ∑ q ∈ box Q, charge (pair M N F G) I q ≤ Z^2/Q * ∑ q ∈ box Q, V q := by
    rw [mul_sum]
    refine sum_le_sum fun q h => ?_
    simp only [charge,pair_char,norm_mul]
    exact mul_le_mul_of_nonneg_right (phi_price hx hq hu h) (by positivity)
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => charge_nn ..) he 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => chare_nn ..) (fun _ _ => chare_nn ..)
      (fun q _ => sum_mul_sq_le_sq_mul_sq (pool I q) _ _)) (sq_nonneg _)

theorem one_length (hx : Logs X Z) (hq : 0 ≤ Q) (hu : Q ≤ X) (hm : 1 ≤ M)
    (hr : 0 < R) (hf : l2 (box M) F ^ 2 ≤ M*A) :
    ∑ q ∈ box Q, chare (box R) F (box M) q ≤ Z^4*Q*(M/R+R)*(M*A) := by
  have hz := hx.pos
  have h := hx.extra (by norm_num : (112:ℝ) ≤ 2^20)
  refine (one_dyad hx hq hu hr (by linarith : 1 ≤ 2*M) F).trans ?_
  refine mul_le_mul ?_ hf (sq_nonneg _) (by positivity)
  calc
    _ = Z^3*Q*(112*(M/R)+32*R) := by field_simp;ring
    _ ≤ Z^3*Q*(Z*(M/R+R)) := by gcongr; nlinarith [show 0 ≤ M/R by positivity]
    _ = _ := by ring

end
end
end Collisions.Progressions

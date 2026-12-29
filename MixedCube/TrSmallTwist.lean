module

public import MixedCube.TrCofactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The low conductor estimate for an arbitrary fixed divisor function -/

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

theorem tuple_twists (hx : Ambient X ε) (hy : Y ≤ X)
    (hj : (j:ℝ) ≤ X^ε) (ht₀ : 0 < t) (ht : t*(j:ℝ) ≤ 1/2) (ht' : t ≤ 1/4) (hn : ν ≤ t/10)
    (he : (2*(j:ℝ)+10)*ε ≤ t/10) :
    TwistBound (divisor j) X Y (X^ν) (X^(1-t/2)) := by
  intro q hq χ hχ hw y hl hu
  have hp := hx.xp
  have hq' := upto_pos hq
  have hq'' := (((mem_upto hp.le).mp (show q ∈ upto X from
    Ioc_subset_Ioc le_rfl (Nat.floor_mono hy) hq)).2)
  change ‖twist _ _ _‖ ≤ _
  rw [divisor_split j (X^t),twist_add]
  have h₁ := before_bound (by positivity : 0 ≤ X^t) hl χ j
  have h₂ := long_twist (by positivity : 0 < X^t) hl hu (by positivity)
    (fun z hz => low_prefix hx hq' hq'' hχ hw hz) (by positivity)
    (fun _ hm => cofactor_bound hx (by positivity : 0 ≤ X^t) hm j)
  refine (norm_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  have hz := hx.pow ε
  have hJ : Cover X (j:ℝ) ε := ⟨by positivity,hj⟩
  have hb : Cover X (√(X^ν)) (ν*(1/2)) := by
    rw [Real.sqrt_eq_rpow]
    exact (hx.pow ν).real (by norm_num) hp
  have hW := hz.mul (hb.mul hz hp) hp
  have hA := hJ.mul (hz.nat (2*j) hp) hp
  have hB := (hx.unit.div (le_refl (X^t)) hp).mul (hA.mul (hx.c2.mul hW hp) hp) hp
  refine ((hx.pair ((hx.pow t).nat j hp) hB).weaken hx.one ?_).le
  push_cast
  rw [← le_sub_iff_add_le,max_le_iff]
  constructor <;> linarith [hx.small,hx.pos]

end
end
end Collisions.Transfer

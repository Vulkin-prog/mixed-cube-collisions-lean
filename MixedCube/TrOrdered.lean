module

public import MixedCube.TrDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Identifying the coefficient with the actual number of ordered factorizations -/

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
    {q r c d a b i j k l m n p e o : ℕ} {a₁ a₂ : ℤ}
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

def ordered (j n : ℕ) :=
  (Fintype.piFinset (fun _ : Fin j => n.divisors)).filter fun f => ∏ i, f i = n

theorem mem_ordered (hn : 0 < n) (f : Fin j → ℕ) :
    f ∈ ordered j n ↔ ∏ i, f i = n := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr
    ⟨(dvd_prod_of_mem f (mem_univ i)).trans h.dvd,hn.ne'⟩

theorem ordered_step (hn : 0 < n) (j : ℕ) :
    (ordered (j+1) n).card = ∑ a ∈ n.divisors, (ordered j (n/a)).card := by
  let S := n.divisors.sigma (fun a => ordered j (n/a))
  suffices (ordered (j+1) n).card = S.card by simpa only [S,card_sigma] using this
  refine card_bij' (fun f _ => ⟨f 0, Fin.tail f⟩)
    (fun z _ => Fin.cons z.1 z.2) ?_ ?_ (fun _ _ => Fin.cons_self_tail _) ?_
  · intro f hf
    have hh := Fintype.mem_piFinset.mp (mem_filter.mp hf).1 0
    have hp := Nat.pos_of_mem_divisors hh
    have hu := Nat.pos_of_mem_divisors (quotient_member hh)
    refine mem_sigma.mpr ⟨hh,(mem_ordered hu _).mpr ?_⟩
    exact (Nat.div_eq_of_eq_mul_right hp
      (((mem_ordered hn f).mp hf).symm.trans (Fin.prod_univ_succ f))).symm
  · rintro ⟨a,f⟩ h
    obtain ⟨ha,hf⟩ := mem_sigma.mp h
    have he := (mem_ordered (Nat.pos_of_mem_divisors (quotient_member ha)) f).mp hf
    apply (mem_ordered hn _).mpr
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,he]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
  rintro ⟨a,f⟩ _
  simp only [Fin.cons_zero,Fin.tail_cons]

theorem divisor_eq_card (hn : 0 < n) (j : ℕ) :
    divisor j n = ((ordered j n).card:ℝ) := by
  induction j generalizing n with
  | zero =>
    have he : ordered 0 n = if n = 1 then {fun _ => 1} else ∅ := by
      ext f
      rw [mem_ordered hn]
      split
      · next h => simp [h,Subsingleton.elim f (fun _ => 1)]
      next h => simp [Ne.symm h]
    rw [divisor,pow_zero,ArithmeticFunction.one_apply,he]
    split <;> simp
  | succ k ih =>
    rw [divisor_succ,ordered_step hn,Nat.cast_sum]
    exact sum_congr rfl fun _ ha => ih (Nat.pos_of_mem_divisors (quotient_member ha))

end
end
end Collisions.Transfer

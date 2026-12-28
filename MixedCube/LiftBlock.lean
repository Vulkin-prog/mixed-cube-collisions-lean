module

public import MixedCube.HeightCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The exact divisor containing the lifting primes -/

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

theorem take_block (hq : 0 < q) (he : e₀ ∣ q) :
    ∃ d : ℕ, d ∣ q ∧ e₀ ∣ d ∧ d.Coprime (q/d) ∧ ∃ k : ℕ, k ≠ 0 ∧ d ∣ e₀^k := by
  let S := q.divisors.filter fun d => e₀ ∣ d ∧ ∃ k : ℕ, k ≠ 0 ∧ d ∣ e₀^k
  have hn : S.Nonempty :=
    ⟨e₀,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he,hq.ne'⟩,dvd_rfl,1,one_ne_zero,by simp⟩⟩
  obtain ⟨d,hd,hm⟩ := S.exists_max_image id hn
  obtain ⟨hdq,hed,k,hk,hde⟩ := mem_filter.mp hd
  have hh := (Nat.mem_divisors.mp hdq).1
  refine ⟨d,hh,hed,Nat.coprime_of_dvd ?_,k,hk,hde⟩
  intro p hp hpd hpq
  have hpe := hp.dvd_of_dvd_pow (hpd.trans hde)
  have he' : d*p ∈ S := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hh).mp hpq,hq.ne'⟩,
      hed.trans (dvd_mul_right ..),k+1,Nat.succ_ne_zero _,by
        rw [pow_succ];exact Nat.mul_dvd_mul hde hpe⟩
  have hdpos := Nat.pos_of_dvd_of_pos hh hq
  exact (lt_irrefl d) ((lt_mul_of_one_lt_right hdpos hp.one_lt).trans_le (hm _ he'))

def Thin (V : ℝ) (q : ℕ) := ∀ j : ℕ, j^2 ∣ q → (j:ℝ) ≤ V

theorem block_price (hq : 0 < q) (hu : 0 ≤ U) (ht : Thin V q) (he : e₀ ∣ q)
    (hE : (e₀:ℝ) ≤ U) :
    ∃ d : ℕ, d ∣ q ∧ e₀ ∣ d ∧ d.Coprime (q/d) ∧ (d:ℝ) ≤ U*V^2 := by
  obtain ⟨d,hd,hed,hc,k,hk,hd'⟩ := take_block hq he
  refine ⟨d,hd,hed,hc,?_⟩
  obtain ⟨j,l,hj,hl⟩ := exists_sq_mul_squarefree d
  rw [← hj] at hd hd' ⊢
  have hdv := (hl.dvd_pow_iff_dvd hk).mp ((dvd_mul_left ..).trans hd')
  have hjv := ht j ((dvd_mul_right ..).trans hd)
  have hlv : (l:ℝ) ≤ U := (Nat.cast_le.mpr
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos he hq) hdv)).trans hE
  push_cast
  rw [mul_comm]
  gcongr

theorem thin_class (ht : Thin V q) (hu : 0 ≤ U) (hr : c ∈ Classes q U) :
    ∃ (d : ℕ) (a : ℤ) (b : ℕ), d ∣ q ∧ d.Coprime (q/d) ∧ (d:ℝ) ≤ U*V^2 ∧
      Small U a b ∧ Represents (q/d) c a b := by
  obtain ⟨hl,_,e,a,b,hd,_,he,ha,hb⟩ := mem_classes.mp hr
  obtain ⟨d,hD,hed,hc,h⟩ := block_price (Nat.zero_lt_of_lt hl) hu ht hd he
  exact ⟨d,a,b,hD,hc,h,ha,hb.down (Nat.div_dvd_div_left hD hed)⟩

end
end
end Collisions.Progressions

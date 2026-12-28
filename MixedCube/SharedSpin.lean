module

public import MixedCube.DIForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Lifting reciprocal phases to a common denominator -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}
open Progressions (Thin large_squares)
open Progressions (pair pair_apply common)
variable {Λ : ℕ → ℂ}
open FreeNumerator (e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e phase_add phase_sub phase_neg
  phase_norm phase_nat_mul)
variable {s₁ s₂ : ℤ} {T₁ T₂ : Finset ℤ} {n₀ j₀ j₁ k₀ l₀ a₀ t₀' : ℕ}
variable {b₁ b₂ c₁ c₂ d₀ e₀ g₀ v₀ p₀ q₀ u₀ r₀ : ℕ} {a₁ a₂ η₁ η₂ : ℤ}
variable {τ : Tag} {row col row' col' : ℕ × ℕ}
variable {Λ₀ : ℕ × ℕ → ℂ}
variable {Rows Cols : Finset (ℕ × ℕ)} {α₀ β₀ : ℕ × ℕ → ℂ}
variable {x₀ y₀ x₁ y₁ : Atom} {Atoms : Finset Atom} {f₀ : Atom → ℂ}
variable {ψ₀ : ℕ → ℝ} {β₁ : ℕ → ℕ → ℤ → ℂ}
open FreeNumerator (e_reduce e_dvd)

theorem scale_spin (hu : 0 < q) (hb : 0 < b) (hh : (p*d).Coprime (q*b)) (s : ℤ) :
    spin (p*d) (q*b) (s*b*d) = spin p q s := by
  have hc := (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hh).1).1
  let i := invN (q*b) (p*d)
  have he : (((p*d)*i:ℕ):ZMod (q*b)) = (↑(1:ℕ) : ZMod (q*b)) := by
    rw [Nat.cast_mul,Nat.cast_one]
    exact invN_mul (Nat.mul_pos hu hb) hh
  have hl := (ZMod.natCast_eq_natCast_iff ..).mpr
    (((ZMod.natCast_eq_natCast_iff ..).mp he).of_dvd (dvd_mul_right q b))
  simp only [Nat.cast_mul,Nat.cast_one] at hl
  have hi : (d:ZMod q)*i = invN q p := by
    apply ((ZMod.isUnit_iff_coprime p q).mpr hc).mul_right_inj.mp
    rw [← mul_assoc,hl,invN_mul hu hc]
  change FreeNumerator.e (q*b) (s*b*d*i) = _
  rw [mul_comm q b,show s*b*d*i = (b:ℤ)*(s*(d*i)) by ring,e_reduce hb,spin]
  apply e_eq_of_mod hu
  push_cast
  rw [hi]

theorem spin_double (ht : 0 < t) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hc : (r*(d*c₁*c₂)).Coprime (t*(b₁*b₂))) (s₁ s₂ : ℤ) :
    spin (d*(c₁*r)) (b₁*t) s₁ * conj (spin (d*(c₂*r)) (b₂*t) s₂) =
      spin (r*(d*c₁*c₂)) (t*(b₁*b₂)) (s₁*b₂*c₂ - s₂*b₁*c₁) := by
  have he (a b c d : ℤ) (p q : ℕ) :
      spin p q (a*b-c*d) = spin p q (a*b) * conj (spin p q (c*d)) := by
    rw [spin,sub_mul,e_sub];rfl
  rw [he]
  congr 1
  · have hh : (d*(c₁*r)*c₂).Coprime (b₁*t*b₂) := by
      rwa [show d*(c₁*r)*c₂ = r*(d*c₁*c₂) by ring, show b₁*t*b₂ = t*(b₁*b₂) by ring]
    rw [← scale_spin (Nat.mul_pos hb₁ ht) hb₂ hh,
      show d*(c₁*r)*c₂ = r*(d*c₁*c₂) by ring, show b₁*t*b₂ = t*(b₁*b₂) by ring]
  have hh : (d*(c₂*r)*c₁).Coprime (b₂*t*b₁) := by
    rwa [show d*(c₂*r)*c₁ = r*(d*c₁*c₂) by ring,show b₂*t*b₁ = t*(b₁*b₂) by ring]
  rw [← scale_spin (Nat.mul_pos hb₂ ht) hb₁ hh,
    show d*(c₂*r)*c₁ = r*(d*c₁*c₂) by ring,show b₂*t*b₁ = t*(b₁*b₂) by ring]

end
end
end Collisions.Marked

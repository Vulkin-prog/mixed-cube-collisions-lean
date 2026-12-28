module

public import MixedCube.PacketSum
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Removing the four coprimality tests by Möbius inversion -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}

variable {θ θ₁ θ₂ : Packet} {σ₀ σ₁ : (Bool × Bool) × (Bool × Bool)} {x y : Point}
    {B₁ B₂ : Finset (Point × Point)}

variable {φ φ₁ φ₂ : (ℕ × ℕ) × (ℕ × ℕ)} {f₁ f₂ : ℕ × ℕ}
    {d₁ d₂ d₃ d₄ : ℕ}


def ds (a : ℤ) := a.natAbs.divisors
def mu (i : ℕ) := (ArithmeticFunction.moebius i:ℂ)

theorem mem_ds (ha : a ≠ 0) : i₀ ∈ ds a ↔ (i₀:ℤ) ∣ a := by
  rw [ds,Nat.mem_divisors,Int.natCast_dvd,and_iff_left (Int.natAbs_ne_zero.mpr ha)]

theorem mu_le (i : ℕ) : ‖mu i‖ ≤ 1 := by
  rw [mu]
  rcases ArithmeticFunction.moebius_eq_or i with h|h|h <;> simp [h]

theorem mu_coprime (ha : a ≠ 0) (m : ℤ) :
    (if IsCoprime m a then (1:ℂ) else 0) =
      ∑ i ∈ ds a, if (i:ℤ) ∣ m then mu i else 0 := by
  have hh : (ds a).filter (fun i : ℕ => (i:ℤ) ∣ m) = (m.gcd a).divisors := by
    ext i
    rw [mem_filter,mem_ds ha,Nat.mem_divisors,
      and_iff_left (Int.gcd_pos_of_ne_zero_right _ ha).ne']
    exact ⟨fun h => Int.dvd_gcd h.2 h.1,fun h => ⟨dvd_trans
      (Int.natCast_dvd_natCast.mpr h) (Int.gcd_dvd_right ..),
      dvd_trans (Int.natCast_dvd_natCast.mpr h) (Int.gcd_dvd_left ..)⟩⟩
  rw [← sum_filter,hh]
  simp only [Int.isCoprime_iff_gcd_eq_one]
  unfold mu
  rw [← Int.cast_sum,← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  split <;> simp

def ds₂ (a : ℤ) := ds a ×ˢ ds a
def ds₄ (a : ℤ) := ds₂ a ×ˢ ds₂ a
def mu₂ (f : ℕ × ℕ) := mu f.1*mu f.2
def mu₄ (f : (ℕ × ℕ) × (ℕ × ℕ)) := mu₂ f.1*mu₂ f.2
def divides₂ (f : ℕ × ℕ) (v : Values) := (f.1:ℤ) ∣ v.s ∧ (f.2:ℤ) ∣ v.t
def divides₄ (θ : Packet) (f : (ℕ × ℕ) × (ℕ × ℕ)) (z : Point × Point) :=
  divides₂ f.1 (θ.one z.1 z.2) ∧ divides₂ f.2 (θ.two z.1 z.2)
def selected (w : Stage) (θ : Packet) (f : (ℕ × ℕ) × (ℕ × ℕ)) :=
  (Packet.arena w θ).filter (divides₄ θ f)

theorem both_ite (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] (x y : ℂ) :
    (if P ∧ Q then x*y else 0) = (if P then x else 0)*(if Q then y else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

theorem both_one (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
    (if P ∧ Q then (1:ℂ) else 0) = (if P then 1 else 0)*(if Q then 1 else 0) := by
  simpa only [one_mul] using both_ite P Q 1 1

theorem mu_pair (ha : a ≠ 0) (v : Values) :
    (if copair a v then (1:ℂ) else 0) =
      ∑ i ∈ ds₂ a, if divides₂ i v then mu₂ i else 0 := by
  rw [copair,ds₂,sum_product,both_one,mu_coprime ha,mu_coprime ha,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases hi : (i:ℤ) ∣ v.s <;> by_cases hj : (j:ℤ) ∣ v.t <;>
      simp [divides₂,mu₂,hi,hj]

theorem mu_four (w : Stage) (θ : Packet) (z : Point × Point) :
    (if Packet.proper w θ z then (1:ℂ) else 0) =
      ∑ i ∈ ds₄ w.a, if divides₄ θ i z then mu₄ i else 0 := by
  rw [Packet.proper,ds₄,sum_product,both_one,mu_pair w.ne,mu_pair w.ne,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases hi : divides₂ i (θ.one z.1 z.2) <;> by_cases hj : divides₂ j (θ.two z.1 z.2) <;>
      simp [divides₄,mu₄,hi,hj]

theorem mu_expansion (w : Stage) (θ : Packet) (F : ℤ → ℂ) :
    ∑ z ∈ Packet.points w θ, θ.weight F z =
      ∑ i ∈ ds₄ w.a, mu₄ i * ∑ z ∈ selected w θ i, θ.weight F z := by
  simp only [Packet.points,selected,sum_filter,mul_sum]
  rw [sum_comm (s := ds₄ w.a)]
  refine sum_congr rfl fun z _ => ?_
  rw [show (if Packet.proper w θ z then θ.weight F z else 0) =
      (if Packet.proper w θ z then (1:ℂ) else 0)*θ.weight F z by
        rw [ite_mul,one_mul,zero_mul],mu_four,sum_mul]
  exact sum_congr rfl fun i _ => by rw [ite_mul,mul_ite,mul_zero,zero_mul]

end
end
end Collisions.Bilinear

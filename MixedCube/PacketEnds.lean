module

public import MixedCube.ModuliData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Row and column information retained in a fixed packet -/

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
variable {ι κ μ : Type*} {q : ℕ}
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

def Tag.b (τ : Tag) (p : ℕ × ℕ) := p.1/τ.D
def Tag.c (τ : Tag) (p : ℕ × ℕ) := p.2/τ.v
def Tag.e (τ : Tag) := τ.D/τ.v
def Tag.r (τ : Tag) (p : ℕ × ℕ) := p.1/τ.g
def Tag.t (τ : Tag) (p : ℕ × ℕ) := p.2/τ.g
def Tag.slope (τ : Tag) (p : ℕ × ℕ) := ((τ.e:ℤ)*τ.b p-τ.c p)/τ.g

def coupled (τ : Tag) (x y : ℕ × ℕ) :=
  (τ.D * (τ.c y * τ.r x)).Coprime (τ.b y * τ.t x)

structure Row (τ : Tag) (I : Finset ℕ) (x : ℕ × ℕ) : Prop where
  mem : x.1 ∈ I ∧ x.2 ∈ I
  common : commonPart x = τ.g
  first : τ.g * τ.r x = x.1
  second : τ.g * τ.t x = x.2
  rp : 0 < τ.r x
  tp : 0 < τ.t x
  cp : (τ.r x).Coprime (τ.t x)
  seed : τ.D.Coprime x.1
  other : τ.D.Coprime x.2
  left : τ.r x % τ.D = τ.i
  right : τ.t x % τ.D = τ.j

structure Column (τ : Tag) (N W : ℝ) (p : ℕ × ℕ) : Prop where
  clean : Marked.clean N W p
  common : commonPart p = τ.v
  full : repeated p = τ.D
  stripped : Stripped τ.D τ.v p
  bp : 0 < τ.b p
  cp : 0 < τ.c p
  first : τ.D * τ.b p = p.1
  second : τ.v * τ.c p = p.2
  sub : τ.v * τ.e = τ.D
  base : τ.e.Coprime (τ.c p)
  cop : (τ.b p).Coprime (τ.c p)
  gp : p.1.Coprime τ.g
  gq : p.2.Coprime τ.g
  compatible : (p.1:ZMod τ.g) = p.2

theorem Row.gd (h : Row τ I row) : τ.g ∣ row.1 ∧ τ.g ∣ row.2 :=
  ⟨⟨_,h.first.symm⟩,⟨_,h.second.symm⟩⟩

theorem Row.period (h : Row τ I row) (hp : 0 < τ.g) :
    modulus row = τ.g * τ.r row * τ.t row := by
  apply Nat.eq_of_mul_eq_mul_left hp
  have he := Nat.gcd_mul_lcm row.1 row.2
  change commonPart row * modulus row = _ at he
  rw [h.common] at he
  rw [he,← h.first,← h.second]
  ring

theorem Column.slope (h : Column τ N W col) :
    (τ.e:ℤ)*τ.b col-τ.c col = (τ.g:ℤ)*τ.slope col := by
  have hc := h.compatible
  have hv := (ZMod.isUnit_iff_coprime τ.v τ.g).mpr
    (h.gq.of_dvd_left h.stripped.right)
  rw [← h.first,← h.second,← h.sub,mul_assoc,Nat.cast_mul,Nat.cast_mul τ.v,
    hv.mul_right_inj] at hc
  symm
  apply Int.mul_ediv_cancel_of_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,Int.cast_natCast,sub_eq_zero,← Nat.cast_mul]
  exact hc

theorem Column.ne (h : Column τ N W col) (hw : W ≤ N) : τ.slope col ≠ 0 := by
  intro he
  have hs := h.slope
  rw [he,mul_zero,sub_eq_zero] at hs
  have hh : τ.e * τ.b col = τ.c col := by exact_mod_cast hs
  apply clean_ne h.clean hw
  rw [← h.first,← h.second,← h.sub,mul_assoc,hh]

end
end
end Collisions.Marked

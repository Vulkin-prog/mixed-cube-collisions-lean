module

public import MixedCube.PacketJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The small phase, a column coefficient and a single reciprocal -/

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

def twist (a : ℤ) (τ : Tag) (p : ℕ × ℕ) (s : ℤ) :=
  spin (τ.b p*τ.j*(τ.g*τ.i)) τ.D (s*(-a))

def swirl (a : ℤ) (τ : Tag) (x y : ℕ × ℕ) (s : ℤ) :=
  spin (τ.D*(τ.c y*τ.r x)) (τ.b y*τ.t x) (s*(a*τ.slope y))

def leading (a : ℤ) (z : Quad) (s : ℤ) :=
  twist a (tag z) z.2 s * swirl a (tag z) z.1 z.2 s

def smallPhase (a : ℤ) (z : Quad) (s : ℤ) :=
  (s:ℝ)*a / (z.2.1 * (modulus z.1:ℝ))

theorem Row.seed_phase (hx : Row τ I row) (hd : 0 < τ.D) (a s : ℤ) (y : ℕ × ℕ) :
    spin (τ.b y*τ.t row*(τ.g*τ.r row)) τ.D (s*(-a)) = twist a τ y s := by
  apply spin_replace hd
  rw [← hx.left,← hx.right]
  simp only [Nat.cast_mul,ZMod.natCast_mod]

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.bare_split (hz : w₀ ∈ focus a I N W) (s : ℤ) :
    bare a w₀ s = phase (smallPhase a w₀ s) * leading a w₀ s := by
  have hh : w₀ ∈ packet a I N W (tag w₀) := mem_filter.mpr ⟨hz,rfl⟩
  have hx := h.row_info hh
  have hy := h.column_info hh
  have ht := h.modest hz
  obtain ⟨h₁,h₂⟩ := h.root_ok hz
  have hc := (hx.test hy).mpr (h.root_units hz)
  have he := mixed_phase ht.gp hx.rp hx.tp ht.dp hy.bp hy.sub.symm hy.slope
    (m:=root a w₀) (a:=a) (by rwa [hx.first,hy.first]) (by rwa [hx.second,hy.second])
    (hx.seed_inv hy) hc s
  rw [hx.seed_phase ht.dp,← hx.period ht.gp,← Nat.cast_mul,hy.first] at he
  exact he

theorem Dyad.phase_error (ha : |(a:ℝ)| ≤ W) (hz : w₀ ∈ focus a I N W) (hs : s ∈ band n) :
    ‖bare a w₀ s - leading a w₀ s‖ ≤ 8*n*W^2/(N*Q^2) := by
  rw [h.bare_split hz,← sub_one_mul,norm_mul,leading,norm_mul,twist,swirl,spin_norm,spin_norm,
    one_mul,mul_one]
  refine (phase_motion _).trans ?_
  have hi : N < w₀.2.1 := ((mem_box h.np.le).mp (mem_grid.mp (focus_sub hz)).2.1).1
  have hu : |(s:ℝ)| ≤ n := by
    exact_mod_cast (show |s| ≤ (n:ℤ) by rw [← Int.natCast_natAbs];exact_mod_cast (mem_band.mp hs).2)
  have hn := h.np
  have hw := h.wp
  have hp := h.qp
  rw [smallPhase,abs_div,abs_mul,abs_of_nonneg (show 0 ≤ (w₀.2.1:ℝ) * modulus w₀.1 by positivity)]
  calc
    _ ≤ 8 * ((n:ℝ)*W / (N*(Q^2/W))) := by gcongr; exact (h.period hz).2.1
    _ = _ := by field_simp

end
end
end Collisions.Marked

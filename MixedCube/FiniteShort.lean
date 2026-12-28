module

public import MixedCube.BeforeAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The complete finite short-factor estimate for one target -/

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
variable {p₁ p₂ : Atom × Atom} {Pairs : Finset (Atom × Atom)}
variable {m₀ m₁ : Mode} {Ω : Finset Mode}
variable {c₃ c₄ : (Atom × Atom) × (Atom × Atom)}
variable {neg : Bool} {A₀ : Mode → ℂ}
open FreeNumerator (cover cover_mem cover_pos)

structure Room (X M N Q W Z H D Y : ℝ) (t k j l n : ℕ) : Prop
    extends Ready X Q N W Z H D n, Shape M t k j l where
  dp : 1 ≤ D
  yp : 0 < Y
  small : 8*W ≤ M
  top : M ≤ X
  raw : 256*Z^2*H^2*N*D^3 ≤ Q^2
  cost : 780*W^14 ≤ D^2
  tail : 96*Z^2*Q^2*W ≤ Y^j
  low : Z^4*W ≤ Q
  high : Z^4*W^2*Q ≤ M
  trunc : 2*(n:ℝ) < Q^2/W
  cutoff_high : (n:ℝ)*M ≤ Q^2*D
  cutoff_low : Y*(4*Q^2) ≤ l*(n:ℝ)

variable (h : Room X M N Q W Z H D Y t k j l n)
include h
theorem Room.at_member (ha : |(a:ℝ)| ≤ W) (hm : M/4 ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 4*M) :
    At a m N Z := by
  have hn := h.toReady.np
  have hx := h.top
  have hw := h.small
  have hs := h.w
  have he (u : ℕ) (hu : u ∈ box N) : W < (u:ℝ)*m := by
    have hh : (1:ℝ) ≤ u := by exact_mod_cast in_box hu
    exact (by linarith : W < (m:ℝ)).trans_le (le_mul_of_one_le_left (by positivity) hh)
  constructor
  · intro u hu
    have hp : 0 < (u:ℝ)*m-a := by linarith [le_abs_self (a:ℝ),he u hu]
    exact (show (0:ℤ) < (u:ℤ)*m-a by exact_mod_cast hp).ne'
  intro u hu
  apply h.tau
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast]
  have hl := h.nX
  have hp := h.x
  have hh : (u:ℝ)*m ≤ 2*N*(4*M) := mul_le_mul ((mem_box hn.le).mp hu).2 hm'
    (by positivity) (by positivity)
  have he' := mul_le_mul hl hx h.mp.le (by linarith)
  refine le_trans ?_ (pow_le_pow_right₀ hp (show 4 ≤ 20 by decide))
  rw [abs_of_pos (by linarith [le_abs_self (a:ℝ),he u hu])]
  have h₁ : 16 ≤ X^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg X),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ X by linarith),neg_le_abs (a:ℝ)]

theorem Room.finite (hI : Dyad a I Q N W Z) (ha : |(a:ℝ)| ≤ W) (ha' : a ≠ 0)
    (hf : Point M Z F) (hg : Point N Z G) :
    total (pair M N F G) a W I ^ 2 ≤ 800*Z^11*(M*N)^2/W := by
  have he := toss_nonempty h.width j
  have hs := h.toShape
  have ht : OnBlocks a N Z univ (start t : Toss j l → ℕ) k :=
    fun f _ i hi => h.at_member ha (hs.support f i hi).1 (hs.support f i hi).2
  refine hI.initial h.mp.le hf hg he ht (fun f _ => hs.plateau f) h.long h.low h.high ?_
  intro Λ hΛ
  have hb := hI.packets h.toReady ha ha' hg hΛ
  exact (hI.by_fourier hs h.trunc h.cutoff_low h.yp (fun _ => stripe_bound hΛ hg) hb).trans
    ((add_le_add (price_cutoff h.mp hI.np hI.qp h.w h.dp h.cutoff h.raw h.cutoff_high h.cost)
      (price_shift h.mp hI.np h.w h.yp h.long h.tail)).trans_eq (by ring))

end
end
end Collisions.Marked

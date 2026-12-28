module

public import MixedCube.PowerMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A uniform bound on the Fourier-free packets -/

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

structure Ready (X Q N W Z H D : ℝ) (n : ℕ) : Prop where
  x : 1 ≤ X
  logs : Logs X Z
  di : SpectralRange X Z
  tau : ∀ i : ℕ, (i:ℝ) ≤ X^20 → Complements.Central.tau i ≤ Z
  w : 1 ≤ W
  wn : 2*W ≤ N
  nX : N ≤ X
  qX : Q ≤ X
  ql : X^(49/100:ℝ)*W ≤ Q
  cutoff : (n:ℝ) ≤ H*N
  hN : H ≤ N
  h : 1 ≤ H
  margin : Margin Q N W Z H D
  cube : envelope N W ^ 3 ≤ Q
  fourth : H * envelope N W ^ 4 ≤ X^(4/5:ℝ)

namespace Ready
variable (h : Ready X Q N W Z H D n)
include h
theorem np : 0 < N := by linarith [h.wn,h.w]
theorem qp : 0 < Q := lt_of_lt_of_le (pow_pos
  (by linarith [envelope_two h.w h.wn]) _) h.cube

theorem shape (ht : Modest W τ) : X^(49/100:ℝ) ≤ Q/τ.g ∧
    BoxSize X Q (Q/τ.g) (envelope N W) H := by
  have hp := h.qp
  have hg := ht.gp
  have hx := zero_lt_one.trans_le h.x
  have hh : X^(49/100:ℝ) ≤ Q/τ.g := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left ht.gl (by positivity)).trans h.ql
  have he := (by norm_num : (1:ℝ) ≤ 2).trans (envelope_two h.w h.wn)
  exact ⟨hh,he,h.h,(Real.one_le_rpow h.x (by norm_num)).trans hh,
    div_le_self hp.le (by exact_mod_cast hg),h.cube,
    (pow_le_pow_right₀ he (show 2 ≤ 3 by decide)).trans (h.cube.trans h.qX),h.fourth⟩

theorem data (hv : Valid τ N W n Atoms) (ha : a ≠ 0) (hz : 1 ≤ Z) :
    MassData τ a N W Z n Atoms := by
  have hn := h.np
  have hx := h.nX
  have h₁ : (n:ℝ) ≤ N^2 := h.cutoff.trans
    ((mul_le_mul_of_nonneg_right h.hN hn.le).trans_eq (sq N).symm)
  have he : 8*N^4 ≤ X^20 := by
    have hh : 2 ≤ X := by linarith [h.w,h.wn]
    calc
      _ ≤ X^3*X^4 := mul_le_mul
        (by linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 3])
        (pow_le_pow_left₀ hn.le hx 4) (by positivity) (by positivity)
      _ ≤ _ := by rw [← pow_add];exact pow_le_pow_right₀ h.x (by decide)
  refine ⟨hv,ha,hz,hn.le,by linarith [h.wn,h.w],h₁,?_,?_⟩
  · intro s hs p hp
    apply h.tau
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
    have hs' : (s.natAbs:ℝ) ≤ 2*n := by exact_mod_cast hs
    exact (mul_le_mul (hs'.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
      (hp.bc_high hn.le) (by positivity) (by positivity)).trans
      ((le_of_eq (by ring : 2*N^2*(4*N^2) = 8*N^4)).trans he)
  intro x hx y hy
  have hh : (2*N)*(2*N) ≤ X^20 := by
    have hl := pow_le_pow_right₀ (show 1 ≤ N by linarith [h.wn,h.w]) (show 2 ≤ 4 by decide)
    linarith [sq_nonneg N]
  constructor <;> apply h.tau <;> rw [Nat.cast_mul]
  · exact (mul_le_mul ((hv.col _ hx).first_high hn.le) ((hv.col _ hy).first_high hn.le)
      (by positivity) (by positivity)).trans hh
  exact (mul_le_mul ((hv.col _ hx).second_high hn.le) ((hv.col _ hy).second_high hn.le)
    (by positivity) (by positivity)).trans hh
end Ready

def rawBudget (Q N W Z D : ℝ) (n : ℕ) :=
  W^11 * (Q^2*N^2/D^3) + 256*Z^2*(n:ℝ)^2*W^2*N

theorem Dyad.packets (h : Dyad a I Q N W Z) (hr : Ready X Q N W Z H D n)
    (ha : |(a:ℝ)| ≤ W) (ha' : a ≠ 0) (hg : Point N Z G) (hΛ : ∀ q, ‖Λ q‖ ≤ 1) :
    control a I N W (stripe Λ G) n (rawBudget Q N W Z D n) := by
  have hd := hr.margin.positive
  refine h.control_bills ha (fun _ => stripe_bound hΛ hg) (by positivity) ?_
  intro τ hτ T ht b hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hτ
  have hl := h.modest hz
  obtain ⟨hq,hQ⟩ := hr.shape hl
  obtain ⟨ψ,hψ⟩ := hr.di _ hq (hQ.high.trans hr.qX)
  refine h.bill_bound hl ht hg hΛ hb ?_
  intro Rows Atoms hrow hv α f hα hf
  exact (hr.data hv ha' h.one).crossed_bound hf hψ hl hr.w hr.wn ha hr.cutoff hQ hr.logs hr.x
    hr.margin hrow (flip_image h.qp hl.gp h.sub hrow) hα

end
end
end Collisions.Marked

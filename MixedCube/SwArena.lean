module

public import MixedCube.SwFourier
public import MixedCube.FourMobius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Retaining the coprimality test in the completed modulus -/

namespace Collisions.Switch
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g h e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}

def arena (C : ℝ) (N r : ℕ) := (active N 1 C).filter fun c => c.Coprime r

theorem arena_iff (hp : 0 < C) :
    c ∈ arena C n r ↔ 0 < c ∧ n.Coprime c ∧ c.Coprime r ∧ cutoff (c/C) ≠ 0 := by
  simp only [arena,mem_filter,active_iff hp,one_dvd,true_and]
  tauto

theorem arena_size (hp : 0 < C) (hc : c ∈ arena C n r) :
    0 < c ∧ C/2 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 5*C := by
  obtain ⟨hl,_,_,hh⟩ := (arena_iff hp).mp hc
  obtain ⟨ha,hb⟩ := Levels.cutoff_nonzero hh
  exact ⟨hl,by linarith [(lt_div_iff₀ hp).mp ha],((div_lt_iff₀ hp).mp hb).le⟩

theorem arena_card (hp : 0 < C) (n r : ℕ) : ((arena C n r).card:ℝ) ≤ 5*C := by
  have he : arena C n r ⊆ Icc 1 ⌊5*C⌋₊ := (filter_subset _ _).trans (filter_subset _ _)
  have hc := (Nat.cast_le (α:=ℝ)).mpr (card_le_card he)
  simpa using hc.trans (show ((Icc 1 ⌊5*C⌋₊).card:ℝ) ≤ 5*C by
    simpa using Nat.floor_le (by positivity : 0 ≤ 5*C))

theorem active_sum (hp : 0 < C) (n s : ℕ) (f : ℕ → ℂ) :
    ∑ c ∈ active n s C, f c =
    ∑ c ∈ active n 1 C, if s ∣ c then f c else 0 := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext c
  simp only [mem_filter,active_iff hp,one_dvd,true_and];tauto

theorem arena_sum (hp : 0 < C) (hr : 0 < r) (n : ℕ) (f : ℕ → ℂ) :
    ∑ c ∈ arena C n r, f c =
      ∑ v ∈ r.divisors, Bilinear.mu v * ∑ c ∈ active n v C, f c := by
  rw [arena,sum_filter]
  conv_rhs => enter [2,v];rw [active_sum hp,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul,Bilinear.mu,
    PrimeVariance.moebius_coprime hr.ne',ite_mul,one_mul,zero_mul]

def radial (C : ℝ) (n r : ℕ) (m j : ℤ) :=
  ∑ c ∈ arena C n r, (weight (c/C):ℂ)*klo c n m j

theorem radial_eq (hp : 0 < C) (hr : 0 < r) (n : ℕ) (m j : ℤ) :
    radial C n r m j = ∑ v ∈ r.divisors, Bilinear.mu v*kernel C n v m j :=
  arena_sum hp hr n (fun c => (weight (c/C):ℂ)*klo c n m j)

theorem radial_zero (hp : 0 < C) (hm : a₁ ≠ 0) (n r : ℕ) :
    ‖radial C n r a₁ 0‖ ≤ C*(10*tau a₁.natAbs) := by
  have he := DIZeroFrequency.sum_gcd_div_le (arena C n r) hp (fun _ hc => arena_size hp hc)
    a₁.natAbs (Int.natAbs_pos.mpr hm)
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hp.le)
  rw [mul_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨hh,hg,_,_⟩ := (arena_iff hp).mp hc
  have : NeZero c := ⟨hh.ne'⟩
  have hb : weight (c/C) ≤ C/c := by
    rw [weight,div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_of_le_one_left hp.le (DICutoff.phi_bounds ..).2
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_nn _),Levels.klo_eq,Int.cast_zero]
  have hw := DIZeroFrequency.ramanujan_raw_inverse_bound c a₁ n hg
  rw [Nat.gcd_comm] at hw
  exact (mul_le_mul hb hw (norm_nonneg _) (by positivity)).trans_eq (by ring)

end
end
end Collisions.Switch

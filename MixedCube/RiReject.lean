module

public import MixedCube.RiLanes
public import MixedCube.StripProduct
public import MixedCube.ClassSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting rejected points in a residue class -/

namespace Collisions.Rise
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
    {q r c d v u w p i j k l m n b g e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
variable {A₀ : ℕ × ℕ → ℂ} {χ₀ : ℕ → ℕ → ℂ}
variable {E₀ L₁ : Finset ℕ}
variable {S₄ : ℕ → Finset (ℕ × ℕ)} {A₄ : ℕ → ℕ × ℕ → ℂ}
variable {J₄ : ℕ → ℕ → ℕ → Finset ℕ}
open Marked (invN invN_mul invN_coe spin spin_norm spin_crt spin_replace phase_motion)
open Progressions (Thin)
variable {σ₀ τ₀ a₀' η₀ : ℤ} {b₀' y₁ y₂ y₃ c₂ c₃ t₄ e₃ q₀ q₁ q₂ : ℕ}
variable {F₀ G₀ U₀ V₀ : ℕ → ℂ} {K₀ L₂ R₁ Y₁ N₂ : ℝ}
open Levels (ppm ppm_pos pulse Regime)
open Progressions (Near)
open Switch (Badge lanes mem_lanes lane_pos spin_ch)
variable {n₀' q₃ : ℕ} {u₄ : ℕ → ℂ}
variable {p₃ : Badge}
open Progressions (mult joined fibers fibers_card joined_le)
open Switch (partOf extracted_le retained)

def survives (U : ℝ) (n m : ℕ) := n ≠ m ∧ (partOf n (n.gcd m):ℝ) ≤ U

def discarded (P U : ℝ) (n d : ℕ) :=
  (upto (4*P)).filter fun m => n ≡ m [MOD d] ∧ ¬survives U n m

theorem bad_gcd (hv : 0 ≤ V) (hn : V < n) (ht : Thin V n) (hu : U = V*V^2)
    (hm : ¬ survives U n m) : V < (n.gcd m:ℝ) := by
  by_contra! h
  have hp : 0 < n := by exact_mod_cast hv.trans_lt hn
  apply hm
  exact ⟨fun he => by subst m;rw [Nat.gcd_self] at h;linarith,
    hu.symm ▸ extracted_le hp (Nat.gcd_dvd_left ..) ht hv h⟩

theorem class_count (hp : 0 ≤ P) (hd : 0 < d) {S : Finset ℕ}
    (hs : S ⊆ upto (4*P)) (hi : ∀ m ∈ S, n ≡ m [MOD d]) :
    (S.card:ℝ) ≤ 1+4*P/d := by
  have hb : Progressions.span (upto (4*P)) (4*P) := by
    intro i hi j _
    exact (sub_le_self _ (by positivity)).trans (((FreeNumerator.mem_upto (by positivity)).mp hi).2)
  exact (Nat.cast_le.mpr <| card_le_card (fun m hm => mem_filter.mpr
    ⟨hs hm,(ZMod.natCast_eq_natCast_iff m n d).mpr (hi m hm).symm⟩)).trans
      (Progressions.count_class hd (by positivity) hb n)

theorem thin_count (hp : 0 ≤ P) (hv : 0 < V) (hn : V < n)
    (ht : Thin V n) (hu : U = V*V^2)
    (hd : 0 < d) (hc : n.Coprime d) :
    ((discarded P U n d).card:ℝ) ≤ tau n*(1+4*P/(V*d)) := by
  let S := discarded P U n d
  let f (m : ℕ) := n.gcd m
  have hp' : 0 < n := by exact_mod_cast hv.trans hn
  have hs (m : ℕ) (hm : m ∈ S) : f m ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hp'.ne'⟩
  have hh : (S.card:ℝ) = ∑ m ∈ S, (1:ℝ) := by simp
  rw [hh,← sum_fiberwise_of_maps_to hs,tau,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun g hg => ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  by_cases he : V < g
  · have hg' := (Nat.mem_divisors.mp hg).1
    have hc' := hc.coprime_dvd_left hg'
    have h₀ : 0 < g := Nat.pos_of_mem_divisors hg
    refine le_trans (b:=1+4*P/((g*d:ℕ):ℝ)) (class_count (n:=n) hp (Nat.mul_pos h₀ hd)
      (fun m h => (mem_filter.mp (mem_filter.mp h).1).1) ?_) ?_
    · intro m hm
      obtain ⟨hm',rfl⟩ := mem_filter.mp hm
      rw [Nat.modEq_iff_dvd]
      have hdd := ((mem_filter.mp hm').2.1).dvd
      have hh' : IsCoprime (f m:ℤ) d := by
        rwa [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast,Int.natAbs_natCast]
      rw [Nat.cast_mul]
      exact hh'.mul_dvd (dvd_sub (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..))
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..))) hdd
    rw [Nat.cast_mul]
    gcongr
  have hz : (S.filter fun m => f m = g) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun m hm => ?_
    obtain ⟨hm',rfl⟩ := mem_filter.mp hm
    exact he (bad_gcd hv.le hn ht hu (mem_filter.mp hm').2.2)
  rw [hz,card_empty,Nat.cast_zero];positivity

end
end
end Collisions.Rise

module

public import MixedCube.SwLight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Exact mass and frequencies on a single progression -/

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

theorem lamp_prog (hc : 0 < c) (hd : 0 < d) (n i j : ℕ) :
    lamp (c*d) n (c*i+d*j) = peak n (i/(d:ℝ)+j/c) := by
  rw [lamp];congr 1;push_cast;field_simp

theorem beam_norm [NeZero c] (hb : 0 < b) (hd : d ∣ b) (hg : d.Coprime c)
    (hn : 0 < n) (hu : n*d ≤ c) (t N : ℕ) (m : ℤ) :
    ‖beam c b n d t N m‖ ≤ (c:ℝ)/(n*d) := by
  have hc := NeZero.pos c
  have hp := Nat.pos_of_dvd_of_pos hd hb
  rw [beam_units hb hd hg]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul,ch_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (peak_nonneg _ _),
    lamp_prog hc hp]
  let f (i : ℕ) := peak (n*d) (t/(d:ℝ)+i/c)
  have he : (∑ x : (ZMod c)ˣ, f x.val.val) ≤ ∑ j ∈ range c, f j := by
    have hh : Set.InjOn (fun x : (ZMod c)ˣ => x.val.val) (↑(univ : Finset (ZMod c)ˣ)) :=
      fun x _ y _ h => Units.ext (ZMod.val_injective c h)
    rw [← sum_image hh]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => peak_nonneg ..)
    intro k hk
    obtain ⟨x,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (ZMod.val_lt _)
  exact he.trans_eq ((peak_total (Nat.mul_pos hn hp) hu _).trans (by rw [Nat.cast_mul]))

theorem lamp_phase [NeZero c] (hd : 0 < d) (n t : ℕ) (x : ZMod c) :
    (lamp (c*d) n (c*t+d*x.val):ℂ) =
      (∑ i ∈ range n, ∑ j ∈ range n,
        FreeNumerator.e d (((i:ℤ)-j)*t) *
          ch c ((((i:ℤ)-j:ℤ):ZMod c)*x)) / (n:ℂ)^2 := by
  rw [lamp_prog (NeZero.pos _) hd,peak,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_natCast,Pairs.wave_complex]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he := ch_int (NeZero.pos c) (((i:ℤ)-j)*x.val)
  rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at he
  rw [he,FreeNumerator.e,FreeNumerator.e,← phase_add]
  change phase _ = _
  congr 1
  push_cast;ring

end
end
end Collisions.Switch

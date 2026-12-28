module

public import MixedCube.SwResidue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Completion in a common period followed by exact projection -/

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

def signal (c d t N : ℕ) (m : ℤ) (k : ℕ) :=
  if k.Coprime c ∧ (k:ZMod d) = c*t then
    ch c ((m:ZMod c)*(N:ZMod c)⁻¹*(d*(k:ZMod c)⁻¹)) else 0

def beam (c B n d t N : ℕ) (m : ℤ) := light (c*B) (n*B) (signal c d t N m)

theorem signal_period (i j : ℕ) (hi : (i:ZMod (c*d)) = j) (t N : ℕ) (m : ℤ) :
    signal c d t N m i = signal c d t N m j := by
  have hc := reduce (dvd_mul_right c d) hi
  simp only [signal,← ZMod.isUnit_iff_coprime,hc,reduce (dvd_mul_left d c) hi]

theorem beam_fold (hc : 0 < c) (hb : 0 < b) (hd : d ∣ b)
    (n t N : ℕ) (m : ℤ) : beam c b n d t N m = beam c d n d t N m := by
  obtain ⟨b,rfl⟩ := hd
  have hp := Nat.pos_of_mul_pos_right hb
  have hq := Nat.pos_of_mul_pos_left hb
  rw [beam,beam,← mul_assoc,← mul_assoc n]
  exact light_fold (Nat.mul_pos hc hp) hq (fun i j he => signal_period i j he _ _ _) (n*d)

theorem signal_slot [NeZero c] (hd : 0 < d) (hg : d.Coprime c)
    (t N : ℕ) (m : ℤ) (x : (ZMod c)ˣ) :
    signal c d t N m (slot d t x) =
      ch c ((m:ZMod c)*(N:ZMod c)⁻¹*↑x⁻¹) := by
  rw [signal,ite_eq_left (mem_filter.mp (slot_mem hd hg t x)).2,slot_c]
  let D := ZMod.unitOfCoprime d hg
  have he : (d:ZMod c)*(d*x.val:ZMod c)⁻¹ = (↑x⁻¹:ZMod c) := by
    change D.val*((D*x).val)⁻¹ = _
    rw [ZMod.inv_coe_unit,← Units.val_mul,mul_inv,mul_inv_cancel_left]
  rw [he]

theorem beam_units [NeZero c] (hb : 0 < b) (hd : d ∣ b) (hg : d.Coprime c)
    (n t N : ℕ) (m : ℤ) :
    beam c b n d t N m =
      ∑ x : (ZMod c)ˣ, (lamp (c*d) (n*d) (c*t+d*x.val.val):ℂ) *
        ch c ((m:ZMod c)*(N:ZMod c)⁻¹*↑x⁻¹) := by
  have hp := Nat.pos_of_dvd_of_pos hd hb
  rw [beam_fold (NeZero.pos _) hb hd,beam,light]
  have he : ∑ k ∈ range (c*d), (lamp (c*d) (n*d) k:ℂ)*signal c d t N m k =
      ∑ k ∈ prog c d t, (lamp (c*d) (n*d) k:ℂ)*signal c d t N m k := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro k hk he
    rw [signal,ite_eq_right (fun h => he (mem_filter.mpr ⟨hk,h⟩)),mul_zero]
  rw [he,prog_sum hp hg]
  exact sum_congr rfl fun x _ => by
    rw [signal_slot hp hg,lamp_eq (Nat.mul_pos (NeZero.pos _) hp) _ (slot_raw d t x)]

end
end
end Collisions.Switch

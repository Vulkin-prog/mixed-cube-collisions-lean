module

public import MixedCube.TrCopyError
public import MixedCube.ModInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Dividing a class by a unit and keeping track of the witness height -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}
open FreeNumerator (sum_pos_bound sieve_identity mu_bound split_factors sum_upto_mul upto_pos)
open FreeNumerator.Conduct (lift_sum twistI)
variable {v₃ : ι → ℂ} {b₁ : ι → ℕ} {u₁ : ι → ℕ → ℂ} {ψ₀ : ℕ → ℂ}
open ArithmeticFunction (moebius)
open Terms (Valid)
variable {E₀ : Terms ι} {G : ℕ → Terms ι}

def divided (q b c : ℕ) := (Marked.invN q b * c) % q

theorem divided_mul (hq : 0 < q) (hb : b.Coprime q) (c : ℕ) :
    b * divided q b c ≡ c [MOD q] := by
  refine ((Nat.mod_modEq _ _).mul_left b).trans ?_
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,← mul_assoc,Marked.invN_mul hq hb,
    one_mul]

theorem divided_unit (hq : 0 < q) (hb : b.Coprime q) (hc : c.Coprime q) :
    (divided q b c).Coprime q :=
  (Nat.coprime_mul_iff_left.mp (show (b*divided q b c).Coprime q from
    (divided_mul hq hb c).gcd_eq.trans hc.gcd_eq_one)).2

theorem divided_member (hq : 0 < q) (hb : b.Coprime q) (hc : c ∈ Classes q U)
    (hu : U ≤ V) (hv : (b:ℝ)*U ≤ V) :
    divided q b c ∈ Classes q V := by
  obtain ⟨_,h₁,e,a,k,he,he',hh,⟨ha,hA,hk,hK⟩,h₂⟩ := mem_classes.mp hc
  by_cases hb₀ : b = 0
  · have hq' : q = 1 := by simpa [hb₀] using hb
    subst q
    rw [divided,Nat.mod_one]
    exact class_one ((show (1:ℝ) ≤ e by exact_mod_cast he').trans (hh.trans hu))
  have hs := (divided_mul hq hb c).of_dvd (Nat.div_dvd_of_dvd he)
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul] at hs
  refine mem_classes.mpr ⟨Nat.mod_lt _ hq,divided_unit hq hb h₁,e,a,k*b,he,he',hh.trans hu,
    ⟨ha,hA.trans hu,Nat.mul_pos hk (Nat.pos_of_ne_zero hb₀),?_⟩,
    ⟨Nat.coprime_mul_iff_left.mpr ⟨h₂.1,hb.of_dvd_right (Nat.div_dvd_of_dvd he)⟩,?_⟩⟩
  · rw [Nat.cast_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)).trans hv
  rw [Nat.cast_mul,mul_assoc,hs,h₂.2]

theorem delta_divided (hq : 0 < q) (hb : b.Coprime q) (c m : ℕ) :
    delta q c (b*m) = delta q (divided q b c) m := by
  have he := (ZMod.natCast_eq_natCast_iff ..).mpr (divided_mul hq hb c)
  rw [Nat.cast_mul] at he
  have hs : ((b*m:ℕ):ZMod q) = c ↔ (m:ZMod q) = divided q b c := by
    rw [Nat.cast_mul,← he]
    exact ⟨((ZMod.isUnit_iff_coprime ..).mpr hb).mul_left_cancel,congrArg _⟩
  have hh : (b*m).Coprime q ↔ m.Coprime q := Nat.coprime_mul_iff_left.trans (and_iff_right hb)
  simp only [delta,hs,hh]

theorem scaled_zero (hb : ¬b.Coprime q) (hc : c.Coprime q) (j d : ℕ) (y : ℝ) :
    scaled j d b y q c = 0 := by
  refine sum_eq_zero fun n _ => ?_
  have h : ¬(b*n).Coprime q := fun h => hb (Nat.coprime_mul_iff_left.mp h).1
  have he : ¬b*n ≡ c [MOD q] := fun hh => h (hh.gcd_eq.trans hc.gcd_eq_one)
  simp only [delta,ZMod.natCast_eq_natCast_iff,h,he,ite_false,sub_zero,mul_zero]

end
end
end Collisions.Transfer

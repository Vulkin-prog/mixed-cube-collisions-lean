module

public import MixedCube.JointError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The height condition, with nonzero signed numerators and all unit lifts -/

namespace Collisions.Progressions
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

def Small (U : ℝ) (a : ℤ) (b : ℕ) : Prop :=
  a ≠ 0 ∧ (a.natAbs:ℝ) ≤ U ∧ 0 < b ∧ (b:ℝ) ≤ U

def Represents (q c : ℕ) (a : ℤ) (b : ℕ) : Prop :=
  b.Coprime q ∧ (b:ZMod q) * c = a

def Classes (q : ℕ) (U : ℝ) : Finset ℕ :=
  (range q).filter fun c => c.Coprime q ∧
    ∃ (e : ℕ) (a : ℤ) (b : ℕ), e ∣ q ∧ 0 < e ∧ (e:ℝ) ≤ U ∧
      Small U a b ∧ Represents (q/e) c a b

def signed (U : ℝ) := Icc (-(⌊U⌋₊:ℤ)) (⌊U⌋₊:ℤ)

theorem signed_mem (h : (a.natAbs:ℝ) ≤ U) : a ∈ signed U := by
  have he := Nat.le_floor h
  rw [signed,mem_Icc];omega

theorem signed_card (hu : 1 ≤ U) : ((signed U).card:ℝ) ≤ 3*U := by
  rw [signed,Int.card_Icc,show ((⌊U⌋₊:ℤ)+1 - -(⌊U⌋₊:ℤ)).toNat = 2*⌊U⌋₊+1 by omega]
  push_cast;linarith [Nat.floor_le (zero_le_one.trans hu)]

theorem upto_card (hu : 0 ≤ U) : ((upto U).card:ℝ) ≤ U := by
  simpa only [FreeNumerator.upto,Nat.card_Ioc,tsub_zero] using Nat.floor_le hu

theorem Represents.down (h : Represents q c a b₀) (h₁ : m ∣ q) :
    Represents m c a b₀ := by
  refine ⟨h.1.of_dvd_right h₁,?_⟩
  simpa only [map_mul,map_natCast,map_intCast] using congrArg (ZMod.castHom h₁ (ZMod m)) h.2

theorem Represents.unique (h : Represents q c a b₀) (h' : Represents q r a b₀) :
    c ≡ r [MOD q] :=
  (ZMod.natCast_eq_natCast_iff ..).mp (((ZMod.isUnit_iff_coprime ..).mpr h.1).mul_left_cancel
    (h.2.trans h'.2.symm))

theorem Represents.unit (h : Represents q c a b₀) (hc : c.Coprime q) :
    IsCoprime (q:ℤ) a := by
  rw [← ZMod.isUnit_intCast_iff_isCoprime,← h.2]
  exact ((ZMod.isUnit_iff_coprime ..).mpr h.1).mul ((ZMod.isUnit_iff_coprime ..).mpr hc)

theorem mem_classes : c ∈ Classes q U ↔ c < q ∧ c.Coprime q ∧
    ∃ (e : ℕ) (a : ℤ) (b : ℕ), e ∣ q ∧ 0 < e ∧ (e:ℝ) ≤ U ∧
      Small U a b ∧ Represents (q/e) c a b := by
  rw [Classes,mem_filter,mem_range]

theorem class_mono (h : U ≤ V) : Classes q U ⊆ Classes q V := by
  intro c hc
  obtain ⟨hl,hu,e,a,b,hd,he,hb,⟨ha,hA,hp,hB⟩,hr⟩ := mem_classes.mp hc
  exact mem_classes.mpr ⟨hl,hu,e,a,b,hd,he,hb.trans h,⟨ha,hA.trans h,hp,hB.trans h⟩,hr⟩

end
end
end Collisions.Progressions

module

public import MixedCube.RepeatedPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Parameters held fixed during the second Cauchy step -/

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

structure Tag where
  g : ℕ
  v : ℕ
  D : ℕ
  i : ℕ
  j : ℕ
deriving DecidableEq

def tag (z : Quad) : Tag :=
  let g := commonPart z.1
  let D := repeated z.2
  ⟨g,commonPart z.2,D,z.1.1/g % D,z.1.2/g % D⟩

def tags (a : ℤ) (I : Finset ℕ) (N W : ℝ) :=
  (focus a I N W).image tag

def packet (a : ℤ) (I : Finset ℕ) (N W : ℝ) (L : Tag) :=
  (focus a I N W).filter fun z => tag z = L

def Tag.code (L : Tag) := (L.g,L.v,L.D,L.i,L.j)

structure Modest (W : ℝ) (L : Tag) : Prop where
  gp : 0 < L.g
  vp : 0 < L.v
  dp : 0 < L.D
  gl : (L.g:ℝ) ≤ W
  vl : (L.v:ℝ) ≤ W
  dl : (L.D:ℝ) ≤ W^3
  il : L.i < L.D
  jl : L.j < L.D

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.modest (hz : w₀ ∈ focus a I N W) : Modest W (tag w₀) := by
  obtain ⟨⟨⟨hq,_⟩,hg⟩,hp,_⟩ := mem_focus.mp hz
  have hn := in_box (mem_product.mp hp.1).1
  have hs := repeated_spec hn
  have hd := Nat.pos_of_dvd_of_pos hs.left hn
  exact ⟨Nat.gcd_pos_of_pos_left _ (h.pos hq),Nat.gcd_pos_of_pos_left _ hn,hd,hg,hp.2.2,
    hs.small hp,Nat.mod_lt _ hd,Nat.mod_lt _ hd⟩

theorem Dyad.tags_bound : ((tags a I N W).card:ℝ) ≤ W^11 := by
  let U := upto W
  let V := upto (W^3)
  let R := range ⌊W^3⌋₊
  let S := U ×ˢ U ×ˢ V ×ˢ R ×ˢ R
  have hc : (tags a I N W).card ≤ S.card := by
    refine card_le_card_of_injOn Tag.code ?_ ?_
    · intro L hl
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
      have hh := h.modest hz
      have hd := Nat.le_floor hh.dl
      exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hh.gp,Nat.le_floor hh.gl⟩,
        mem_product.mpr ⟨mem_Ioc.mpr ⟨hh.vp,Nat.le_floor hh.vl⟩,
          mem_product.mpr ⟨mem_Ioc.mpr ⟨hh.dp,hd⟩,mem_product.mpr
            ⟨mem_range.mpr (hh.il.trans_le hd),mem_range.mpr (hh.jl.trans_le hd)⟩⟩⟩⟩
    rintro ⟨_,_,_,_,_⟩ _ ⟨_,_,_,_,_⟩ _ he
    simpa [Tag.code] using he
  refine le_trans (Nat.cast_le.mpr hc) ?_
  have hw := h.wp
  have hu : (U.card:ℝ) ≤ W := Progressions.upto_card hw.le
  have hv : (V.card:ℝ) ≤ W^3 := Progressions.upto_card (by positivity)
  have hr : (R.card:ℝ) ≤ W^3 := by rw [show R = range ⌊W^3⌋₊ from rfl,card_range];exact Nat.floor_le (by positivity)
  simp only [S,card_product,Nat.cast_mul]
  exact (mul_le_mul hu (mul_le_mul hu (mul_le_mul hv (mul_le_mul hr hr (by positivity)
    (by positivity)) (by positivity) (by positivity)) (by positivity) hw.le)
    (by positivity) hw.le).trans_eq (by ring)

end
end
end Collisions.Marked

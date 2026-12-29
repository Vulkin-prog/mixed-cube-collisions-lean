module

public import MixedCube.SwGoUnits
public import MixedCube.SwGoContent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Finite parameters of a switched sum -/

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

structure Badge where
  i : ℕ
  j : ℕ
  b : ℕ
  seed : ℕ
  y : ℕ
  dir : ℤ

def Badge.baseD (p : Badge) := p.i*p.j*p.b

structure Badge.OK (p : Badge) (U : ℝ) : Prop where
  ip : 0 < p.i
  jp : 0 < p.j
  bp : 0 < p.b
  small : (p.baseD:ℝ) ≤ U
  left : p.seed < p.baseD
  right : p.y < p.baseD
  unit : p.y.Coprime p.baseD
  sign : p.dir ∈ polarity

def labelsAt (U : ℝ) :=
  (((upto U ×ˢ upto U ×ˢ upto U ×ˢ range ⌊U⌋₊ ×ˢ range ⌊U⌋₊ ×ˢ polarity).image
    fun z => Badge.mk z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2).filter
    fun p => p.OK U)

variable {p₃ : Badge}

theorem Badge.OK.wp (hp : p₃.OK U) : 0 < p₃.baseD := Nat.mul_pos (Nat.mul_pos hp.ip hp.jp) hp.bp

theorem Badge.OK.idiv (hp : p₃.OK U) : (p₃.i:ℝ) ≤ U :=
  (Nat.cast_le.mpr <| Nat.le_of_dvd hp.wp (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).trans hp.small
theorem Badge.OK.jdiv (hp : p₃.OK U) : (p₃.j:ℝ) ≤ U :=
  (Nat.cast_le.mpr <| Nat.le_of_dvd hp.wp (dvd_mul_of_dvd_left (dvd_mul_left ..) _)).trans hp.small
theorem Badge.OK.bdiv (hp : p₃.OK U) : (p₃.b:ℝ) ≤ U :=
  (Nat.cast_le.mpr <| Nat.le_of_dvd hp.wp (dvd_mul_left ..)).trans hp.small

theorem label_iff (hu : 0 ≤ U) : p₃ ∈ labelsAt U ↔ p₃.OK U := by
  refine ⟨fun h => (mem_filter.mp h).2,fun hp => mem_filter.mpr ⟨?_,hp⟩⟩
  have hw := Nat.le_floor hp.small
  refine mem_image.mpr ⟨(p₃.i,p₃.j,p₃.b,p₃.seed,p₃.y,p₃.dir),?_,rfl⟩
  simp only [mem_product,FreeNumerator.mem_upto hu,mem_range]
  exact ⟨⟨hp.ip,hp.idiv⟩,⟨hp.jp,hp.jdiv⟩,⟨hp.bp,hp.bdiv⟩,hp.left.trans_le hw,hp.right.trans_le hw,hp.sign⟩

theorem labels_le (hu : 0 ≤ U) : ((labelsAt U).card:ℝ) ≤ 2*U^5 := by
  unfold labelsAt
  refine (Nat.cast_le.mpr ((card_filter_le ..).trans card_image_le)).trans ?_
  simp only [card_product,card_range,Nat.cast_mul,show polarity.card = 2 by simp [polarity]]
  push_cast
  have hh := Progressions.upto_card hu
  have he := Nat.floor_le hu
  rw [show 2*U^5 = U*(U*(U*(U*(U*2)))) by ring]
  gcongr

end
end
end Collisions.Switch

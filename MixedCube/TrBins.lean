module

public import MixedCube.TrMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Total number of mesh cells on all dyads -/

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

namespace SetUp
variable (h₀ : SetUp X ε η μ ν ω z ρ u k)
include h₀
theorem bin_size : Cover X (((dyads X).card*(2*steps X u+1):ℕ):ℝ) (3*u) := by
  have hp := h₀.xp
  have hh : Cover X ((dyads X).card:ℝ) (ε*2) := by
    have hu := FreeNumerator.level_card h₀.scale hp.le
      (le_self_pow₀ h₀.one (by decide : (640:ℕ) ≠ 0))
    have ht := ((h₀.pow ε).nat 2 hp)
    refine ⟨by positivity,le_trans (Nat.cast_le.mpr card_image_le) (hu.trans ?_)⟩
    simpa using ht.le
  have hs : Cover X ((2*steps X u+1:ℕ):ℝ) (ε+2*u) := by
    have hl := Nat.floor_le (by positivity : 0 ≤ X^(2*u))
    have he := Real.one_le_rpow h₀.one (by linarith [h₀.rate] : 0 ≤ 2*u)
    refine ⟨by positivity,le_trans ?_ ((h₀.fix (c:=3) (by norm_num) (by norm_num)).mul
      (h₀.pow _) hp).le⟩
    unfold steps
    push_cast;linarith
  rw [Nat.cast_mul]
  exact (hh.mul hs hp).weaken h₀.one (by linarith [h₀.tiny,h₀.pos])

variable [Fintype ι]

theorem grid_size (hi : Fintype.card ι ≤ k) :
    Cover X ((grid ι X (steps X u)).card:ℝ) (3*u*k) := by
  rw [grid_card,Nat.cast_pow]
  exact (h₀.bin_size.nat _ h₀.xp).weaken h₀.one
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by linarith [h₀.rate]))

theorem dyad_cost (hi : Fintype.card ι ≤ k)
    (hq : 0 < Q) (hQ : Q ≤ X^(1/2+η)) (hw : X^ν ≤ W) (hW : W ≤ X^(2*ν))
    (ha : ∀ i, Plain X (a₀ i)) :
    ∑ q ∈ box Q, wholePrice X (X^(ω/2)) W ρ (steps X u) a₀ q ≤ X^(1-2*u) := by
  have hp := h₀.xp
  have hu := whole_sum (by linarith [h₀.large] : 1 < X) h₀.zpos.le h₀.save hi
    h₀.steps_pos h₀.level h₀.floor hq hQ hw hW ha
  exact hu.trans (((h₀.grid_size hi).mul (h₀.unit.div (le_refl (X^(ω/5))) hp) hp).weaken
    h₀.one (by linarith [h₀.room])).le

end SetUp

end
end
end Collisions.Transfer

module

public import MixedCube.SwTone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The product of two gated phases as a sum over compatible classes -/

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
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}

def Gate (b w r e l c k : ℕ) (o : ℤ) :=
  c.Coprime e ∧ c.Coprime l ∧ k.Coprime c ∧ Meets b w r e l c k o

def gateTone (b w r e l c k : ℕ) (o a : ℤ) (i : ℕ) :=
  if Gate b w r e l c k o then sound c k w r e l a i else 0

namespace Joint
variable (j₁ : Joint e₁ e₂ l₁ l₂)

theorem merge (hw : 0 < w) (hr : 0 < r)
    (hp : (j₁.level w).Coprime c) (hc : c.Coprime (r*j₁.z)) (b k : ℕ)
    (o a : ℤ) (i j : ℕ) :
    gateTone b w r e₁ l₁ c k o a i * conj (gateTone b w r e₂ l₂ c k o a j) =
      ∑ μ ∈ j₁.classes b w r o,
        signal c (j₁.width r w) μ (j₁.level w) (j₁.gap a (i,j)) k := by
  obtain ⟨_,he,hl,he',hl'⟩ := (j₁.core w c r).mp ⟨hp,hc⟩
  by_cases hk : k.Coprime c
  · have H (μ : ℕ) : signal c (j₁.width r w) μ (j₁.level w) (j₁.gap a (i,j)) k =
        if (k:ZMod (j₁.width r w)) = c*μ then ch c
          ((j₁.gap a (i,j):ZMod c)*(j₁.level w:ZMod c)⁻¹*(j₁.width r w*(k:ZMod c)⁻¹)) else 0 := by
      unfold signal
      split_ifs <;> tauto
    simp_rw [H]
    rw [j₁.match_eq hw hr (j₁.ok hp hc),← j₁.tone hp,gateTone,gateTone]
    unfold Gate
    split_ifs <;> first | tauto | simp
  simp [gateTone,Gate,signal,hk]

theorem vanish (hc : c.Coprime (w*r))
    (hf : ¬((j₁.level w).Coprime c ∧ c.Coprime (r*j₁.z))) (b k : ℕ)
    (o a : ℤ) (i j : ℕ) :
    gateTone b w r e₁ l₁ c k o a i * conj (gateTone b w r e₂ l₂ c k o a j) = 0 := by
  unfold gateTone
  split
  next h₁ =>
    split
    next h₂ => exact (hf ((j₁.core ..).mpr ⟨hc,h₁.1,h₁.2.1,h₂.1,h₂.2.1⟩)).elim
    simp
  simp

end Joint

end
end
end Collisions.Switch

module

public import MixedCube.SystemCancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Transferring the mixed average to two independent finite groups -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {P : α → ι → ZMod p} {Q : β → ι → ZMod q} {e : Equiv.Perm α}
    {U : ι → ZMod p → ℂ} {V : ι → ZMod q → ℂ} {ν : ι → ZMod q}
    {s : ι → ℕ} {u₀ : ℕ → ℝ}

variable [Fintype ι] [NeZero p] [NeZero q]


structure Bridge (P : α → ι → ZMod p) (Q : β → ι → ZMod q) (X : ℝ)
    (L : (ι → ZMod q) → Prop) : Prop where
  lift : ∀ a, (∀ i, ((P a i).val:ℝ) ≤ 5*X) → ∃ b, Q b = reduced q P a
  zero : ∀ ν, L ν → ∀ b, planeWave ν (Q b) = 1
  move : ∀ ν, ¬L ν → ∃ S : Finset ι, #S = 4 ∧ (∑ i ∈ S, ν i) ≠ 0 ∧
    (∃ e, Moves P e S) ∧ (∃ e, Moves Q e S)

variable {L₀ : (ι → ZMod q) → Prop}

omit [NeZero p] in
theorem mean_zero [Fintype β] {τ : Equiv.Perm β} (hm : Moves Q τ S)
    (hz : ∑ i ∈ S, ν i ≠ 0) : (𝔼 b, planeWave ν (Q b)) = 0 := by
  let c := wave (∑ i ∈ S, ν i) 1
  have hc : c ≠ 1 := fun hh => by
    have := chord hz
    change 1 ≤ _ * ‖1-c‖ at this
    norm_num [hh] at this
  have he : c * (𝔼 b, planeWave ν (Q b)) = 𝔼 b, planeWave ν (Q b) := by
    rw [mul_expect]
    exact Fintype.expect_equiv τ _ _ fun b => (wave_translate ν (hm b)).symm
  exact (mul_eq_zero.mp (show (c-1) * (𝔼 b, planeWave ν (Q b)) = 0 from
    by rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hc)

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]


omit [NeZero p] [Nonempty α] [Fintype β] [Nonempty β] in
theorem Bridge.relation (h : Bridge P Q X L₀) (hν : L₀ ν)
    (hu : ∀ i, Sample X C δ n (U i)) :
    (𝔼 a, amplitudeAt P U a * planeWave ν (reduced q P a)) = 𝔼 a, amplitudeAt P U a := by
  refine expect_congr rfl fun a _ => ?_
  by_cases ha : ∀ i, ((P a i).val:ℝ) ≤ 5*X
  · obtain ⟨b,hb⟩ := h.lift a ha
    rw [← hb,h.zero ν hν,mul_one]
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  have he : amplitudeAt P U a = 0 := prod_eq_zero (mem_univ i)
    (not_ne_iff.mp fun hn => hi.not_ge ((hu i).support _ hn).2)
  rw [he,zero_mul]

theorem Bridge.single (h : Bridge P Q X L₀) (hu : ∀ i, Sample X C δ n (U i))
    (hn : (n:ℝ) < X/2) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hb : ∀ i, (addOrderOf (ν i):ℝ) ≤ B) :
    ‖(𝔼 a, amplitudeAt P U a * planeWave ν (reduced q P a)) -
      (𝔼 a, amplitudeAt P U a)*(𝔼 b, planeWave ν (Q b))‖ ≤
        saving n (Fintype.card ι) B C δ := by
  by_cases he : L₀ ν
  · rw [h.relation he hu]
    simp_rw [h.zero ν he]
    rw [Fintype.expect_const,mul_one,sub_self,norm_zero]
    unfold saving
    positivity
  obtain ⟨S,hs,hz,⟨_,h₁⟩,⟨_,h₂⟩⟩ := h.move ν he
  rw [mean_zero h₂ hz,mul_zero,sub_zero]
  exact h₁.saving_le hs hu hn hC hδ hb hz

end
end
end Collisions.Separate

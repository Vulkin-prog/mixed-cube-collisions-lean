module

public import MixedCube.SystemBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Separating Fourier inversion from the smooth mixed average -/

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

variable [Fintype ι] [Fintype α] [Fintype β] [NeZero q]


def form (P : α → ι → ZMod p) (U : ι → ZMod p → ℂ) := 𝔼 a, amplitudeAt P U a

def sample (U : ι → ZMod p → ℂ) (V : ι → ZMod q → ℂ) (i : ι) (x : ZMod p) :=
  U i x * V i x.val

def tensor (V : ι → ZMod q → ℂ) (ν : ι → ZMod q) := ∏ i, ft (V i) (ν i)

def cost (V : ZMod q → ℂ) := ∑ x, ‖ft V x‖

theorem tensor_norm (V : ι → ZMod q → ℂ) :
    ∑ ν, ‖tensor V ν‖ = ∏ i, cost (V i) := by
  simp only [tensor,cost,norm_prod,Fintype.prod_sum]

theorem tensor_zero (h : tensor V ν ≠ 0) (i : ι) : ft (V i) (ν i) ≠ 0 :=
  fun he => h (prod_eq_zero (mem_univ i) he)

theorem tensor_expand (V : ι → ZMod q → ℂ) (y : ι → ZMod q) :
    (∏ i, V i (y i)) = ∑ ν, tensor V ν * planeWave ν y := by
  simp only [tensor,planeWave,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => ZMod q) (fun i j => ft (V i) j * wave j (y i))]
  simp only [inversion]

theorem form_periodic (Q : β → ι → ZMod q) (V : ι → ZMod q → ℂ) :
    form Q V = ∑ ν, tensor V ν * 𝔼 b, planeWave ν (Q b) := by
  simp only [form,amplitudeAt,tensor_expand,expect_sum_comm,mul_expect]

theorem form_sample (P : α → ι → ZMod p) (U : ι → ZMod p → ℂ) (V : ι → ZMod q → ℂ) :
    form P (sample U V) = ∑ ν, tensor V ν *
      𝔼 a, amplitudeAt P U a * planeWave ν (reduced q P a) := by
  have he (a : α) : amplitudeAt P (sample U V) a =
      amplitudeAt P U a * ∑ ν, tensor V ν * planeWave ν (reduced q P a) := by
    rw [← tensor_expand]
    simp only [amplitudeAt,sample,reduced,prod_mul_distrib]
  simp only [form,he,mul_sum,expect_sum_comm,mul_expect]
  exact sum_congr rfl fun _ _ => expect_congr rfl fun _ _ => mul_left_comm ..

theorem form_difference (P : α → ι → ZMod p) (Q : β → ι → ZMod q)
    (U : ι → ZMod p → ℂ) (V : ι → ZMod q → ℂ) :
    form P (sample U V) - form P U*form Q V =
    ∑ ν, tensor V ν * ((𝔼 a, amplitudeAt P U a * planeWave ν (reduced q P a)) -
      form P U*(𝔼 b, planeWave ν (Q b))) := by
  rw [form_sample,form_periodic Q V,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end
end
end Collisions.Separate

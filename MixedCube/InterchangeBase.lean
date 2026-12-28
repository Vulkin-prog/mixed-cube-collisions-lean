module

public import MixedCube.ArcSieve
public import KloostermanComplements.ConvolutionInsert
public import KloostermanComplements.Envelope
public import KloostermanComplements.ConvolutionSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two real differences in the directional square -/

namespace Collisions.Cube
open Finset Complements Rows Amplification Sampling.Cubes Spectrum Products Insertion
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}
  {m n i j k v r s : ℤ} {S : Finset ℤ}

variable {p : ℕ} [NeZero p] {h y l t x : ZMod p} {F G : ZMod p → ℂ}
  {H : Finset (ZMod p)} {ξ : ZMod p → ZMod p}


def raw (F : ZMod p → ℂ) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ) (m : ℤ) (h : ZMod p) (n : ℤ) :=
  b n * star (F (h+(m:ZMod p)*n)) * star (wave (ξ h) ((m:ZMod p)*n))

def gate (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (m k : ℤ) (h : ZMod p) :=
  if h ∈ H then star (wave (ξ h) ((m:ZMod p)*k)) else 0

def link (N : ℝ) (b : ℤ → ℂ) (k n : ℤ) :=
  if n+k ∈ dyad N then b (n+k)*star (b n) else 0

def reply (N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ)
    (m k : ℤ) (y : ZMod p) (n : ℤ) :=
  link N b k n * gate H ξ m k (y-(m:ZMod p)*n)

def response (N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ)
    (m k : ℤ) (y : ZMod p) := ∑ n ∈ dyad N, reply N H ξ b m k y n

theorem link_bound (hb : ∀ n ∈ dyad N, ‖b n‖ ≤ 1) (k : ℤ) :
    ∀ n ∈ dyad N, ‖link N b k n‖ ≤ 1 := by
  intro i hi
  unfold link
  split
  · rw [norm_mul,norm_star];exact (mul_le_mul (hb _ ‹_›) (hb _ hi) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · simp

theorem dyad_shift (N : ℝ) {n : ℤ} (hn : n ∈ dyad N) (f : ℤ → ℂ) :
    ∑ i ∈ dyad N, f i = ∑ k ∈ Plane.axis N, if n+k ∈ dyad N then f (n+k) else 0 := by
  rw [← sum_filter]
  exact sum_bij' (fun i _ => i-n) (fun k _ => n+k)
    (fun i hi => mem_filter.mpr ⟨dyad_sub hi hn,by rwa [add_sub_cancel]⟩)
    (fun k hk => (mem_filter.mp hk).2)
    (fun _ _ => add_sub_cancel ..) (fun _ _ => add_sub_cancel_left ..)
    (fun _ _ => by rw [add_sub_cancel])

theorem dyad_square (N : ℝ) (f : ℤ → ℂ) :
    ((‖∑ n ∈ dyad N, f n‖^2:ℝ):ℂ) =
      ∑ k ∈ Plane.axis N, ∑ n ∈ dyad N,
        if n+k ∈ dyad N then f (n+k)*star (f n) else 0 := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,mul_sum,sum_comm (s := Plane.axis N)]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_mul]
  exact dyad_shift N hn (fun i => f i*star (f n))

end
end
end Collisions.Cube

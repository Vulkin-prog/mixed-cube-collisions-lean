module

public import MixedCube.InterchangeLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exchanging the increments before taking the Fourier transform -/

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


def corr (N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ)
    (m k v n : ℤ) (y : ZMod p) :=
  if n+v ∈ dyad N then reply N H ξ b m k y (n+v)*star (reply N H ξ b m k y n) else 0

def swapped (N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ)
    (m k v n : ℤ) (h : ZMod p) :=
  if kept H m v h then
    if n+k ∈ dyad N then modulated N b v (direction ξ v (m,h)) (n+k) *
      star (modulated N b v (direction ξ v (m,h)) n) else 0
  else 0

theorem swap_cell (N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ)
    (m k v n : ℤ) (h : ZMod p) :
    corr N H ξ b m k v n (h+(m:ZMod p)*(↑(n+v:ℤ):ZMod p)) =
      swapped N H ξ b m k v n h := by
  have he : h+(m:ZMod p)*(↑(n+v:ℤ):ZMod p) - m*n = h+(m:ZMod p)*v := by push_cast; ring
  unfold corr reply swapped
  rw [add_sub_cancel_right,he,star_mul,modulated_pair]
  calc
    _ = (if n+v ∈ dyad N then link N b k (n+v)*star (link N b k n) else 0) *
        (gate H ξ m k h*star (gate H ξ m k (h+(m:ZMod p)*v))) := by
      split <;> ring
    _ = _ := by
      rw [swap_link,gate_pair]
      split_ifs <;> simp only [zero_mul,mul_zero]

theorem swap_translate (N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ)
    (m k v n : ℤ) :
    ∑ y, corr N H ξ b m k v n y = ∑ h, swapped N H ξ b m k v n h :=
  (Fintype.sum_equiv (Equiv.addRight ((m:ZMod p)*(↑(n+v:ℤ):ZMod p))) _ _
    fun h => (swap_cell N H ξ b m k v n h).symm).symm

omit [NeZero p] in
theorem sum_swapped (N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ)
    (m v : ℤ) (h : ZMod p) :
    ∑ k ∈ Plane.axis N, ∑ n ∈ dyad N, swapped N H ξ b m k v n h =
    if kept H m v h then ((‖series N (link N b v) (direction ξ v (m,h))‖^2:ℝ):ℂ) else 0 := by
  simp only [swapped,← ite_sum_zero,series,dyad_square,modulated]

end
end
end Collisions.Cube

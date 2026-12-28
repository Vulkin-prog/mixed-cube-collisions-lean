module

public import MixedCube.LayerInsert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Removing one prime preserves all nonempty prime-power layer lower bounds -/

namespace Collisions.Layers
open Finset Real Complements Model
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {ι α : Type*} {m R u v n q p j d : ℕ} {a D B M : ℝ} {S : Finset ι}
    {T : Finset α} {g : α → ℝ} {f : ι → α → ℝ}
    {k : ι → ℕ} {A : Finset (Finset ι)} {w : ι → ℕ → ℝ}


def strip (p : ℕ) (k : ι → ℕ) (i : ι) := if p ∣ k i then k i/p else k i

theorem strip_le (p : ℕ) (k : ι → ℕ) (i : ι) : strip p k i ≤ k i := by
  unfold strip
  split
  · exact Nat.div_le_self _ _
  exact le_rfl

theorem strip_pos (hp : 0 < p) (hk : ∀ i, 0 < k i) (i : ι) : 0 < strip p k i := by
  unfold strip
  split
  next h => exact Nat.div_pos (Nat.le_of_dvd (hk _) h) hp
  exact hk _

theorem strip_same (p : ℕ) (hj : 0 < j) (k : ι → ℕ) (i : ι) :
    p^j ∣ strip p k i ↔ p^(j+1) ∣ k i := by
  unfold strip
  split
  next h => rw [Nat.dvd_div_iff_mul_dvd h,pow_succ']
  next h =>
    exact iff_of_false (fun h' => h ((dvd_pow_self _ hj.ne').trans h'))
      (fun h' => h ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h'))

theorem strip_other (hp : p.Prime) (hq : q.Prime) (he : q ≠ p) (j : ℕ) (k : ι → ℕ) (i : ι) :
    q^j ∣ strip p k i ↔ q^j ∣ k i := by
  unfold strip
  split
  next h =>
    rw [Nat.dvd_div_iff_mul_dvd h]
    exact ⟨fun a => (dvd_mul_left ..).trans a,fun a =>
      (((Nat.coprime_primes hq hp).mpr he).pow_left j).symm.mul_dvd_of_dvd_of_dvd h a⟩
  rfl

variable [Fintype ι]

def layer (k : ι → ℕ) (a : ℕ) := univ.filter (fun i => a ∣ k i)

theorem mem_layer {i : ι} : i ∈ layer k n ↔ n ∣ k i := by simp [layer]

def Repeated (m : ℕ) (k : ι → ℕ) :=
  ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → (layer k (p^j)).Nonempty → m ≤ #(layer k (p^j))

theorem Repeated.peeled (h : Repeated m k) (hp : p.Prime) : Repeated m (strip p k) := by
  intro q hq j hj
  by_cases he : q = p
  · subst q
    have hu : layer (strip p k) (p^j) = layer k (p^(j+1)) := by
      ext i
      rw [mem_layer,mem_layer,strip_same p hj]
    rw [hu]
    exact h p hp _ (Nat.succ_pos j)
  have hu : layer (strip p k) (q^j) = layer k (q^j) := by
    ext i
    rw [mem_layer,mem_layer,strip_other hp hq he]
  rw [hu]
  exact h q hq j hj

theorem recover (p : ℕ) (k : ι → ℕ) : attachLayer (layer k p) p (strip p k) = k := by
  funext i
  simp only [attachLayer,mem_layer,strip]
  split
  next h => exact Nat.div_mul_cancel h
  rfl

end
end
end Collisions.Layers

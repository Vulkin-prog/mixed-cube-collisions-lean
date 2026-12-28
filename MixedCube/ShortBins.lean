module

public import MixedCube.CommonPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Grouping the primes and the moduli by their integer parts -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}


def piece (x H : ℝ) (p : ℤ) := ⌊256*x*p/H⌋

theorem piece_mem (hx : 1 ≤ E) (hh : 0 < H) (hp : 0 < p) (hu : (p:ℝ) ≤ 64*H) :
    piece E H p ∈ Plane.axis (16384*E) := by
  have hp' : 0 < E := by linarith
  have hs : 0 ≤ 256*E*p/H := by positivity
  rw [mem_axis,piece,abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hs)]
  refine (Int.floor_le _).trans ((div_le_iff₀ hh).mpr ?_)
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 256*E)).trans_eq (by ring)

theorem piece_close (hx : 0 < E) (hh : 0 < H)
    (he : piece E H p = piece E H q) : E*|(p:ℝ)-q| ≤ H/256 := by
  unfold piece at he
  have ht : |256*E*p/H-256*E*q/H| ≤ 1 := by
    have hu := Int.floor_le (256*E*p/H)
    have hv := Int.lt_floor_add_one (256*E*p/H)
    rw [he] at hu hv
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (256*E*q/H)],
      by linarith [Int.floor_le (256*E*q/H)]⟩
  rw [← sub_div,← mul_sub,abs_div,abs_of_pos hh,div_le_iff₀ hh,
    abs_mul,abs_of_pos (by positivity : 0 < 256*E)] at ht
  linarith

def tag (w : Stage) (a : Atom) :=
  (key a,piece w.x w.Q a.q,piece w.x w.L a.p)

structure Sample (w : Stage) (a : Atom) : Prop where
  q : a.q ∈ dyad w.Q
  n : a.n ∈ dyad w.N
  m : a.m ∈ dyad w.M
  p : a.p ∈ w.pool
  cop : IsCoprime a.q w.a
  rel : a.q ∣ a.m*a.n-w.a
  off : a.m*a.n ≠ w.a

def atoms (w : Stage) :=
  (((dyad w.Q ×ˢ dyad w.N ×ˢ dyad w.M ×ˢ w.pool).image pack).filter
    (fun a => IsCoprime a.q w.a ∧ a.q ∣ a.m*a.n-w.a ∧ a.m*a.n ≠ w.a))

@[simp] theorem mem_atoms : z₁ ∈ atoms w ↔ Sample w z₁ := by
  rw [atoms,mem_filter]
  constructor
  · rintro ⟨hh,hc,hr,ho⟩
    obtain ⟨⟨q,n,m,p⟩,hi,rfl⟩ := mem_image.mp hh
    simp only [mem_product] at hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,hc,hr,ho⟩
  · intro h
    exact ⟨mem_image.mpr ⟨(z₁.q,z₁.n,z₁.m,z₁.p),mem_product.mpr ⟨h.q,
      mem_product.mpr ⟨h.n,mem_product.mpr ⟨h.m,h.p⟩⟩⟩,rfl⟩,h.cop,h.rel,h.off⟩

namespace Sample
variable (h₁ : Sample w z₁)
include h₁

theorem qpos : 0 < z₁.q := pos_dyad h₁.q
theorem npos : 0 < z₁.n := pos_dyad h₁.n
theorem mpos : 0 < z₁.m := pos_dyad h₁.m
theorem ppos : 0 < z₁.p := Stage.pool_pos h₁.p
theorem prime : Prime z₁.p := (Stage.pool_prime h₁.p).1
theorem qm : IsCoprime z₁.q z₁.m := (coprime_on_support h₁.cop h₁.rel).1
theorem qn : IsCoprime z₁.q z₁.n := (coprime_on_support h₁.cop h₁.rel).2
theorem qsize : w.Q < (z₁.q:ℝ) ∧ (z₁.q:ℝ) ≤ 2*w.Q := mem_dyad.mp h₁.q
theorem nsize : w.N < (z₁.n:ℝ) ∧ (z₁.n:ℝ) ≤ 2*w.N := mem_dyad.mp h₁.n
theorem msize : w.M < (z₁.m:ℝ) ∧ (z₁.m:ℝ) ≤ 2*w.M := mem_dyad.mp h₁.m
theorem psize : w.L < (z₁.p:ℝ) ∧ (z₁.p:ℝ) ≤ 64*w.L := (Stage.pool_prime h₁.p).2

end Sample

end
end
end Collisions.Bilinear

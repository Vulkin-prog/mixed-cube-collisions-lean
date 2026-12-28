module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
Equal frequencies in a mixed cube and primes in arithmetic progressions.
Brice Pouly. CC BY 4.0. Substantial assistance from OpenAI Codex (GPT-6).
Original file on Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

A finite Fourier bound with bounded fibres. Take M = 8, multiply the
values of one of the two maps by the nonzero multiplier, and restrict
the sets to any subrectangle away from the poles. The other results
check individual identities and sizes. The analytic estimates and the
theorems on prime distribution are outside this file.
-/

@[expose] public section
namespace Collisions
open Finset
open scoped ComplexConjugate
noncomputable section

section Axes
variable {ι κ F : Type*} [Field F] [Fintype F] [DecidableEq F]

def packet (s : Finset ι) (A : ι → F) (c : ι → ℂ) (z : F) : ℂ :=
  ∑ i ∈ s with A i = z, c i

omit [Field F] in
lemma packet_bound (s : Finset ι) (A : ι → F) (c : ι → ℂ) (M : ℕ)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) (ha : ∀ z, (s.filter fun i => A i = z).card ≤ M) :
    ∑ z : F, ‖packet s A c z‖ ^ 2 ≤ (M : ℝ) * s.card := by
  calc
    _ ≤ ∑ z : F, (M : ℝ) * ∑ _i ∈ s with A _i = z, (1 : ℝ) := by
      refine sum_le_sum fun z _ => ?_
      let t := s.filter fun i => A i = z
      have h : ‖packet s A c z‖ ≤ (t.card : ℝ) := by
        refine (norm_sum_le t c).trans ?_
        calc
          _ ≤ ∑ _i ∈ t, (1 : ℝ) :=
            sum_le_sum fun i hi => hc i (mem_filter.mp hi).1
          _ = _ := by simp
      simp only [sum_const, nsmul_eq_mul, mul_one]
      have h' : (t.card : ℝ) ≤ M := by exact_mod_cast ha z
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
        (by rw [sq]; exact mul_le_mul_of_nonneg_right h' (by positivity))
    _ = _ := by
      rw [← mul_sum, sum_fiberwise s A (fun _ => (1 : ℝ))]
      simp

lemma parseval (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (d : F → ℂ) :
    ∑ u : F, ‖∑ v : F, d v * ψ (u*v)‖ ^ 2 =
      (Fintype.card F : ℝ) * ∑ v : F, ‖d v‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj, map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  have h (w : F) : ∑ u : F, d v * ψ (u*v) * (conj (d w) * conj (ψ (u*w))) =
      d v * conj (d w) * (∑ u : F, ψ (u*(v-w))) := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    ring
  simp_rw [h, AddChar.sum_mulShift _ hψ, sub_eq_zero]
  simp [mul_comm]

theorem two_axes (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (s : Finset ι) (t : Finset κ) (A : ι → F) (B : κ → F)
    (c : ι → ℂ) (d : κ → ℂ) (M : ℕ)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) (hd : ∀ j ∈ t, ‖d j‖ ≤ 1)
    (ha : ∀ z, (s.filter fun i => A i = z).card ≤ M)
    (hb : ∀ z, (t.filter fun j => B j = z).card ≤ M) :
    ‖∑ i ∈ s, ∑ j ∈ t, c i * d j * ψ (A i * B j)‖ ^ 2 ≤
        (M : ℝ)^2 * s.card * t.card * Fintype.card F := by
  let G (u : F) := ∑ v : F, packet t B d v * ψ (u*v)
  have grouped : (∑ i ∈ s, ∑ j ∈ t, c i * d j * ψ (A i * B j)) =
      ∑ u : F, packet s A c u * G u := by
    rw [← sum_fiberwise s A (fun i => ∑ j ∈ t, c i * d j * ψ (A i * B j))]
    refine sum_congr rfl fun u _ => ?_
    unfold G packet
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2, ← sum_fiberwise t B (fun j => c i * d j * ψ (u * B j)),
        mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2, mul_assoc]
  rw [grouped]
  have left := packet_bound s A c M hc ha
  have right : ∑ u : F, ‖G u‖^2 ≤
      (Fintype.card F : ℝ)*((M : ℝ)*t.card) := by
    unfold G
    rw [parseval ψ hψ]
    exact mul_le_mul_of_nonneg_left (packet_bound t B d M hd hb) (by positivity)
  calc
    _ ≤ (∑ u : F, ‖packet s A c u * G u‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ u : F, ‖packet s A c u‖ * ‖G u‖)^2 := by simp only [norm_mul]
    _ ≤ (∑ u : F, ‖packet s A c u‖^2) * ∑ u : F, ‖G u‖^2 :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ((M : ℝ) * s.card) * ((Fintype.card F : ℝ)*((M : ℝ)*t.card)) :=
      mul_le_mul left right (by positivity) (by positivity)
    _ = _ := by ring

/-- The subrectangle bound in the paper, squared, on the prime field. -/
theorem eight {p : ℕ} [Fact p.Prime] (C : ZMod p) (hC : C ≠ 0)
    (s : Finset ι) (t : Finset κ) (A : ι → ZMod p) (B : κ → ZMod p)
    (c : ι → ℂ) (d : κ → ℂ)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) (hd : ∀ j ∈ t, ‖d j‖ ≤ 1)
    (ha : ∀ z, (s.filter fun i => A i = z).card ≤ 8)
    (hb : ∀ z, (t.filter fun j => B j = z).card ≤ 8) :
    ‖∑ i ∈ s, ∑ j ∈ t, c i * d j * ZMod.stdAddChar (C*(A i * B j))‖ ^ 2 ≤
        64 * (s.card : ℝ) * t.card * p := by
  have hp : (ZMod.stdAddChar.mulShift C).IsPrimitive :=
    AddChar.IsPrimitive.of_ne_one (ZMod.isPrimitive_stdAddChar p hC)
  simpa only [AddChar.mulShift_apply, ZMod.card, Nat.cast_ofNat,
    show (8 : ℝ)^2 = 64 by norm_num] using
    two_axes _ hp s t A B c d 8 hc hd ha hb

end Axes

/-- After summing the lifts, the two-edge transform is a square.
    The modulus need not be prime. -/
theorem two_edges (d : ℕ) [NeZero d] (l c : ZMod d) :
    (∑ a : (ZMod d)ˣ, ∑ b : (ZMod d)ˣ,
      ZMod.stdAddChar (l*((a : ZMod d)-(b : ZMod d))-c*((↑(a⁻¹) : ZMod d)-(↑(b⁻¹) : ZMod d)))) =
    ((‖∑ a : (ZMod d)ˣ, ZMod.stdAddChar (l*(a : ZMod d)-c*(↑(a⁻¹) : ZMod d))‖^2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

section Coordinates
variable {R : Type*} [CommRing R]

theorem quadratic_rows (a b c d e f : R) :
    a^2*(2*c*d*f^2-2*e*f*d^2)-2*a*b*(c^2*f^2-e^2*d^2)+
        b^2*(c^2*(2*e*f)-e^2*(2*c*d)) = 2*(a*d-b*c)*(a*f-b*e)*(c*f-d*e) := by
  ring

/-- The parallel displacement formula, after clearing the two squared lengths.
    This identity does not require the matrix of the change to be integral. -/
theorem parallel (a b c d x y m n : R) :
    (x^2+y^2)*((a*m+b*n)*(a*x+b*y)+(c*m+d*n)*(c*x+d*y))-
      (m*x+n*y)*((a*x+b*y)^2+(c*x+d*y)^2) =
    (x*n-y*m)*((a*x+b*y)*(b*x-a*y)+(c*x+d*y)*(d*x-c*y)) := by
  ring

theorem third (a b c x h k l : R) :
    let f := fun y => a*y^2+b*y+c
    f x - f (x+h) - f (x+k) - f (x+l) + f (x+h+k) + f (x+h+l) +
        f (x+k+l) - f (x+h+k+l) = 0 := by
  dsimp
  ring

theorem restrict_line (j J r R' t m n d s l : R)
    (hm : l*m=j*s+r*t) (hn : l*n=J*s+R'*t) (hv : j*R'-J*r=l*d) :
    l*(R'*m-r*n-d*s)=0 := by
  linear_combination R'*hm - r*hn + s*hv

end Coordinates

section Margins

/-- Write r for the nonnegative exponent of 1/ρ, m for that of M
and n for that of N. Verify the small-M branch, respectively the
large-M branch, of the edge argument and the errors in the path count. -/
theorem graph_small (r m n : ℚ) (ha : m+n=1)
    (hs : m≤13*r/2) (ht : 20*r<1) :
    4*r+m<n ∧ 4*r<n-m ∧ 5*r<n := by
  repeat' constructor
  all_goals linarith

theorem graph_large (r m n : ℚ) (hr : 0 ≤ r) (ha : m+n=1)
    (hm : m≤n) (hs : 13*r/2<m) (ht : 20*r<1) :
    6*r<m ∧ 4*r+6*r<n ∧ 3*r+12*r<1 ∧ 10*r+12*r<1+m ∧
    6*r+3*r<n ∧ 7*r<n := by
  repeat' constructor
  all_goals linarith

theorem graph_shift (r m n : ℚ) (ha : m+n=1)
    (hm : m≤n) (hs : 4*r<m) (ht : 20*r<1) :
    5*r+3*r<n ∧ 6*r+r+2*r<n ∧ 6*r+3*r<n ∧
    (m≤9*r → 11*r<n) ∧ (9*r<m → 3*(5*r)/2<m ∧ 5*r/2+2*r<m) ∧
    2*r+2*r<m ∧ 10*r+2*r<1 ∧ 21*r+2*r<1+m := by
  repeat' constructor
  all_goals first | (intro h; constructor <;> linarith) | (intro h; linarith) | linarith

theorem reciprocal_difference (l m n : ℚ) :
    n*(n-l)-m*(m-l) = (n-m)*(m+(n-l)) := by ring

/-- Absorb the second alternative after choosing the scale of neighbours. -/
theorem absorb_shift (N D B U V : ℝ) (hb : 0 ≤ B)
    (hu : 0 ≤ U) (hv : U*(D*V)<N)
    (h : N*B ≤ U * max 1 (D*B*V)) : N*B ≤ U := by
  rcases le_total (D*B*V) 1 with h₁ | h₂
  · simpa only [max_eq_left h₁, mul_one] using h
  · rw [max_eq_right h₂] at h
    by_cases hz : B=0
    · simpa [hz] using hu
    have := mul_lt_mul_of_pos_right hv (lt_of_le_of_ne hb (Ne.symm hz))
    nlinarith

theorem model (γ σ : ℚ) (h : 0 < σ) (hγ : σ < γ/8) (hs : σ < 1/40) :
    2*σ < γ/4 ∧ 2*σ < 1/20 ∧ 3*σ < γ ∧ 2*σ < 1/6 ∧
    5*σ < γ ∧ 5*σ < 1/6 := by
  repeat' constructor
  all_goals linarith

theorem estimates :
    ((2:ℚ)/15)/8 = 1/60 ∧ (1:ℚ)/60/8 = 1/480 ∧
    (1:ℚ)/60/40=1/2400 ∧ 1.001/(60:ℚ)<0.018 ∧
    (0.999:ℚ)/80-0.002/5>0.012 ∧ 0.001+(0.018:ℚ)/2-0.012 < -0.001 ∧
    (54:ℚ)+98+4+1-0.04*4800 = -35 ∧
    (0.48:ℚ)*4800/256=9 ∧ (9600:ℚ)/480=20 := by
  norm_num

theorem costs (ρ ε : ℚ) (hp : 0 < ρ) (hr : ρ < 1/2) (he : 24*ε=1-2*ρ) :
    15+6*ε+10*ρ-9600/480 < -4*ε ∧ -2+6*ε < -4*ε ∧
    5+12*ε+8*ρ-9 < -4*ε ∧ 3*ε+2*ρ-1 < -4*ε ∧
    (1-2*ρ)/300000 < ε/(2*4800) := by
  repeat' constructor
  all_goals linarith

theorem choice (η : ℚ) (hp : 0 < η) (h : η < 1/19200) :
    ∃ θ δ ρ₀ ρ : ℚ, η < θ ∧ θ < δ ∧ δ < ρ₀/9600 ∧
       ρ₀ < ρ ∧ 0 < ρ ∧ ρ < 1/2 := by
  let d := (1/19200-η)/5
  refine ⟨η+d, η+2*d, 9600*(η+3*d), 9600*(η+4*d), ?_⟩
  unfold d
  repeat' constructor
  all_goals linarith

end Margins
end
end Collisions

end

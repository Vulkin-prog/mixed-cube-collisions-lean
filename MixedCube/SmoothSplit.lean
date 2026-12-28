module

public import MixedCube.SquareStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Separating the part supported on the prime divisors of d -/

namespace Collisions.Pairs
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {d D n j : ℕ}

def Smooth (d D : ℕ) := ∃ i : ℕ, D ∣ d^i

theorem smooth_split (d : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ D k : ℕ, n = D*k ∧ Smooth d D ∧ k.Coprime d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n.Coprime d
    · exact ⟨1,n,(one_mul n).symm,⟨0,one_dvd _⟩,h⟩
    obtain ⟨p,hp,he⟩ := Nat.exists_prime_and_dvd (show n.gcd d ≠ 1 from h)
    have h1 := he.trans (Nat.gcd_dvd_left ..)
    have h2 := he.trans (Nat.gcd_dvd_right ..)
    obtain ⟨D,k,hk,⟨i,hi⟩,hc⟩ := ih (n/p) (Nat.div_lt_self hn hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hn h1) hp.pos)
    refine ⟨D*p,k,?_,⟨i+1,by rw [pow_succ]; exact mul_dvd_mul hi h2⟩,hc⟩
    rw [mul_right_comm,← hk,Nat.div_mul_cancel h1]

theorem Smooth.coprime {k : ℕ} (h : Smooth d D) (hc : k.Coprime d) : k.Coprime D := by
  obtain ⟨i,hi⟩ := h
  exact (hc.pow_right i).of_dvd_right hi

/-- Each exponent is separated into a multiple of j and a remainder. -/
theorem Smooth.power (h : Smooth d D) (hd : 0 < d) (hD : 0 < D) (hj : 0 < j) :
    ∃ a b : ℕ, a ∣ d^j ∧ D = a*b^j := by
  obtain ⟨i,hi⟩ := h
  let f := Finsupp.mapRange (fun m : ℕ => m / j) (Nat.zero_div j) D.factorization
  have hf : f ≤ D.factorization := fun p => Nat.div_le_self _ _
  let b := f.prod (· ^ ·)
  have he (p : ℕ) : b.factorization p = D.factorization p/j := by
    rw [show b = f.prod (· ^ ·) from rfl,
      Nat.factorization_prod_pow_eq_self_of_le_factorization hf]
    rfl
  have hb : 0 < b := Nat.pos_of_dvd_of_pos (Nat.prod_pow_dvd_of_le_factorization hf) hD
  have hk : b^j ∣ D := by
    rw [← Nat.factorization_le_iff_dvd (by positivity) hD.ne',Nat.factorization_pow]
    intro p
    rw [smul_apply,smul_eq_mul,he]
    exact Nat.mul_div_le ..
  refine ⟨D/b^j,b,?_,(Nat.div_mul_cancel hk).symm⟩
  have ha := Nat.div_pos (Nat.le_of_dvd hD hk) (pow_pos hb j)
  rw [← Nat.factorization_le_iff_dvd ha.ne' (by positivity),Nat.factorization_div hk,
    Nat.factorization_pow,Nat.factorization_pow]
  intro p
  rw [Finsupp.tsub_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,he,
    ← Nat.mod_eq_sub_mul_div]
  by_cases h0 : d.factorization p = 0
  · have hl := (Nat.factorization_le_iff_dvd hD.ne' (pow_ne_zero i hd.ne')).mpr hi p
    rw [Nat.factorization_pow,smul_apply,smul_eq_mul,h0,mul_zero] at hl
    simp [Nat.eq_zero_of_le_zero hl]
  · exact (Nat.mod_lt _ hj).le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0))

end
end
end Collisions.Pairs

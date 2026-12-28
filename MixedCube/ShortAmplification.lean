module

public import MixedCube.ShortProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Linearizing the raw sum with the common pool and two short bins -/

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


def Controlled (w : Stage) (F : ℤ → ℂ) :=
  (∀ m, ‖F m‖ ≤ 1) ∧ (∀ m, F m ≠ 0 → m ∈ dyad w.M ∧ (m.gcd w.a:ℝ) ≤ w.A)

theorem Controlled.off (hf : Controlled w F) (hn : m*n = w.a) : F m = 0 := by
  by_contra he
  obtain ⟨hm,hc⟩ := hf.2 m he
  have hh := Int.gcd_eq_left (pos_dyad hm).le (show m ∣ w.a from ⟨n,hn.symm⟩)
  exact (w.short.trans (mem_dyad.mp hm).1).not_ge (by rw [← hh,Int.cast_natCast];exact hc)

def slots (w : Stage) := square (2*w.N) ×ˢ square (16384*w.x)

theorem Sample.slot (h : Sample w z₁) : tag w z₁ ∈ slots w := by
  rw [slots,tag,mem_product,mem_square,key,Plane.square,mem_product]
  have ht : 0 ≤ ((z₁.q*z₁.p % z₁.n:ℤ):ℝ) :=
    by exact_mod_cast Int.emod_nonneg (z₁.q*z₁.p) h.npos.ne'
  have hu := (Int.cast_lt (R := ℝ)).mpr (Int.emod_lt_of_pos (z₁.q*z₁.p) h.npos)
  rw [abs_of_pos (w.np.trans h.nsize.1),abs_of_nonneg ht]
  exact ⟨⟨h.nsize.2,hu.le.trans h.nsize.2⟩,
    piece_mem w.xone w.qp h.qpos (by linarith [h.qsize.2,w.qp]),
    piece_mem w.xone w.lp h.ppos h.psize.2⟩

theorem slots_card (w : Stage) : ((slots w).card:ℝ) ≤ w.x^3*w.N^2 := by
  rw [slots,card_product,Nat.cast_mul]
  have hh := square_size (by linarith [w.none] : 1 ≤ 2*w.N)
  have ht := square_size (by linarith [w.xone] : 1 ≤ 16384*w.x)
  refine (mul_le_mul hh ht (by positivity) (by positivity)).trans ?_
  have hs : 36*9*16384^2 ≤ w.x := by linarith [w.large]
  exact (le_of_eq (by ring : _ = (36*9*16384^2)*w.x^2*w.N^2)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
      (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring))

theorem common_average (hf : Controlled w F) (ξ γ : ℤ → ℂ) :
    (∑ a ∈ atoms w, ξ (key a).1 * signalA F γ a) =
      (w.pool.card:ℂ) * ∑ q ∈ dyad w.Q with IsCoprime q w.a,
        γ q * response w.M w.N w.a F ξ q := by
  rw [atoms,sum_filter,sum_image pack_inj.injOn,sum_product,sum_filter,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [sum_product,pack,key,signalA]
  by_cases hc : IsCoprime q w.a
  · simp only [hc,true_and,ite_true,response,mul_sum,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    refine sum_congr rfl fun m _ => ?_
    by_cases he : m*n = w.a
    · simp [he,hf.off he]
    simp only [ne_eq,he,not_false_eq_true,and_true]
    simp [mul_assoc,mul_comm,mul_left_comm]
  simp [hc]

theorem amplify_short (hf : Controlled w F) (hξ : ∀ n, ‖ξ n‖ ≤ 1) :
    ∃ γ : ℤ → ℂ, (∀ q, ‖γ q‖ ≤ 1) ∧
      (w.pool.card * raw w.M w.N w.Q w.a F ξ : ℝ)^2 ≤
        w.x^3*w.N^2*‖∑ e ∈ firstPairs w, doubled (signalA F γ) e‖ := by
  let γ (q : ℤ) := polar (response w.M w.N w.a F ξ q)
  have he : ‖∑ a ∈ atoms w, ξ (key a).1 * signalA F γ a‖ =
      w.pool.card * raw w.M w.N w.Q w.a F ξ := by
    rw [common_average hf,norm_mul,Complex.norm_natCast,raw]
    simp only [γ,polar_apply,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  refine ⟨γ,fun _ => polar_norm _,?_⟩
  rw [← he]
  exact square_by (tag w) (fun _ ha => (mem_atoms.mp ha).slot) (slots_card w)
    (fun z => ξ z.1.1) (fun _ => hξ _) _

end
end
end Collisions.Bilinear

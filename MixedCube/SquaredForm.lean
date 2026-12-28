module

public import MixedCube.FirstForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The exact kernel square and domination by translated intervals -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}
open Progressions (Thin large_squares)
open Progressions (pair pair_apply common)
variable {Λ : ℕ → ℂ}

def stripe (Λ G : ℕ → ℂ) (z : Quad) :=
  (Λ z.1.1 * conj (Λ z.1.2)) * (G z.2.1 * conj (G z.2.2))

theorem stripe_bound (hΛ : ∀ q, ‖Λ q‖ ≤ 1) (hg : Point N Z G)
    (hz : w₀ ∈ grid I N) : ‖stripe Λ G w₀‖ ≤ Z^2 := by
  obtain ⟨_,hu,hv⟩ := mem_grid.mp hz
  simp only [stripe,norm_mul,Complex.norm_conj]
  rw [sq]
  exact (mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _) (hΛ _)).trans (hΛ _))).trans
      (mul_le_mul (hg _ hu) (hg _ hv) (norm_nonneg _) ((norm_nonneg _).trans (hg _ hu)))

def energy (F : ℕ → ℂ) (m : ℕ) := ((‖F m‖^2:ℝ):ℂ)

theorem Dyad.form_sq (h : Dyad a I Q N W Z) (m : ℕ) :
    energy (form a W I N Λ G) m = ∑ z ∈ grid I N, stripe Λ G z * del a W z m := by
  rw [energy,Complex.ofReal_pow,← Complex.mul_conj']
  simp only [form,map_sum,map_mul,grid,sum_product]
  rw [sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have : NeZero d := ⟨(h.pos hd).ne'⟩
  simp only [mul_sum,sum_mul,delta_real (h.cp' hd)]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [stripe,del,Pi.mul_apply,shift]
  ring

theorem Dyad.form_test (h : Dyad a I Q N W Z) (P : Test) :
    P (energy (form a W I N Λ G)) =
      ∑ z ∈ grid I N, stripe Λ G z * P (del a W z) := by
  have he : energy (form a W I N Λ G) =
      ∑ z ∈ grid I N, stripe Λ G z • del a W z := by
    ext m
    simp only [h.form_sq m,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he,map_sum]
  simp only [map_smul,smul_eq_mul]

def Plateau (M : ℝ) (t k : ℕ) := ∀ n ∈ box M, t ≤ n ∧ n < t+k

theorem Plateau.mass (h : Plateau M t k) (F : ℕ → ℂ) :
    ∑ m ∈ box M, ‖F m‖^2 ≤ ∑ j ∈ range k, ‖F (t+j)‖^2 := by
  let S := (box M).image fun m => m-t
  have hi : S ⊆ range k := by
    intro i hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := h m hm;omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _))
  refine le_of_eq (sum_bij (fun m _ => m-t) (fun _ hm => mem_image_of_mem _ hm)
    ?_ (fun _ hi => by obtain ⟨i,hi,he⟩ := mem_image.mp hi;exact ⟨i,hi,he⟩) (fun i hi => ?_))
  · intro i hi j hj he
    have := h i hi
    have := h j hj
    omega
  rw [Nat.add_sub_of_le (h i hi).1]

theorem average_plateau (hE : E.Nonempty) (hp : ∀ i ∈ E, Plateau M (b₀ i) k)
    (F : ℕ → ℂ) : ∑ m ∈ box M, ‖F m‖^2 ≤ ‖blocks E b₀ k (energy F)‖ := by
  have hc : 0 < (E.card:ℝ) := by exact_mod_cast hE.card_pos
  simp only [blocks_apply,block_apply,energy,← Complex.ofReal_sum,norm_mul,norm_inv,
    Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg (by positivity :
      0 ≤ ∑ i ∈ E, ∑ j ∈ range k, ‖F (b₀ i+j)‖^2)]
  rw [le_inv_mul_iff₀ hc,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => (hp i hi).mass F

end
end
end Collisions.Marked

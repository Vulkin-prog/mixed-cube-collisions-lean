module

public import MixedCube.CollectSides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Removing short products before ordering the remaining intervals -/

namespace Collisions.Progressions
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

variable {M₀ N₀ R₀ R₁ Y₀ Z₀ ξ₀ β₀ α₀ γ γ₀ : ℝ} {P₁ P₂ P₃ : Test}
  {t₁ t₂ t₃ z₁ z₂ ν μ ξ₁ σ ω ζ τ θ₀ ρ₀ s₁ s₂ : ℝ}

variable {r₁ r₂ r₃ r₄ r₅ r₆ : Side} {p p' p₁ p₂ p₃ p₄ p₀ p₅ : List Side}
    {k₀ l₁ : ℕ} {s₀ : ℝ}


def ShortPart (p : List Side) :=
  ∃ a b, p.Perm (a++b) ∧ 3/10000 ≤ totalPower a ∧ totalPower a ≤ 165/1000

def Tiny (p : List Side) := totalPower p < 3/10000

def Major (p : List Side) := ∀ r ∈ p, 165/1000 < r.power

def Ordered (p : List Side) := p.Pairwise fun r s => s.power ≤ r.power

theorem extract (p : List Side) :
    ShortPart p ∨ ∃ a b, p.Perm (a++b) ∧ Tiny a ∧ Major b := by
  induction p with
  | nil => exact .inr ⟨[],[],.refl _,by norm_num [Tiny],by simp [Major]⟩
  | cons r p ih =>
    rcases ih with ⟨a,b,hp,hl,hr⟩|⟨a,b,hp,ht,hm⟩
    · exact .inl ⟨a,r::b,List.perm_cons_append_cons _ hp,hl,hr⟩
    by_cases h : 165/1000 < r.power
    · exact .inr ⟨a,r::b,List.perm_cons_append_cons _ hp,ht,List.forall_mem_cons.mpr ⟨h,hm⟩⟩
    by_cases h' : 3/10000 ≤ r.power
    · exact .inl ⟨[r],p,.refl _,by simpa using h',by simpa using le_of_not_gt h⟩
    rcases lt_or_ge (totalPower (r::a)) (3/10000) with hl|hl
    · exact .inr ⟨r::a,b,hp.cons _,hl,hm⟩
    exact .inl ⟨r::a,b,hp.cons _,hl,by rw [power_cons];unfold Tiny at ht;linarith⟩

theorem ordered_list (p : List Side) : ∃ a, p.Perm a ∧ Ordered a := by
  let le (r s : Side) := decide (s.power ≤ r.power)
  refine ⟨_,(p.mergeSort_perm le).symm,?_⟩
  have ht (a b c) : le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun h h' => h'.trans h
  have he (a b) : (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  simpa only [Ordered,le,decide_eq_true_eq] using List.pairwise_mergeSort ht he p

theorem Major.sum (hm : Major p) : 165/1000 * p.length ≤ totalPower p := by
  induction p with
  | nil => simp
  | cons r p ih =>
    obtain ⟨hr,hp⟩ := List.forall_mem_cons.mp hm
    rw [power_cons,List.length_cons,Nat.cast_succ]
    linarith [ih hp]

theorem sorted_parts (h : Packed X ε p) :
    ShortPart p ∨ ∃ a b, p.Perm (a++b) ∧ 0 ≤ totalPower a ∧ Tiny a ∧ Major b ∧ Ordered b ∧
      b.length ≤ 6 := by
  rcases extract p with h'|⟨a,b,hp,ht,hm⟩
  · exact .inl h'
  obtain ⟨c,hc,ho⟩ := ordered_list b
  have ha := power_nn (p:=a) fun r hr => h.pos _ (hp.mem_iff.mpr (List.mem_append_left b hr))
  have hl := (power_perm hp).symm.trans h.mass
  rw [power_append] at hl
  have hh : (b.length:ℝ) < 7 := by linarith [hm.sum]
  have hh' : b.length < 7 := by exact_mod_cast hh
  exact .inr ⟨a,c,hp.trans (hc.append_left a),ha,ht,fun r hr => hm r (hc.mem_iff.mpr hr),ho,
    by rw [← hc.length_eq];omega⟩

end
end
end Collisions.Progressions

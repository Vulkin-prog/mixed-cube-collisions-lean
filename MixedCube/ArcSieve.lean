module

public import MixedCube.GreedySieve
public import KloostermanComplements.Popular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The unnormalised arc estimate on a finite grid -/

namespace Collisions.Cube
open Finset Complements Rows Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}
  {m n i j k v r s : ℤ} {S : Finset ℤ}


variable {ι : Type*} {p : ℕ} {I : Finset ι} {f : ι → ℝ}

theorem window_max (I : Finset ι) (f : ι → ℝ) (N : ℝ) :
    ∃ b, ∀ c, (window I f N c).card ≤ (window I f N b).card := by
  let U := I.powerset.filter fun A => ∃ c, window I f N c = A
  have he (c : ℝ) : window I f N c ∈ U :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),c,rfl⟩
  obtain ⟨A,hA,hmax⟩ := U.exists_max_image card ⟨_,he 0⟩
  obtain ⟨b,rfl⟩ := (mem_filter.mp hA).2
  exact ⟨b,fun c => hmax _ (he c)⟩

def series (N : ℝ) (b : ℤ → ℂ) (t : ℝ) :=
  ∑ n ∈ dyad N, b n * PrimeVariance.phase (n*t)

theorem arc_sieve (hn : 1 ≤ N) (hp : 0 < p) (hb : ∀ i ∈ dyad N, ‖b i‖ ≤ 1)
    (hf : ∀ i ∈ I, ∃ z : ℤ, (p:ℝ)*f i = z) :
    ∃ c : ℝ, ∑ i ∈ I, ‖series N b (f i)‖^2 ≤
      (window I f N c).card * (120*N^2) := by
  obtain ⟨c,hc⟩ := window_max I f N
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨U,hU,hs,hh⟩ := greedy hn' (fun i => ‖series N b (f i)‖^2)
    (fun _ => sq_nonneg _) (fun x => Nat.cast_le (α := ℝ) |>.mpr (hc x))
  refine ⟨c,hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have he (n : ℤ) (h : n ∈ dyad N) : 0 ≤ n ∧ (n:ℝ) ≤ (0:ℤ)+2*N := by
    obtain ⟨h1,h2⟩ := mem_dyad.mp h
    exact ⟨by exact_mod_cast (hn'.trans h1).le,by simpa using h2⟩
  have hd := PrimeVariance.Grid.additive hn'.le (by linarith : 1 ≤ 2*N) hp
    (fun i hi => hf i (hU hi)) hs (dyad N) 0 he b
  refine hd.trans ?_
  have hw : ∑ i ∈ dyad N, ‖b i‖^2 ≤ 2*N := by
    refine le_trans ?_ (dyad_bound hn)
    simpa using sum_le_sum (s := dyad N) (fun i hi => pow_le_pow_left₀
      (norm_nonneg _) (hb i hi) 2)
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)

end
end
end Collisions.Cube

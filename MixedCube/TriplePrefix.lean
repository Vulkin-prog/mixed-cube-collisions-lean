module

public import MixedCube.CentralUntwisted
public import PrimeVariance.LogCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Exact Fourier separation of each integral product prefix -/

namespace Collisions.Projection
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

variable {ι κ : Type*} {p q c d j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Bilinear Central
open FreeNumerator (freeRate primary)

variable {M₀ E : ℝ} {a₁ a₂ : ℕ → ℂ}

open PrimeVariance.Sift (modulus bucket bucket_upper below_modulus bucket_iff modulus_le)
open Sampling.Arc (mode mode_add mode_norm coef_le)
open FreeNumerator.Cut (weight weight_sum weight_pos)
variable {ξ₀ : ZMod (modulus T)} {I₀ : ℕ × ℕ}

def tick (T : ℝ) (s : ZMod (modulus T)) (i : ℕ) :=
  mode s (bucket T i : ZMod (modulus T))

def initialWeight (T : ℝ) (j : ℕ) (s : ZMod (modulus T)) : ℂ :=
  if j = 0 then 0 else Sampling.Arc.coef 0 (bucket T (min j ⌊T⌋₊)+1) s

theorem tick_norm (T : ℝ) (s : ZMod (modulus T)) (i : ℕ) : ‖tick T s i‖ = 1 :=
  mode_norm ..

theorem prefix_bound (ht : 1 ≤ T) (j : ℕ) (s : ZMod (modulus T)) :
    ‖initialWeight T j s‖ ≤ weight s := by
  unfold initialWeight
  split
  · rw [norm_zero];exact (weight_pos _).le
  next h =>
    have hp : 0 < min j ⌊T⌋₊ := lt_min (by omega) (Nat.floor_pos.mpr ht)
    have hh := bucket_upper (zero_le_one.trans ht) hp
      ((Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (zero_le_one.trans ht)))
    exact coef_le _ (below_modulus (by linarith [sq_nonneg T] :
      (bucket T (min j ⌊T⌋₊):ℝ) ≤ 32*T^2)).le _

theorem prefix_expansion (hi : 0 < i) (hl : 0 < l) (hn : 0 < n)
    (hu : ((i*l*n:ℕ):ℝ) ≤ T) (j : ℕ) :
    (if i*l*n ≤ j then (1:ℂ) else 0) = ∑ s : ZMod (modulus T),
      initialWeight T j s * (tick T s i * tick T s l * tick T s n) := by
  have hp := Nat.mul_pos (Nat.mul_pos hi hl) hn
  have ht := le_trans (show (1:ℝ) ≤ ↑(i*l*n) by exact_mod_cast hp) hu
  have ht' := zero_le_one.trans ht
  by_cases hj : j = 0
  · simp [hj,hp.ne',initialWeight]
  let r := min j ⌊T⌋₊
  have hr : 0 < r := lt_min (by omega) (Nat.floor_pos.mpr ht)
  have hc : (r:ℝ) ≤ T := (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le ht')
  have hf : i*l*n ≤ j ↔ i*l*n ≤ r :=
    ⟨fun h => le_min h ((Nat.le_floor_iff ht').mpr hu),fun h => h.trans (min_le_left ..)⟩
  have hx {m : ℕ} (hm : 0 < m) (hd : m ∣ i*l*n) :=
    bucket_upper ht' hm ((Nat.cast_le.mpr (Nat.le_of_dvd hp hd)).trans hu)
  let t := bucket T i + bucket T l + bucket T n
  have hk : t < modulus T := by
    refine lt_trans (Nat.lt_succ_self t) (below_modulus ?_)
    unfold t
    push_cast
    linarith [hx hi (dvd_mul_of_dvd_left (dvd_mul_right ..) _),
      hx hl (dvd_mul_of_dvd_left (dvd_mul_left ..) _),hx hn (dvd_mul_left ..),sq_nonneg T]
  have h₀ : bucket T r < modulus T :=
    lt_trans (Nat.lt_succ_self _) (below_modulus (by linarith [bucket_upper ht' hr hc,sq_nonneg T]))
  have he := Bilinear.prefix_count h₀ (t:ZMod (modulus T))
  rw [ZMod.val_natCast_of_lt hk,Sampling.Arc.inversion] at he
  simp only [hf,← bucket_iff hr hc hi hl hn]
  rw [← he]
  simp only [initialWeight,hj,ite_false,t,Nat.cast_add,mode_add,tick,r]

end
end
end Collisions.Projection

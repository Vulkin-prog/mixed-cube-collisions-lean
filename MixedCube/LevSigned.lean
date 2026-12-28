module

public import MixedCube.LevPositive
public import MixedCube.LevNegative

/-! # One mixed geometric estimate for both relative signs -/

namespace Collisions.Levels
open MeasureTheory Set Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate Topology

variable {N u v : ℕ} {Y Z W P Q A E : ℝ} {a b : ℤ → ℂ}
  {I J : Finset ℤ} {S T : Finset ℕ} {α β : ℕ → ℂ}

open SpectralProbe.ExchangeBudget
variable {hN : 0 < N} {hv : 0 < v} {hu : 0 < u} {hY : 1 ≤ Y} {g : LogTest Y}


def physical (hu : 0 < u) (hv : 0 < v) (g : LogTest Y) (hy : 1 ≤ Y) (m n : ℤ) : ℂ :=
  if h : n ≠ 0 ∧ m ≠ 0 then mixedPhysicalGeometricSum hu hv h.1 h.2
    (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hy)) g.physical else 0

def polar (minus : Bool) (x : ℂ) := if minus then conj x else x
def freq (minus : Bool) (m : ℕ) : ℤ := if minus then -(m:ℤ) else m

theorem nat_pos (hs : ∀ i ∈ S, 0 < i) (n : ℤ) (hn : n ∈ natCarrier S) : 0 < n := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
  change 0 < (i:ℤ)
  exact_mod_cast hs i hi

theorem sub2 {ι κ : Type*} (I : Finset ι) (J : Finset κ) (f : ι → κ → ℂ) :
    ∑ i : I, ∑ j : J, f i j = ∑ i ∈ I, ∑ j ∈ J, f i j := by
  simp only [Finset.sum_coe_sort]
  exact Finset.sum_coe_sort I (fun i => ∑ j ∈ J, f i j)

set_option maxHeartbeats 800000 in
theorem signed_geometry (hu' : 1 < u) (hc : u.Coprime v) (minus : Bool)
    (hi : Ticket (Nat.mul_pos hu hv) P Z (natCarrier S) (natCoefficient (fun i => polar minus (α i))) A)
    (hj : Ticket (Nat.mul_pos hu hv) Q W (natCarrier T) (fun n => conj (natCoefficient β n)) E)
    (hs : ∀ i ∈ S, 0 < i) (ht : ∀ i ∈ T, 0 < i) (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖∑ m ∈ S, ∑ n ∈ T, (α m * β n) * physical hu hv g hy (freq minus m) n‖ ≤
      ticketCost g Z W A E := by
  cases minus
  · refine le_trans (le_of_eq ?_) (positive_geometry (hu:=hu) (hv:=hv) (α:=α) hu' hc hi hj hs ht g hy)
    congr 1
    rw [← sub2 S T (fun m n => (α m * β n) * physical hu hv g hy (freq false m) n)]
    unfold sameSignMixedGeometry
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    have hm : (m.val:ℤ) ≠ 0 := by exact_mod_cast (hs _ m.property).ne'
    have hn : (n.val:ℤ) ≠ 0 := by exact_mod_cast (ht _ n.property).ne'
    simp only [physical,freq,Bool.false_eq_true,ite_false,dite_eq_left (And.intro hn hm),starRingEnd_apply,star_star]
  have hs' : ∀ i ∈ (natCarrier S).image (fun n => -n), i < 0 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact neg_neg_of_pos (nat_pos hs j hj)
  refine le_trans (le_of_eq ?_) (negative_geometry (hu:=hu) (hv:=hv) hu' hc hi.neg hj hs' (nat_pos ht) g hy)
  congr 1
  let f (m n : ℤ) := (α (-m).toNat * β n.toNat) * physical hu hv g hy m n
  have he : ∑ m ∈ (natCarrier S).image (fun n => -n), ∑ n ∈ natCarrier T, f m n =
      ∑ m ∈ S, ∑ n ∈ T, (α m * β n) * physical hu hv g hy (freq true m) n := by
    rw [Finset.sum_image (Set.injOn_of_injective neg_injective),natCarrier_sum]
    simp only [natCarrier_sum,f,neg_neg,Int.toNat_natCast,freq,ite_true]
  rw [← he, ← sub2 _ _ f]
  unfold mixedOppositeRawGeometry
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have hm := (hs' _ m.property).ne
  have hn := (nat_pos ht _ n.property).ne'
  simp [f,physical,hm,hn,natCoefficient,polar,← starRingEnd_apply]

end
end
end Collisions.Levels

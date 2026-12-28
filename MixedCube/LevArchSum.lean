module

public import MixedCube.LevArchAtom

/-! # Exchange the transform with the finite set of geometric moduli -/

namespace Collisions.Levels
open MeasureTheory Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight PairPrimeMoment
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate Topology

variable {N u v : ℕ} {Y Z W P Q A E : ℝ} {a b : ℤ → ℂ}
  {I J : Finset ℤ} {S T : Finset ℕ} {α β : ℕ → ℂ}

open SpectralProbe.ExchangeBudget
variable {hN : 0 < N} {hv : 0 < v} {hu : 0 < u} {hY : 1 ≤ Y} {g : LogTest Y}

variable {C D H L U V X R t s : ℝ} {c q d j m n : ℕ} {a₁ a₂ k₁ k₂ : ℤ}
variable {q₀ c₀ N₀ : ℕ+}
open Finset
open IntervalMean (logPhase logPhase_norm unitPhase unitPhase_norm)
variable {x y : ℝ} {a₃ k₃ : ℤ}
variable {w : MixedModulus u v} {minus : Bool}

def collection (h : Arch u C P Q Y) (hv : 0 < v) (m n : ℕ) (minus : Bool) (t : ℝ) :=
  center P Q m n t * physical h.up hv (h.test t) h.one (freq minus m) n

theorem Arch.collect (h : Arch u C P Q Y) (hv : 0 < v) (hm : 0 < m) (_hn : 0 < n)
    (minus : Bool) (t : ℝ) (hn₀ : (n:ℤ) ≠ 0) :
    collection h hv m n minus t =
    ∑ w ∈ mixedPhysicalModuli h.up hv hn₀ (freq_ne minus hm) (div_pos (Real.exp_pos (-10)) h.yp),
      center P Q m n t * atom w (h.test t) (freq minus m) n := by
  rw [collection,physical,dite_eq_left ⟨hn₀,freq_ne minus hm⟩,mixedPhysicalGeometricSum,mul_sum]
  rfl

theorem Arch.collect_int (h : Arch u C P Q Y) (hv : 0 < v) (hm : 0 < m) (hn : 0 < n)
    (minus : Bool) : Integrable (collection h hv m n minus) := by
  have hn₀ : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show collection h hv m n minus = _ from funext (fun t => h.collect hv hm hn minus t hn₀)]
  exact integrable_finsetSum _ (fun w _ => h.atom_int w hm hn minus)

theorem Arch.kernel_eq (h : Arch u C P Q Y) (hv : 0 < v)
    (hm : P ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 2*P) (hn : Q ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 2*Q) (minus : Bool) :
    kernel C u v (freq minus m) n =
      ((Real.sqrt u*C:ℝ):ℂ) * ∫ t : ℝ, collection h hv m n minus t := by
  have hm₀ : 0 < m := by exact_mod_cast h.pp.trans_le hm
  have hn₀ : 0 < n := by exact_mod_cast h.qp.trans_le hn
  have hn₁ : (n:ℤ) ≠ 0 := by exact_mod_cast hn₀.ne'
  simp_rw [h.collect hv hm₀ hn₀ minus _ hn₁]
  rw [integral_finsetSum _ (fun w _ => h.atom_int w hm₀ hn₀ minus),mul_sum]
  simp_rw [h.invert _ hm hm' hn hn' minus]
  symm
  let R := mixedPhysicalModuli h.up hv hn₁ (freq_ne minus hm₀) (div_pos (Real.exp_pos (-10)) h.yp)
  let f (c : ℕ) := (weight (c/C):ℂ) * klo c u (freq minus m) n
  trans ∑ w ∈ R with cutoff (base w / C) ≠ 0, f (base w)
  · symm
    exact sum_subset (filter_subset _ _) fun w hw he => by
      have hh := of_not_not fun h => he (mem_filter.mpr ⟨hw,h⟩)
      simp [f,weight,hh]
  refine sum_bij (fun w _ => base w) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ hw => to_active h.cp (mem_filter.mp hw).2
  · intro w₁ _ w₂ _ he
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hv he)
  intro c hc
  obtain ⟨w,rfl⟩ := from_active h.cp hc
  have hw := ((active_iff h.cp).mp hc).2.2.2
  exact ⟨w,mem_filter.mpr ⟨h.active hm hm' hn hn' hw hv hn₁ (freq_ne minus hm₀),hw⟩,rfl⟩

end
end
end Collisions.Levels

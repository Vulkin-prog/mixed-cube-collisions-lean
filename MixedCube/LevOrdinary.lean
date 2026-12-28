module

public import MixedCube.LevMoment

/-! # The positive test as a sum over integer multiples of one level -/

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

variable {C D H L U V X R t s : ℝ} {c q d j m n : ℕ} {a₁ a₂ k₁ k₂ : ℤ}
variable {q₀ c₀ N₀ : ℕ+}

open Finset
def positive (hn : 0 < N) : ℕ+ := ⟨N,hn⟩

def moduli (N : ℕ) (P Y : ℝ) := sourceExchangeLevels N P Y

def ordinary (q₀ : ℕ+) (Y : ℝ) (S : Finset ℕ) (α : ℕ → ℂ) :=
  ∑ n ∈ S, ∑ m ∈ S, α m * conj (α n) * IntervalMean.positiveKloostermanCoefficient q₀ n m *
    (Tests.phi Y (4*Real.pi*Real.sqrt ((n:ℝ)*m)/(q₀:ℝ)) : ℂ)

theorem at_level (hN : 0 < N) (hp : 0 < P) (hy : 1 ≤ Y)
    (hn : P ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 2*P) (hm : P ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 2*P)
    (h₁ : (n:ℤ) ≠ 0) (h₂ : (m:ℤ) ≠ 0) :
    ordinaryPhysicalGeometricSum N h₁ h₂ (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hy))
      (Tests.logTest Y hy).physical =
    ∑ c ∈ moduli N P Y, IntervalMean.positiveKloostermanCoefficient (positive hN*c) n m *
      (Tests.phi Y (4*Real.pi*Real.sqrt ((n:ℝ)*m)/((positive hN*c:ℕ+):ℝ)) : ℂ) := by
  have hn₀ : 0 < (n:ℤ) := by exact_mod_cast hp.trans_le hn
  have hm₀ : 0 < (m:ℤ) := by exact_mod_cast hp.trans_le hm
  have hnR : 0 < (N:ℝ) := by positivity
  have h := weighted_physical_sum_eq hnR hp hy (positive hN) hn₀ hm₀
    (by simpa using hn) (by simpa using hn') (by simpa using hm) (by simpa using hm')
  have he : Tests.levelWeight (Real.log ((positive hN:ℝ) / N)) = 1 :=
    Tests.levelWeight_dyadic_one hnR le_rfl (show (N:ℝ) ≤ 2*N by linarith)
  simp only [he,one_mul] at h
  refine h.trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [Tests.logTest_physical,Int.cast_natCast,Int.cast_natCast]
  have hc : ((positive hN*c:ℕ+):ℝ) = (positive hN:ℝ)*c := by
    exact Nat.cast_mul _ _
  rw [hc]
  rfl

theorem at_multiples (hN : 0 < N) (hp : 0 < P) (hy : 1 ≤ Y)
    (hs : ∀ i ∈ S, P ≤ (i:ℝ) ∧ (i:ℝ) ≤ 2*P)
    (hs₀ : ∀ i ∈ natCarrier S, i ≠ 0) (α : ℕ → ℂ) :
    square hN hy (natCarrier S) (natCoefficient α) hs₀ =
      ∑ c ∈ moduli N P Y, ordinary (positive hN*c) Y S α := by
  let R (n m : ℤ) := ∑ c ∈ moduli N P Y,
    natCoefficient α m * conj (natCoefficient α n) *
    IntervalMean.positiveKloostermanCoefficient (positive hN*c) n m *
      (Tests.phi Y (4*Real.pi*Real.sqrt ((n:ℝ)*m)/((positive hN*c:ℕ+):ℝ)) : ℂ)
  trans ∑ n : natCarrier S, ∑ m : natCarrier S, R n m
  · unfold square physicalBilinear
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    rcases n with ⟨n,hn⟩
    rcases m with ⟨m,hm⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    have hu := at_level hN hp hy (hs i hi).1 (hs i hi).2 (hs j hj).1 (hs j hj).2
      (hs₀ _ (Finset.mem_image_of_mem Int.ofNat hi))
      (hs₀ _ (Finset.mem_image_of_mem Int.ofNat hj))
    change star (conj (natCoefficient α (j:ℤ))) * conj (natCoefficient α (i:ℤ)) *
      ordinaryPhysicalGeometricSum N (hs₀ _ (Finset.mem_image_of_mem Int.ofNat hi)) (hs₀ _ (Finset.mem_image_of_mem Int.ofNat hj))
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hy)) _ = R (i:ℤ) (j:ℤ)
    rw [hu]
    simp only [R,Int.cast_natCast,starRingEnd_apply,star_star,mul_sum,mul_assoc]
  rw [sub2, natCarrier_sum]
  simp only [R,natCarrier_sum,natCoefficient,Int.cast_natCast,Int.toNat_natCast]
  simp only [ordinary]
  rw [sum_comm (s:=moduli N P Y)]
  exact sum_congr rfl fun _ _ => sum_comm

end
end
end Collisions.Levels

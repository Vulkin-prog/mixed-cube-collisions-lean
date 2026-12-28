module

public import MixedCube.LevArchPhase

/-! # Natural moduli and the orientation of the Kloosterman sum -/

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

def klo (c u : ℕ) (m n : ℤ) := if h : 0 < c then
    let _ : NeZero c := ⟨h.ne'⟩
    Kloosterman.sum c n (m * (u:ZMod c)⁻¹)
  else 0

theorem klo_eq [NeZero c] (u : ℕ) (m n : ℤ) :
    klo c u m n = Kloosterman.sum c n (m * (u:ZMod c)⁻¹) :=
  dite_eq_left (NeZero.pos _)

theorem mixed_eq (w : MixedModulus u v) (m n : ℤ) :
    star (mixedKloostermanSum w m n) = klo (base w) u m n := by
  let : NeZero (base w) := ⟨(base_pos w).ne'⟩
  rw [star_mixedKloostermanSum,klo_eq,mixedKloostermanSum,kloostermanSum]
  unfold base
  simp only [Kloosterman.sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    ← ZMod.inv_coe_unit,ZMod.coe_unitOfIsCoprime]

def active (u v : ℕ) (C : ℝ) :=
  (Finset.Icc 1 ⌊5*C⌋₊).filter (fun c => v ∣ c ∧ u.Coprime c ∧ cutoff (c/C) ≠ 0)

theorem active_iff (hc : 0 < C) :
    c ∈ active u v C ↔ 0 < c ∧ v ∣ c ∧ u.Coprime c ∧ cutoff (c/C) ≠ 0 := by
  rw [active,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Nat.le_floor
    ((div_lt_iff₀ hc).mp (cutoff_nonzero h.2.2.2).2).le⟩,h.2⟩⟩

theorem to_active (hc : 0 < C) (hw : cutoff (base w / C) ≠ 0) : base w ∈ active u v C :=
  (active_iff hc).mpr ⟨base_pos w,dvd_mul_right ..,by
    simpa only [base,Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp w.property.2,hw⟩

theorem from_active (hc : 0 < C) (hh : c ∈ active u v C) :
    ∃ w : MixedModulus u v, base w = c := by
  obtain ⟨hp,⟨j,rfl⟩,he,_⟩ := (active_iff hc).mp hh
  exact ⟨⟨j,hp,Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using he)⟩,rfl⟩

theorem Arch.active (h : Arch u C P Q Y) (hm : P ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 2*P)
    (hn : Q ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 2*Q) (hw : cutoff (base w / C) ≠ 0)
    (hv : 0 < v) (hn₀ : (n:ℤ) ≠ 0) (hm₀ : freq minus m ≠ 0) :
    w ∈ mixedPhysicalModuli h.up hv hn₀ hm₀ (div_pos (Real.exp_pos (-10)) h.yp) := by
  rw [mem_mixedPhysicalModuli_iff,div_le_iff₀ h.yp,mul_comm _ Y]
  have hx := mul_pos h.yp (mixedPhysicalArgument_pos h.up hn₀ hm₀ w)
  rw [← Real.le_log_iff_exp_le hx]
  linarith [(h.window hm hm' hn hn' hw minus).1]

end
end
end Collisions.Levels

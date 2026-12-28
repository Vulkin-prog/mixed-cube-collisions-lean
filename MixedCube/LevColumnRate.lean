module

public import MixedCube.LevOverhead

/-! # Column estimates in terms of exponents -/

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
variable {r i : ℕ} {a₄ : ℤ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ} {I₁ I₂ : Finset ℕ}
    {B F M G : ℝ}
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)

open Complements.Central (Cover)
open Progressions (Ambient Between SplitSize)
variable {s₁ s₂ t₁ t₂ t₃ γ θ₀ ξ₀ h₀ l₀ z₀ j₀ σ δ₀ ρ ν Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
    {n₁ n₂ d₁ d₂ u₁ u₂ r₁ c₁ g₀ : ℕ}

def Rate (hN : 0 < N) (P Y : ℝ) (S : Finset ℕ) (α : ℕ → ℂ) (X t : ℝ) :=
  ∃ A, Priced hN P Y S α A ∧ Cover X A t

theorem Rate.mono (h : Rate hN P Y S α X t) (hx : 1 ≤ X) (ht : t ≤ s) :
    Rate hN P Y S α X s := by
  obtain ⟨A,hA,hb⟩ := h
  exact ⟨A,hA,hb.weaken hx ht⟩

namespace Budget
variable (h : Budget X)
include h

theorem charge (hy : 1 ≤ Y) (hu : Y ≤ X^8) (hn : X^ν ≤ N)
    (hp : Cover X (1+P/N) t₁) (ha : Cover X A t₂) (he : Cover X E t₃)
    (hl : t₁+t₂+3*ppm ≤ t) (hr : t₃-ν+2*ppm ≤ t) :
    Cover X (envelope N P Y A E) t := by
  have hc : Cover X (16*100000*moment) ppm := ⟨by have := moment_nn;positivity,h.exceptional⟩
  rw [envelope,show 16*(100000*moment*E/N) = 16*100000*moment*E/N by ring]
  exact h.plus (((h.fixed hy hu).mul hp h.xp).mul ha h.xp)
    ((hc.mul he h.xp).div hn h.xp) (by linarith) (by linarith)

theorem basic (hN : 0 < N) (hp : 0 < P) (hy : 1 ≤ Y) (hu : Y ≤ X^8)
    (hs : S ⊆ box P)
    (hA : ∑ i ∈ S, ‖α i‖^2 ≤ A) (hb : 100000*(P*Y) < N)
    (ha : Cover X A t) :
    Rate hN P Y S α X (t+4*ppm) := by
  have hn : X^(0:ℝ) ≤ (N:ℝ) := by rw [Real.rpow_zero];exact_mod_cast hN
  have h₁ : Cover X (1+P/N) ppm := by
    refine ⟨by positivity,le_trans ?_ h.two⟩
    have hh : P ≤ (N:ℝ) := (le_mul_of_one_le_right hp.le hy).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 100000)).trans hb.le)
    linarith [(div_le_one (by positivity : 0 < (N:ℝ))).mpr hh]
  exact ⟨_,Levels.basic hN hp hy hs hA hb,h.charge hy hu hn h₁ ha
    (show Cover X 0 t from ⟨le_rfl,by have := h.xp; positivity⟩)
    (by linarith) (by linarith [ppm_pos])⟩

theorem right (hN : 0 < N) (hp : 0 < P) (hs : Segment P S)
    (hd : 0 < d) (hdN : d < N) (hy : 1 ≤ Y) (hdy : Y*d ≤ N)
    (hX : (100000*(P*N))^2 ≤ X^20) (hu : Y ≤ X^8)
    (hp' : Cover X P j₀) (hn : X^ν ≤ N) (hz : 0 ≤ z₀) (hr : j₀-ν ≤ z₀) (k : ℤ) :
    Rate hN P Y S (fun i => conj (rational k d i)) X (j₀+z₀+16*ppm) := by
  have ha := h.c2.mul hp' h.xp
  have hb : Cover X (1+P/N) (z₀+ppm) :=
    h.plus h.c1 (hp'.div hn h.xp) (by linarith) (by linarith)
  have hc := h.fix (c:=100000) (by norm_num) (by norm_num)
  have he := (h.fix (c:=16) (by norm_num) (by norm_num)).mul ((h.pow (2*ppm)).nat 2 h.xp) h.xp
  have hm : Cover X (fee (X^(2*ppm)) P N/N) (j₀+z₀+10*ppm) := by
    rw [fee,mul_div_assoc,add_div,
      show 100000*(P*N)/(N:ℝ) = 100000*P by field_simp]
    have hi : Cover X ((2*P)^2/N+100000*P) (j₀+z₀+4*ppm) :=
      h.plus ((ha.nat 2 h.xp).div hn h.xp) (hc.mul hp' h.xp)
        (by push_cast;linarith [ppm_pos]) (by linarith [ppm_pos])
    exact (he.mul hi h.xp).weaken h.one (by push_cast;linarith [ppm_pos])
  refine ⟨_,rational_priced h.scope hN hp hs hd hdN hy hdy hX k,?_⟩
  have hw : Cover X (16*100000*moment) ppm := ⟨by have := moment_nn; positivity,h.exceptional⟩
  rw [envelope,show 16*(100000*moment*fee (X^(2*ppm)) P N/N) =
    16*100000*moment*(fee (X^(2*ppm)) P N/N) by ring]
  exact h.plus (((h.fixed hy hu).mul hb h.xp).mul ha h.xp)
    (hw.mul hm h.xp) (by linarith [ppm_pos]) (by linarith [ppm_pos])

end Budget

end
end
end Collisions.Levels

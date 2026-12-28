module

public import MixedCube.ChooseExponents
public import MixedCube.DIAdapter
public import MixedCube.OpenInputs
public import MixedCube.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The unmarked short factor estimate, with all exponents uniform -/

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
open FreeNumerator (e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e phase_add phase_sub phase_neg
  phase_norm phase_nat_mul)
variable {s₁ s₂ : ℤ} {T₁ T₂ : Finset ℤ} {n₀ j₀ j₁ k₀ l₀ a₀ t₀' : ℕ}
variable {b₁ b₂ c₁ c₂ d₀ e₀ g₀ v₀ p₀ q₀ u₀ r₀ : ℕ} {a₁ a₂ η₁ η₂ : ℤ}
variable {τ : Tag} {row col row' col' : ℕ × ℕ}
variable {Λ₀ : ℕ × ℕ → ℂ}
variable {Rows Cols : Finset (ℕ × ℕ)} {α₀ β₀ : ℕ × ℕ → ℂ}
variable {x₀ y₀ x₁ y₁ : Atom} {Atoms : Finset Atom} {f₀ : Atom → ℂ}
variable {ψ₀ : ℕ → ℝ} {β₁ : ℕ → ℕ → ℤ → ℂ}
open FreeNumerator (e_reduce e_dvd)
variable {p₁ p₂ : Atom × Atom} {Pairs : Finset (Atom × Atom)}
variable {m₀ m₁ : Mode} {Ω : Finset Mode}
variable {c₃ c₄ : (Atom × Atom) × (Atom × Atom)}
variable {neg : Bool} {A₀ : Mode → ℂ}
open FreeNumerator (cover cover_mem cover_pos)

open Progressions (DispersionPlan ShortEstimate displaced displaced_point)
open Complements.Central (moduli)

theorem short_eventually (hθ : θ < 1/19200) (h : DispersionPlan θ δ ξ ω)
    (he : 0 < ε) (hw : 10^5*ε ≤ ω) :
    ∀ᶠ X : ℝ in atTop, ShortEstimate X ε θ ω ξ := by
  have he' : ε ≤ 1/10^10 := by linarith [h.height,h.tiny]
  filter_upwards [spectral_eventually he (by linarith),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (10^8:ℝ))] with X hd hb
  intro T Q hi a b ha t htl htr M N F G hm hn hf hg
  obtain ⟨ha',ha,hb',hb₁⟩ := ha
  have hx := hi.xp
  have hm' := (hi.factor (show 1 ≤ (b:ℝ) by exact_mod_cast hb') hb₁).mul hm hx
  have hs : Sizes X ε ξ (b*M) N Q := by
    refine ⟨hi.toAmbient,hb,he',h.positive,h.tiny,?_,?_,?_,?_⟩
    · exact hm'.widen hi.one (by linarith) (by linarith [h.height,h.tiny])
    · exact hn.widen hi.one (by linarith) (by linarith)
    · exact (show Between X Q (1/2-30*ω) (1/2+θ) from
        ⟨hi.qmin,hi.qpos.le,hi.qlevel⟩).widen hi.one (by linarith [h.height,h.tiny]) (by linarith)
    exact hi.toAmbient.low (hm'.mul hn hx).low (by linarith)
  have ha'' : |(a:ℝ)| ≤ X^ξ := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact ha.trans (hi.order (by linarith [h.height]))
  have hI : Dyad a (moduli a Q) Q N (X^ξ) (X^ε) := by
    refine ⟨hi.qpos,zero_lt_one.trans_le hs.wp,by linarith [hs.smallN,hs.wp],
      by linarith,filter_subset _ _,fun _ hq => (mem_filter.mp hq).2,
      fun q hq => hi.tau_box hi.qpos.le hi.max q (mem_filter.mp hq).1,hi.tau_box hs.np.le hs.nX⟩
  refine (Progressions.common_dilate _ _ _ _ _).trans ?_
  rw [pair,Progressions.dilate_left,Progressions.displaced_apply hb' hm.high.nn]
  have hu := (hs.room hd).finite hI ha'' ha' (displaced_point hb' hm.high.nn hs.zp.le hf) hg
  change total (pair (b*M) N (displaced b F) G) a (X^ξ) (moduli a Q) ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  refine hu.trans ?_
  conv_rhs => rw [← Real.rpow_mul_natCast hx.le]
  exact hi.high ((((hs.const (x:=800) (by norm_num) (by norm_num)).mul
    ((hi.pow ε).nat 11 hx) hx).mul ((hm'.mul hn hx).high.nat 2 hx) hx).div
    (le_refl (X^ξ)) hx) le_rfl (by push_cast;linarith [h.height])

end
end
end Collisions.Marked

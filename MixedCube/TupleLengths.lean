module

public import MixedCube.RectangleTheorem

/-! # From arbitrary real side lengths to logarithmic exponents -/

namespace Collisions.Lengths
open Finset Real Filter
open scoped Classical

@[expose] public section
noncomputable section

open FreeNumerator (Segment box)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau)
open Progressions (Classes IntervalSide productTest totalPower DivisorBox)

variable {Y C η : ℝ} {k : ℕ} {I : Finset ℕ}

/-- A dyadic length and one sequence, independent of the modulus. -/
structure Side where
  scale : ℝ
  coeff : ℕ → ℂ

/-- Apply the test to the product, with the product of the individual weights. -/
def tuple : List Side → (ℕ → ℂ) → ℂ
  | [], g => g 1
  | r :: p, g => ∑ i ∈ box r.scale, r.coeff i * tuple p (fun n => g (i*n))

/-- The subinterval can be empty, and is required only on the given dyad. -/
def Indicator (r : Side) :=
  ∃ J, Segment r.scale J ∧ ∀ i ∈ box r.scale, r.coeff i = if i ∈ J then 1 else 0

/-- The product of the given lengths is Y. -/
def Layout (Y C : ℝ) (k : ℕ) (p : List Side) :=
  (p.map Side.scale).prod = Y ∧ ∀ r ∈ p, 1 ≤ r.scale ∧
    (∀ i ∈ box r.scale, ‖r.coeff i‖ ≤ C*tau i^k) ∧ (Y^(16/100:ℝ) ≤ r.scale → Indicator r)

/-- Maximize the tuple error over the reduced classes after summing each tuple. -/
def error (p : List Side) (U W Q : ℝ) :=
  ∑ q ∈ box Q, ⨆ c : ℕ, if c ∈ Classes q U then ‖tuple p (chiDelta W q c)‖ else 0

/-- Read a side in logarithmic coordinates relative to the product. -/
def coordinates (Y : ℝ) (r : Side) : Progressions.Side :=
  ⟨Real.logb Y r.scale,box r.scale,r.coeff⟩

variable {r : Side} {p : List Side}

theorem scale_eq (hy : 1 < Y) (hr : 1 ≤ r.scale) :
    Y^(coordinates Y r).power = r.scale :=
  Real.rpow_logb (zero_lt_one.trans hy) hy.ne' (zero_lt_one.trans_le hr)

theorem scales_eq (hy : 1 < Y) (hp : ∀ r ∈ p, 1 ≤ r.scale) :
    Y^totalPower (p.map (coordinates Y)) = (p.map Side.scale).prod := by
  induction p with
  | nil => simp
  | cons r p ih =>
    obtain ⟨hr,hp⟩ := List.forall_mem_cons.mp hp
    rw [List.map_cons,Progressions.power_cons,Real.rpow_add (zero_lt_one.trans hy),
      scale_eq hy hr,ih hp,List.map_cons,List.prod_cons]

theorem indicator_eq (hy : 1 < Y) (hr : 1 ≤ r.scale) (h : Indicator r) :
    IntervalSide Y (coordinates Y r) := by
  obtain ⟨J,hJ,h⟩ := h
  refine ⟨J,by rwa [scale_eq hy hr],?_⟩
  apply LinearMap.ext
  intro g
  change ∑ i ∈ box r.scale, r.coeff i*g i = ∑ i ∈ J, (1:ℂ)*g i
  rw [← sum_subset hJ.sub (f := fun i => r.coeff i*g i)]
  · exact sum_congr rfl fun i hi => by rw [h i (hJ.sub hi),ite_eq_left hi]
  · intro i hi hj
    rw [h i hi,ite_eq_right hj,zero_mul]

theorem Layout.convert (hy : 1 < Y) (h : Layout Y C k p) :
    DivisorBox Y C k (p.map (coordinates Y)) := by
  constructor
  · apply (Real.rpow_right_inj (zero_lt_one.trans hy) hy.ne').mp
    rw [scales_eq hy (fun i hi => (h.2 i hi).1),Real.rpow_one,h.1]
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl,hu,hf⟩ := h.2 r hr
  refine ⟨Real.logb_nonneg hy hl,by rw [scale_eq hy hl];exact Subset.rfl,hu,fun hd => ?_⟩
  exact indicator_eq hy hl (hf ((Real.rpow_le_rpow_of_exponent_le hy.le hd).trans_eq
    (scale_eq hy hl)))

end
end
end Collisions.Lengths

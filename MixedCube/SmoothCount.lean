module

public import MixedCube.SmoothSplit
public import MixedCube.DivisorLoss
public import MixedCube.Incidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A uniform subpower count that needs no Euler product -/

namespace Collisions.Pairs
open Finset Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {X T ε : ℝ} {d D : ℕ}

def layers (d : ℕ) (X : ℝ) := (Icc 1 ⌊X⌋₊).filter (Smooth d)

theorem mem_layers : D ∈ layers d X ↔ 0 < D ∧ (D:ℝ) ≤ X ∧ Smooth d D := by
  rw [layers,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨h1,(Nat.le_floor_iff' (Nat.ne_of_gt h1)).mp h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨h1,Nat.le_floor h2⟩,h3⟩

def LayerBound (X T : ℝ) :=
  ∀ d : ℕ, 0 < d → (d:ℝ) ≤ X → ((layers d X).card:ℝ) ≤ T^2

theorem layer_bound {j : ℕ} (hj : 0 < j) (hx : X ≤ T^j) (ht : Budget (X^j) T) :
    LayerBound X T := by
  intro d hd hdx
  let S := (d^j).divisors ×ˢ Icc 1 ⌊T⌋₊
  let f (z : ℕ × ℕ) := z.1*z.2^j
  have hp := ht.pos
  have hh : layers d X ⊆ S.image f := by
    intro D hD
    obtain ⟨hp',hl,hs⟩ := mem_layers.mp hD
    obtain ⟨a,b,ha,he⟩ := hs.power hd hp' hj
    have hu : 0 < b^j := Nat.pos_of_dvd_of_pos (show b^j ∣ D by rw [he]; exact dvd_mul_left ..) hp'
    have hb : 0 < b := Nat.pos_of_ne_zero fun hz => by
      rw [hz,zero_pow hj.ne'] at hu; omega
    have hc : (b:ℝ)^j ≤ T^j := by
      refine le_trans ?_ (hl.trans hx)
      exact_mod_cast Nat.le_of_dvd hp' (show b^j ∣ D by rw [he]; exact dvd_mul_left ..)
    have hbt := (pow_le_pow_iff_left₀ (by positivity) hp.le hj.ne').mp hc
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨ha,pow_ne_zero j hd.ne'⟩,mem_Icc.mpr ⟨hb,Nat.le_floor hbt⟩⟩,he.symm⟩
  refine (Nat.cast_le.mpr ((card_le_card hh).trans card_image_le)).trans ?_
  have hτ := ht.tau (d^j) ((show ((d^j:ℕ):ℝ) ≤ X^j by push_cast;gcongr).trans
    (le_self_pow₀ ht.scale (by decide)))
  unfold S
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,sq]
  exact mul_le_mul hτ (Nat.floor_le hp.le) (by positivity) hp.le

theorem layers_eventually (he : 0 < ε) : ∀ᶠ X : ℝ in atTop, LayerBound X (X^ε) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
  have h : (0:ℝ) < j := lt_trans (by positivity) hj
  have hj' : 0 < j := by exact_mod_cast h
  have ht := (tendsto_rpow_atTop h).eventually
    (budget_eventually (show 0 < ε/j by positivity))
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with x hx hx'
  rw [← Real.rpow_mul (by linarith),mul_div_cancel₀ _ h.ne',Real.rpow_natCast] at hx
  refine layer_bound hj' ?_ hx
  rw [← Real.rpow_mul_natCast (by linarith)]
  exact Real.self_le_rpow_of_one_le hx' (by rw [mul_comm];exact ((div_lt_iff₀ he).mp hj).le)

end
end
end Collisions.Pairs

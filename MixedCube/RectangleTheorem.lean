module

public import MixedCube.RiAbove
public import MixedCube.RectangleStatement

/-! # Rectangular distribution with all small conductor contributions removed -/

namespace Collisions.Progressions
open Finset
open scoped Classical

@[expose] public section
noncomputable section

/-- The uniform estimate between moving powers of the reference length.
Both saving and height are independent of the number of factors. -/
theorem rectangular_uniform : Uniformity := uniform_of_above Rise.above

/-- Proposition 14.1. The proof allows every fixed finite number of factors. -/
theorem proposition_14_1 {η : ℝ} (hη : 0 < η) (hη' : η < 1/19200) :
    Rectangular η :=
  rectangular_uniform.rectangular hη hη'

end
end
end Collisions.Progressions

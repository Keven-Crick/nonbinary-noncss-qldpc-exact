import Antipodal

namespace LocalPair

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev Trit := Fin 3
abbrev Cycle := Fin 121
abbrev Plane := Fin 13 × Fin 13

/-- Arithmetic on the Pauli coordinates, independent of the site group. -/
def ternary : Scalars Trit where
  zero := 0
  add := fun x y => x + y
  mul := fun x y => x * y
  add_zero := by decide
  zero_add := by decide
  mul_zero := by decide
  zero_mul := by decide
  comm := by decide
  medial := by decide
  add_mul := by decide
  mul_add := by decide
  factors := by decide

def cycleShape : Shape Cycle where
  origin := 0
  add := fun x y => x + y
  neg := fun x => 0 - x
  a := 2
  b := 19
  c := 28

def planeShape : Shape Plane where
  origin := (0, 0)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (0 - x.1, 0 - x.2)
  a := (1, 0)
  b := (0, 1)
  c := (2, 5)

theorem cycle_checked : Checked cycleShape := by
  unfold Checked PairCheck
  decide

theorem plane_checked : Checked planeShape := by
  unfold Checked PairCheck
  decide

/-- An even coloring with a free center and one label per pair. -/
def evenColors {F : Type} (o a b c : Label F) : Coloring F
  | .center => o
  | .posA | .negA => a
  | .posB | .negB => b
  | .posC | .negC => c

def reference : Coloring Trit :=
  evenColors (1, 0) (1, 1) (0, 1) (2, 1)

theorem reference_colors : ThreeColors ternary reference := by
  unfold ThreeColors DistinctLines Parallel
  decide

theorem cycle_witness :
    Three ternary (Span ternary cycleShape reference) 0 :=
  span_three ternary cycleShape reference cycle_checked reference_colors

theorem plane_witness {F : Type} (K : Scalars F) (p : Coloring F)
    (colors : ThreeColors K p) :
    Three K (Span K planeShape p) (0, 0) :=
  span_three K planeShape p plane_checked colors

theorem cycle_no_css (L : Frame ternary Cycle) :
    ¬ CSSStabilizer ternary (image L (Span ternary cycleShape reference)) :=
  no_css_image L cycle_witness

theorem plane_no_css {F : Type} {K : Scalars F} (L : Frame K Plane)
    (p : Coloring F) (colors : ThreeColors K p) :
    ¬ CSSStabilizer K (image L (Span K planeShape p)) :=
  no_css_image L (plane_witness K p colors)

/-- One fully specified coloring on the normalized plane support.
The family result above does not depend on this choice. -/
theorem plane_example_no_css (L : Frame ternary Plane) :
    ¬ CSSStabilizer ternary (image L (Span ternary planeShape reference)) :=
  plane_no_css L reference reference_colors

theorem cycle_no_product (L : Frame ternary Cycle) {S : Code Cycle Trit}
    {sites : List Cycle} (stab : Stabilizer ternary sites S)
    (rows : ∀ g, S (translate ternary cycleShape reference g)) :
    ¬ ProductCode (image L S) :=
  translates_no_product L cycleShape reference stab rows cycle_checked reference_colors

theorem plane_no_product {F : Type} {K : Scalars F} (L : Frame K Plane)
    (p : Coloring F) (colors : ThreeColors K p) {S : Code Plane F}
    {sites : List Plane} (stab : Stabilizer K sites S)
    (rows : ∀ g, S (translate K planeShape p g)) :
    ¬ ProductCode (image L S) :=
  translates_no_product L planeShape p stab rows plane_checked colors

theorem cycle_non_lc_css :
    ¬ LCtoCSS ternary (Span ternary cycleShape reference) :=
  non_lc_css ternary cycle_witness

theorem plane_non_lc_css {F : Type} (K : Scalars F) (p : Coloring F)
    (colors : ThreeColors K p) : ¬ LCtoCSS K (Span K planeShape p) :=
  non_lc_css K (plane_witness K p colors)

end LocalPair

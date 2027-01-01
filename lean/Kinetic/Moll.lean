module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

open scoped ContDiff
def bumpAt (n : ℕ) : ContDiffBump (0 : Pair) where
  rIn := 1 / ((n:ℝ)+1)
  rOut := 2 / ((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr <;> norm_num

def moll (n : ℕ) (z x : Pair) : ℝ := (bumpAt n).normed volume (z-x)

def smoothed (n : ℕ) (g : Density) (i : Fin 3) (z : Pair) : ℝ :=
  -(∫ x : Pair, pairValue g x.1 x.2 * rotationD (moll n z) x i)

def selected (g : Density) : VectorField :=
  fun z => WithLp.toLp 2 fun i => limsup (fun n => smoothed n g i z) atTop

def selectedPath (f : Path) : CurrentL := fun t => selected (f t)
end Kinetic
end

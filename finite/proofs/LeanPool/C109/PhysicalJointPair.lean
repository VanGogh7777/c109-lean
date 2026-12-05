module

public import LeanPool.C109.ActualConnectedRankOne
public import LeanPool.C109.Compatible31JointPairNecessity

@[expose] public section

/-! The accepted literal joint-pair polynomial forced by one actual positive
connected two-port model and its measured 31 readings. -/
namespace C109DRE20.PhysicalJointPair

open CXS61_06n.ActualTwoPort29
open CXS61_06n.ActualTwoPort29.PhysicalTwoPort
open CXS61_06n.ActualConnectedRankOne
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.Compatible31JointPairNecessity
open CXS61_06n.ObservationSeparation

noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Actual stationary edge current restricted to the five labelled controls. -/
def physicalJ (m : PhysicalTwoPort n E) : Fin 5 → ℝ :=
  stationaryEdgeCurrent m.src m.dst m.f m.r
    (CXS61.PartialStationarity.law (CXS61.PhysicalResponse.rateGenerator m.src m.dst m.f m.r)) ∘ m.cell

/-- Actual physical potential restricted to the same five labelled controls. -/
def physicalH (m : PhysicalTwoPort n E) : Fin 5 → ℝ :=
  CXS61_06n.ActualRankOneOrigin.physicalPotential m.src m.dst m.f m.r ∘ m.cell

/-- The observed A/B matrices share one physical rank-one pair, on the same
connected network, without fitted coordinates. -/
theorem physical_common_pair (m : PhysicalTwoPort n E) :
    ∀ p q : Fin 5, m.A p q = m.B p q + physicalJ m p * physicalH m q := by
  have h := positive_connected_controlled_origin m.src m.dst m.f m.r m.cell
    m.fpos m.rpos m.connected
  intro p q
  have hpq := congrArg (fun X : Matrix (Fin 5) (Fin 5) ℝ => X p q) h
  simpa [PhysicalTwoPort.A, PhysicalTwoPort.B, physicalJ, physicalH,
    Matrix.vecMulVec_apply] using hpq

/-- Source Eq. (20.15), in cleared polynomial form, is necessary for every
actual physical competitor matching the measured 31 readings. No signal
nonzero or division premise is needed until rational reconstruction. -/
theorem compatible31_physical_joint_pair_residual
    (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (i j : Fin 5) (hij : i ≠ j) :
    m.B i j * gap D.normalized j * (physicalH m i)^2 +
      m.B j i * gap D.normalized i * (physicalH m j)^2 -
      pairK D.normalized i j * physicalH m i * physicalH m j = 0 := by
  have hinv := compatible31_extracts_invariants D m hc hflat
  have hdi := hinv.1 i
  have hdj := hinv.1 j
  have hminor := hinv.2 i j hij
  exact joint_pair_residual D.normalized m.A m.B (physicalJ m) (physicalH m) i j
    (physical_common_pair m) hdi.1 hdj.1 hdi.2 hdj.2 hminor.1 hminor.2.1

#print axioms physical_common_pair
#print axioms compatible31_physical_joint_pair_residual

end
end C109DRE20.PhysicalJointPair

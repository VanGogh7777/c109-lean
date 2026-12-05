module

public import LeanPool.C109.C109Prime31Rows

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace C109DRE21.Prime31Closure
open Polynomial Matrix
open C109DRE20
open CXS61_06n.ObservationSeparation
open CXS61_06n.ActualTwoPort29 CXS61_06n.ActualTwoPort29.PhysicalTwoPort
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.Compatible31NumeratorSources
open C109DRE20.Compatible31JointPairNecessity
open C109DRE20.PhysicalJointPair
open C109DRE20.PhysicalFirstElimination
open C109DRE20.PhysicalSecondElimination
open C109DRE21.Prime31Data C109DRE21.Prime31Rows
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Data-bound all-real coverage, followed by numerator-only rejection.
No ell or lambda guard is consulted on any of the seven wrong leaves. -/
theorem prime_numerator_at_survivor (m : PhysicalTwoPort n E)
    (hc : Compatible31 PRIME31 m) :
    NumeratorNecessity primeData m.B x0 q0 z0 (m.B 0 3) := by
  obtain ⟨bits, hx, hq, hz, hn⟩ :=
    compatible31_covered_numerator_sources PRIME31 m hc prime_nonflat
      (all_product_guards 0 1 (by decide))
      (all_product_guards 0 3 (by decide))
      (all_product_guards 1 3 (by decide))
      (all_product_guards 0 4 (by decide))
      (all_product_guards 1 4 (by decide)) coverX coverQ coverZ
  simp only [coverX_at, coverQ_at, coverZ_at] at hx hq hz hn
  have hbits : bits = address000 := by
    by_contra hwrong
    have hP : (branchP bits).eval (m.B 0 3) = 0 := hn.modulus_zero
    have hL : (branchL bits).eval (m.B 0 3) = 0 := hn.linear_zero
    have huL : (X * branchL bits).eval (m.B 0 3) = 0 := by
      simp only [eval_mul, eval_X, hL, mul_zero]
    exact (reject_wrong bits hwrong).no_real_solution (m.B 0 3) hP hL huL
  rw [hbits] at hn
  simpa [address000, x0, q0, z0] using hn

#print axioms prime_numerator_at_survivor
end
end C109DRE21.Prime31Closure

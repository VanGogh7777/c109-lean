module

public import LeanPool.C109.C109Prime31SurvivorRow

@[expose] public section

/-!
C109 / C109-review-026 DRE21: physical survivor isolation by the original
F03 quotient/remainder row. The theorem assumes the actual compatible physical
model only. It does not assume a branch, rationality, lambda nonvanishing,
or compatible-model existence.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace C109DRE21.Prime31Closure
open Polynomial Matrix
open C109DRE20
open CXS61_06n.ActualTwoPort29 CXS61_06n.ActualTwoPort29.PhysicalTwoPort
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.Compatible31NumeratorSources
open C109DRE21.Prime31Data C109DRE21.Prime31Rows
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- The original survivor F03 row isolates u for every actual compatible
physical model, over arbitrary real coordinates. The repeated modulus is
retained and no lambda guard is needed. -/
theorem prime_forces_u (m : PhysicalTwoPort n E)
    (hc : Compatible31 PRIME31 m) : m.B 0 3 = (-609/11338 : ℝ) := by
  have hn := prime_numerator_at_survivor m hc
  have hP : (branchP address000).eval (m.B 0 3) = 0 := by
    simpa [branchP, address000, x0, q0, z0] using hn.modulus_zero
  have h := isolate000.forces_candidate (m.B 0 3) hP
    (prime_survivor_row_is_necessary m hc)
  exact h.trans isolated_u_exact

#print axioms prime_forces_u
end
end C109DRE21.Prime31Closure

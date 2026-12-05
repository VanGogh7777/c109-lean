module

public import LeanPool.C109.CanonicalRationalChart

@[expose] public section

/-! Exact safety of every candidate K4 reconstruction at the actual physical
seed matrices, including all fourteen rejected candidates. The rational root
recipe adds the leading coefficient divisor; BranchDefined covers the reverse
star roots and every chord-row header difference. These finite facts are
proved by kernel arithmetic, without supplied nonzero hypotheses. -/

namespace CXS61_06n.CanonicalSeedDivisions

open Matrix K4BranchCompleteness K4SeedUniqueness CanonicalRationalChart
open CellObservationUniqueness

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable section

lemma seedA_sorted_roots_nonzero (q : Chord) (b : Bool) : rootsA q b ≠ 0 := by
  fin_cases q <;> cases b <;> norm_num [rootsA, qRootsA]

lemma seedB_sorted_roots_nonzero (q : Chord) (b : Bool) : rootsB q b ≠ 0 := by
  fin_cases q <;> cases b <;> norm_num [rootsB, qRootsB]

/-- Every sorted-root branch has all three root divisors and all nine
header-difference divisors nonzero at seed A. -/
theorem seedA_sorted_branch_defined (bits : Branch) : BranchDefined dataA rootsA bits := by
  constructor
  · exact fun q => seedA_sorted_roots_nonzero q (bits q)
  · intro i q
    fin_cases i <;> fin_cases q <;>
      cases h0 : bits 0 <;> cases h1 : bits 1 <;> cases h2 : bits 2 <;>
      norm_num [branchHeader, dataA, seedA, Matrix.map, K4Witness.A,
        K4BranchCompleteness.star, left, right, rootsA, qRootsA, h0, h1, h2]

/-- Every sorted-root branch has all three root divisors and all nine
header-difference divisors nonzero at seed B. -/
theorem seedB_sorted_branch_defined (bits : Branch) : BranchDefined dataB rootsB bits := by
  constructor
  · exact fun q => seedB_sorted_roots_nonzero q (bits q)
  · intro i q
    fin_cases i <;> fin_cases q <;>
      cases h0 : bits 0 <;> cases h1 : bits 1 <;> cases h2 : bits 2 <;>
      norm_num [branchHeader, dataB, seedB, Matrix.map, K4Witness.B,
        K4BranchCompleteness.star, left, right, rootsB, qRootsB, h0, h1, h2]

/-- Boolean relabeling changes no reconstruction divisor. -/
theorem branchDefined_relabel (D : Invariants) (roots : Chord → Bool → ℝ)
    (base bits : Branch) :
    BranchDefined D (relabelRoots roots base) bits ↔
      BranchDefined D roots (relabelBranch base bits) := by
  constructor <;> intro h <;> exact ⟨h.roots_nonzero, h.chord_denominators⟩

/-- All eight canonical branch reconstructions are defined at actual seed A. -/
theorem seedA_all_canonical_branches_defined (bits : Branch) :
    BranchDefined (invariants seedA) (canonicalRoots seedA) bits := by
  rw [seedA_canonical_roots]
  exact seedA_sorted_branch_defined bits

/-- All eight canonical branch reconstructions are defined at actual seed B,
including the seven rejected branches after flipping the second root label. -/
theorem seedB_all_canonical_branches_defined (bits : Branch) :
    BranchDefined (invariants seedB) (canonicalRoots seedB) bits := by
  rw [canonicalRoots_eq_relabel seedB rootsB seedB_roots retainedB seedB_actual_roots,
    branchDefined_relabel]
  exact seedB_sorted_branch_defined (relabelBranch retainedB bits)

/-- Complete seed divisors for the rational recipe: its extra leading
coefficient divisions and every branch reconstruction division. -/
theorem both_seed_recipe_divisions :
    ((∀ q, leading (invariants seedA) q ≠ 0) ∧
      ∀ bits, BranchDefined (invariants seedA) (canonicalRoots seedA) bits) ∧
    ((∀ q, leading (invariants seedB) q ≠ 0) ∧
      ∀ bits, BranchDefined (invariants seedB) (canonicalRoots seedB) bits) := by
  exact ⟨⟨seedA_rational_guards.leading_nonzero, seedA_all_canonical_branches_defined⟩,
    ⟨seedB_rational_guards.leading_nonzero, seedB_all_canonical_branches_defined⟩⟩

end

end CXS61_06n.CanonicalSeedDivisions

#print axioms CXS61_06n.CanonicalSeedDivisions.seedA_sorted_branch_defined
#print axioms CXS61_06n.CanonicalSeedDivisions.seedB_sorted_branch_defined
#print axioms CXS61_06n.CanonicalSeedDivisions.branchDefined_relabel
#print axioms CXS61_06n.CanonicalSeedDivisions.seedA_all_canonical_branches_defined
#print axioms CXS61_06n.CanonicalSeedDivisions.seedB_all_canonical_branches_defined
#print axioms CXS61_06n.CanonicalSeedDivisions.both_seed_recipe_divisions

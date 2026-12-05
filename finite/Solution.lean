/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Interface
public import LeanPool.C109.GenericWeightedConnected43
public import LeanPool.C109.C109Prime31PhysicalPair

/-!
# Proofs for C109 v0.4

The K4 proofs treat ordinary and fixed positive weighted readings. The PRIME31
proof checks the source-oriented literal transfer pair conditionally on a
compatible finite positive model.
-/

@[expose] public section

noncomputable section

section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace C109VenueK4

private def acceptedModel {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (t : ControlledK4 n E) (m : PositiveRates E) :
    CXS61_06n.Partial43Observations.PhysicalCell n E where
  src := t.src
  dst := t.dst
  f := m.forward
  r := m.reverse
  θ := m.gain
  cell := t.cell
  w := t.w
  fpos := m.forward_pos
  rpos := m.reverse_pos
  θpos := m.gain_pos
  connected := t.connected
  cell_injective := t.cell_injective
  w_injective := t.w_injective
  tails := t.tails
  heads := t.heads

private theorem positiveLocus_eq_factor_locus {E I : Type*} [Fintype I]
    (F : I → MvPolynomial (E × Bool) ℝ) :
    positiveLocus (∏ i, F i) = CXS61_06n.PositiveGenericSet.positiveGoodSet F := by
  ext x
  change ((∀ p, 0 < x p) ∧ MvPolynomial.eval x (∏ i, F i) ≠ 0) ↔
    ((∀ p, 0 < x p) ∧ ∀ i, MvPolynomial.eval x (F i) ≠ 0)
  rw [MvPolynomial.eval_prod]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]

end C109VenueK4

namespace C109VenueK4

universe u v

variable {n : ℕ} {E : Type u} [Fintype E] [DecidableEq E]

/-- The locus depends only on the reference topology and works for every gain
and every compatible positive connected competitor. -/
theorem ordinary_generic_identification (t : ControlledK4 n E) :
    ∃ P : MvPolynomial (E × Bool) ℝ,
      P ≠ 0 ∧ IsOpen (positiveLocus P) ∧ (positiveLocus P).Nonempty ∧
      positiveOrthant E ⊆ closure (positiveLocus P) ∧
      ∀ (m : PositiveRates E), rateCoordinates m ∈ positiveLocus P →
        ∀ {n' : ℕ} {E' : Type v} [Fintype E'] [DecidableEq E']
          (t' : ControlledK4 n' E') (m' : PositiveRates E'),
          matches43 t t' (ordinaryReading t m) (ordinaryReading t' m') →
          normalizedRates t' m' = normalizedRates t m ∧
            cycleExponential t' m' = cycleExponential t m ∧
              cycleAffinity t' m' = cycleAffinity t m := by
  let F := CXS61_06n.Connected43GuardExpressions.factors t.src t.dst t.cell
  have hL : positiveLocus (∏ i, F i) =
      CXS61_06n.Connected43GuardExpressions.goodSet t.src t.dst t.cell := by
    rw [positiveLocus_eq_factor_locus, CXS61_06n.Connected43GuardExpressions.goodSet_eq_polynomial_locus]
  obtain ⟨hne, hopen, hnonempty, hdense⟩ :=
    CXS61_06n.GenericConnected43.connected_generic_locus t.src t.dst t.cell t.w
      t.connected t.cell_injective t.w_injective t.tails t.heads
  refine ⟨∏ i, F i, hne, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    exact hopen
  · rw [hL]
    exact hnonempty
  · rw [hL]
    exact hdense
  · intro m hm n' E' instFintype instDecidableEq t' m' hobs
    rw [hL] at hm
    exact CXS61_06n.GenericConnected43.generic43_identifies_original_affinity
      (acceptedModel t m) (acceptedModel t' m') hm hobs

/-- The reference weights are fixed throughout acquisition. A competitor can
have its own fixed positive weights, gain, topology and number of states. -/
theorem weighted_generic_identification (t : ControlledK4 n E)
    (W : Fin (n + 1) → ℝ) (hW : ∀ i, 0 < W i) :
    ∃ P : MvPolynomial (E × Bool) ℝ,
      P ≠ 0 ∧ IsOpen (positiveLocus P) ∧ (positiveLocus P).Nonempty ∧
      positiveOrthant E ⊆ closure (positiveLocus P) ∧
      ∀ (m : PositiveRates E), rateCoordinates m ∈ positiveLocus P →
        ∀ {n' : ℕ} {E' : Type v} [Fintype E'] [DecidableEq E']
          (t' : ControlledK4 n' E') (m' : PositiveRates E')
          (W' : Fin (n' + 1) → ℝ), (∀ i, 0 < W' i) →
          matches43 t t' (weightedReading t m W) (weightedReading t' m' W') →
          normalizedRates t' m' = normalizedRates t m ∧
            cycleExponential t' m' = cycleExponential t m ∧
              cycleAffinity t' m' = cycleAffinity t m := by
  let F := CXS61_06n.GenericWeightedConnected43.weightedFactors t.src t.dst t.cell W
  have hL : positiveLocus (∏ i, F i) =
      CXS61_06n.GenericWeightedConnected43.weightedGoodSet t.src t.dst t.cell W :=
    positiveLocus_eq_factor_locus F
  obtain ⟨hne, hopen, hnonempty, hdense⟩ :=
    CXS61_06n.GenericWeightedConnected43.connected_generic_locus t.src t.dst t.cell t.w
      t.connected t.cell_injective t.w_injective t.tails t.heads W hW
  refine ⟨∏ i, F i, hne, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    exact hopen
  · rw [hL]
    exact hnonempty
  · rw [hL]
    exact hdense
  · intro m hm n' E' instFintype instDecidableEq t' m' W' hW' hobs
    rw [hL] at hm
    exact CXS61_06n.GenericWeightedConnected43.generic43_identifies_original_affinity
      (acceptedModel t m) (acceptedModel t' m') W W' hW hW' hm hobs

end C109VenueK4

end

namespace C109VenuePrime31

open CXS61_06n.ObservationSeparation
open C109DRE20.Compatible31PhysicalQx C109DRE20.Compatible31NumeratorSources
open C109DRE20.Compatible31JointPairNecessity C109DRE20.Compatible31PhysicalQuadratics
open C109DRE21.Prime31Data C109DRE21.Prime31Rows

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

private def sourceModel (m : Model n E) : CXS61_06n.ActualTwoPort29.PhysicalTwoPort n E :=
  ⟨m.src, m.dst, m.f, m.r, m.θ, m.cell, m.w, m.fpos, m.rpos, m.θpos, m.connected,
    m.cell_injective, m.w_injective, m.tails, m.heads⟩

private theorem raw1_source (code : ℕ) :
    C109VenuePrime31.rawLevel1 code = C109DRE21.Prime31Data.rawLevel1 code := by
  rcases code with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | code <;> rfl

private theorem raw2_source (code : ℕ) :
    C109VenuePrime31.rawLevel2 code = C109DRE21.Prime31Data.rawLevel2 code := by
  rcases code with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | code <;> rfl

private theorem sourceCompatible (m : Model n E) (hc : compatiblePRIME31 m) :
    Compatible31 PRIME31 (sourceModel m) :=
  ⟨hc.1, fun F => (hc.2.1 F.val F.property).trans (raw1_source _),
    fun F => (hc.2.2 F.val F.property).trans (raw2_source _)⟩

local notation "acceptedA23" => C109DRE21.Prime31Recovery.A23
local notation "acceptedB23" => C109DRE21.Prime31Recovery.B23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b23_display : acceptedB23 = literalB23 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [C109DRE21.Prime31Recovery.B23, literalB23, rationalMatrix,
      C109DRE21.Prime31Recovery.u0, x0, q0, z0, rootX, rootQ, rootZ,
      y, c0, residualR, residualZ, diag, prod, dataA, dataB]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem a23_display : acceptedA23 = literalA23 := by
  ext i j
  change acceptedB23 i j + gap primeData i *
    C109DRE21.Prime31Recovery.potential23 j / C109DRE21.Prime31Recovery.potential23 i =
      literalA23 i j
  rw [b23_display]
  fin_cases i <;> fin_cases j <;>
    norm_num [literalA23, literalB23, gap, C109DRE21.Prime31Recovery.potential23,
      C109DRE21.Prime31Recovery.r0, C109DRE21.Prime31Recovery.v0]

universe u

/-- C109 v0.4, §7 and Appendix G (Table 2), the conditional literal PRIME31 inverse.
Every compatible physical model has the source-oriented pair. Compatible-model
existence and identification for a different observation table are separate. -/
theorem compatible_PRIME31_unique23
    {n : ℕ} {E : Type u} [Fintype E] [DecidableEq E] (m : Model n E)
    (hc : compatiblePRIME31 m) : responseA m = literalA23 ∧ responseB m = literalB23 := by
  have result := C109DRE21.Prime31Closure.compatible_PRIME31_unique23
    (sourceModel m) (sourceCompatible m hc)
  exact ⟨result.1.trans a23_display, result.2.trans b23_display⟩

end C109VenuePrime31

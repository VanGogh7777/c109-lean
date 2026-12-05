/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Basic.Real.Basic

/-!
# Identification from controlled stationary readings

C109 v0.4, §7 and Appendix G, Table 2.

The six-channel K4 model uses a 43-setting experiment to identify normalized
rates and original-cycle affinity on a generic positive locus. The five-channel
PRIME31 model uses a fixed 31-reading table to recover two exact transfer
matrices in source orientation 23.
-/

@[expose] public section

noncomputable section

/-! ## Six-channel K4 model -/

section

open Matrix
open scoped BigOperators

namespace C109VenueK4

def edgeAdjacent {n : ℕ} {E : Type*} (src dst : E → Fin (n + 1))
    (i j : Fin (n + 1)) : Prop :=
  i ≠ j ∧ ∃ e, (src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i)

def connectedToSensor {n : ℕ} {E : Type*} (src dst : E → Fin (n + 1)) : Prop :=
  ∀ i, Relation.ReflTransGen (edgeAdjacent src dst) i 0

def cellTail : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def cellHead : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

def vertexMap {n : ℕ} (w : Fin 3 → Fin n) : Fin 4 → Fin (n + 1) :=
  ![0, (w 0).succ, (w 1).succ, (w 2).succ]

/-- A connected finite labelled edge network with sensor 0 and the marked
controlled edges in the order 01, 02, 03, 12, 13, 23. -/
structure ControlledK4 (n : ℕ) (E : Type*) where
  src : E → Fin (n + 1)
  dst : E → Fin (n + 1)
  cell : Fin 6 → E
  w : Fin 3 → Fin n
  connected : connectedToSensor src dst
  cell_injective : Function.Injective cell
  w_injective : Function.Injective w
  tails : ∀ i, src (cell i) = vertexMap w (cellTail i)
  heads : ∀ i, dst (cell i) = vertexMap w (cellHead i)

/-- Two directional rates per labelled edge and one gain fixed across the
experiment. Forward rates leave the source of the corresponding label. -/
structure PositiveRates (E : Type*) where
  forward : E → ℝ
  reverse : E → ℝ
  gain : ℝ
  forward_pos : ∀ e, 0 < forward e
  reverse_pos : ∀ e, 0 < reverse e
  gain_pos : 0 < gain

def rateCoordinates {E : Type*} (m : PositiveRates E) : E × Bool → ℝ :=
  fun p => if p.2 then m.reverse p.1 else m.forward p.1

def positiveOrthant (E : Type*) : Set (E × Bool → ℝ) :=
  {x | ∀ p, 0 < x p}

def positiveLocus {E : Type*} (P : MvPolynomial (E × Bool) ℝ) :
    Set (E × Bool → ℝ) :=
  {x | (∀ p, 0 < x p) ∧ MvPolynomial.eval x P ≠ 0}

variable {n n' : ℕ} {E E' : Type*}

/-- The actual column-generator negative for the two labelled directions. -/
def rateGenerator [Fintype E] (t : ControlledK4 n E) (forward reverse : E → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let incidence : Matrix (Fin (n + 1)) E ℝ :=
    fun i e => (if i = t.dst e then 1 else 0) - (if i = t.src e then 1 else 0)
  let rateRows : Matrix E (Fin (n + 1)) ℝ :=
    fun e i => -forward e * (if i = t.src e then 1 else 0) +
      reverse e * (if i = t.dst e then 1 else 0)
  incidence * rateRows

/-- The full controlled stationary law, with the sensor row replaced by the
normalization equation. The increments scale both rates on each edge. -/
def controlledLaw [Fintype E] (t : ControlledK4 n E) (m : PositiveRates E)
    (c : E → ℝ) : Fin (n + 1) → ℝ :=
  let L := rateGenerator t (fun e => (1 + c e) * m.forward e)
    (fun e => (1 + c e) * m.reverse e)
  (L.updateRow 0 (fun _ => 1))⁻¹ *ᵥ Pi.single 0 1

def ordinaryReading [Fintype E] (t : ControlledK4 n E) (m : PositiveRates E)
    (c : E → ℝ) : ℝ :=
  m.gain * controlledLaw t m c 0

def weightedReading [Fintype E] (t : ControlledK4 n E) (m : PositiveRates E)
    (W : Fin (n + 1) → ℝ) (c : E → ℝ) : ℝ :=
  let π := controlledLaw t m c
  m.gain * π 0 / ∑ i, W i * π i

def singletonIncrement [DecidableEq E] (e : E) (d : ℝ) : E → ℝ :=
  fun i => if i = e then d else 0

def pairIncrement [DecidableEq E] (e f : E) (d : ℝ) : E → ℝ :=
  fun i => if i = e ∨ i = f then d else 0

/-- Baseline, six singletons and fifteen unordered pairs, with multipliers
2 and 3 for every nonempty setting. Both orders denote the same pair. -/
def matches43 [DecidableEq E] [DecidableEq E']
    (t : ControlledK4 n E) (t' : ControlledK4 n' E')
    (reading : (E → ℝ) → ℝ) (reading' : (E' → ℝ) → ℝ) : Prop :=
  reading' 0 = reading 0 ∧
  (∀ i, ∀ d ∈ ({1, 2} : Finset ℝ),
    reading' (singletonIncrement (t'.cell i) d) =
      reading (singletonIncrement (t.cell i) d)) ∧
  (∀ i j, i ≠ j → ∀ d ∈ ({1, 2} : Finset ℝ),
    reading' (pairIncrement (t'.cell i) (t'.cell j) d) =
      reading (pairIncrement (t.cell i) (t.cell j) d))

/-- Original rates k₁₂/k₁₀, k₂₁/k₂₀, k₁₃/k₁₀, k₃₁/k₃₀, k₂₃/k₂₀, k₃₂/k₃₀. -/
def normalizedRates (t : ControlledK4 n E) (m : PositiveRates E) : Fin 6 → ℝ :=
  ![m.forward (t.cell 3) / m.reverse (t.cell 0),
    m.reverse (t.cell 3) / m.reverse (t.cell 1),
    m.forward (t.cell 4) / m.reverse (t.cell 0),
    m.reverse (t.cell 4) / m.reverse (t.cell 2),
    m.forward (t.cell 5) / m.reverse (t.cell 1),
    m.reverse (t.cell 5) / m.reverse (t.cell 2)]

/-- The rate-ratio product on the selected original channel triangle 1 → 2 → 3 → 1. -/
def cycleExponential (t : ControlledK4 n E) (m : PositiveRates E) : ℝ :=
  m.forward (t.cell 3) * m.forward (t.cell 5) * m.reverse (t.cell 4) /
    (m.reverse (t.cell 3) * m.reverse (t.cell 5) * m.forward (t.cell 4))

def cycleAffinity (t : ControlledK4 n E) (m : PositiveRates E) : ℝ :=
  Real.log (cycleExponential t m)

end C109VenueK4

end

/-! ## Five-channel literal PRIME31 model -/

namespace C109VenuePrime31

open Matrix
open scoped BigOperators

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

def adjacent (src dst : E → Fin (n+1)) (i j : Fin (n+1)) : Prop :=
  i ≠ j ∧ ∃ e, (src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i)

def connectedToSensor (src dst : E → Fin (n+1)) : Prop :=
  ∀ i, Relation.ReflTransGen (adjacent src dst) i 0

def vertex (w : Fin 3 → Fin n) : Fin 4 → Fin (n+1) :=
  ![0,(w 0).succ,(w 1).succ,(w 2).succ]

/-- The five controlled channels have source orientation 01, 02, 12, 13, 23. -/
def tail : Fin 5 → Fin 4 := ![0,0,1,1,2]
def head : Fin 5 → Fin 4 := ![1,2,2,3,3]

/-- Positive finite rates, fixed positive gain, connectivity to the sensor,
and the prescribed controlled channels. Exterior dimension and labels are arbitrary. -/
structure Model (n : ℕ) (E : Type*) [Fintype E] [DecidableEq E] where
  src : E → Fin (n+1)
  dst : E → Fin (n+1)
  f : E → ℝ
  r : E → ℝ
  θ : ℝ
  cell : Fin 5 → E
  w : Fin 3 → Fin n
  fpos : ∀ e, 0 < f e
  rpos : ∀ e, 0 < r e
  θpos : 0 < θ
  connected : connectedToSensor src dst
  cell_injective : Function.Injective cell
  w_injective : Function.Injective w
  tails : ∀ e, src (cell e) = vertex w (tail e)
  heads : ∀ e, dst (cell e) = vertex w (head e)

def incidence (src dst : E → Fin (n+1)) : Matrix (Fin (n+1)) E ℝ :=
  fun i e => (if i = dst e then 1 else 0) - (if i = src e then 1 else 0)

def rates (src dst : E → Fin (n+1)) (f r : E → ℝ) : Matrix E (Fin (n+1)) ℝ :=
  fun e i => -f e * (if i = src e then 1 else 0) + r e * (if i = dst e then 1 else 0)

/-- Negative column generator. -/
def generator (src dst : E → Fin (n+1)) (f r : E → ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  incidence src dst * rates src dst f r

def normalized (L : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  L.updateRow 0 (fun _ => 1)

def readout (m : Model n E) (c : E → ℝ) : ℝ :=
  let L := generator m.src m.dst (fun e => (1+c e)*m.f e) (fun e => (1+c e)*m.r e)
  m.θ * ((normalized L)⁻¹ *ᵥ Pi.single 0 1) 0

/-- The same symmetric increment is applied to both directions of each selected channel. -/
def control (cell : Fin 5 → E) (F : Finset (Fin 5)) (d : ℝ) : E → ℝ :=
  fun e => if e ∈ F.image cell then d else 0

def responseA (m : Model n E) : Matrix (Fin 5) (Fin 5) ℝ :=
  let U := incidence m.src m.dst
  let V := rates m.src m.dst m.f m.r
  (V * (normalized (U * V))⁻¹ * U.updateRow 0 (fun _ => 0)).submatrix m.cell m.cell

def responseB (m : Model n E) : Matrix (Fin 5) (Fin 5) ℝ :=
  let U := incidence m.src m.dst
  let V := rates m.src m.dst m.f m.r
  (V.submatrix id Fin.succ * ((U * V).submatrix Fin.succ Fin.succ)⁻¹ *
    U.submatrix Fin.succ id).submatrix m.cell m.cell

def supportCode (F : Finset (Fin 5)) : ℕ := ∑ i ∈ F, 2 ^ i.val

def rawLevel1 (code : ℕ) : ℝ :=
  if code = 1 then (15529/46002 : ℝ) else
  if code = 2 then (19493/58807 : ℝ) else
  if code = 4 then (8453/25446 : ℝ) else
  if code = 8 then (18703/56082 : ℝ) else
  if code = 16 then (20073/59753 : ℝ) else
  if code = 3 then (12346/36925 : ℝ) else
  if code = 5 then (22969/68076 : ℝ) else
  if code = 9 then (25345/75378 : ℝ) else
  if code = 17 then (5463/16118 : ℝ) else
  if code = 6 then (28757/87583 : ℝ) else
  if code = 10 then (32171/97039 : ℝ) else
  if code = 18 then (34521/103447 : ℝ) else
  if code = 12 then (1059/3199 : ℝ) else
  if code = 20 then (5801/17342 : ℝ) else
  if code = 24 then (16100/47951 : ℝ) else 0

def rawLevel2 (code : ℕ) : ℝ :=
  if code = 1 then (9860/29031 : ℝ) else
  if code = 2 then (3456/10459 : ℝ) else
  if code = 4 then (11237/33921 : ℝ) else
  if code = 8 then (13034/39111 : ℝ) else
  if code = 16 then (7202/21391 : ℝ) else
  if code = 3 then (607/1814 : ℝ) else
  if code = 5 then (19172/56229 : ℝ) else
  if code = 9 then (22127/65643 : ℝ) else
  if code = 17 then (24697/72396 : ℝ) else
  if code = 6 then (13392/41219 : ℝ) else
  if code = 10 then (6363/19232 : ℝ) else
  if code = 18 then (7029/21061 : ℝ) else
  if code = 12 then (23010/69947 : ℝ) else
  if code = 20 then (4450/13291 : ℝ) else
  if code = 24 then (10431/30980 : ℝ) else 0

/-- Exactly the 31 raw readings: the baseline and fifteen supports at each
of the two increments 1 and 2 (multipliers 2 and 3). -/
def compatiblePRIME31 (m : Model n E) : Prop :=
  readout m 0 = (5669/16971 : ℝ) ∧
  (∀ F : Finset (Fin 5), F.card = 1 ∨ F.card = 2 →
    readout m (control m.cell F 1) = rawLevel1 (supportCode F)) ∧
  (∀ F : Finset (Fin 5), F.card = 1 ∨ F.card = 2 →
    readout m (control m.cell F 2) = rawLevel2 (supportCode F))

/-- The exact returned pair in the source's 23 orientation. -/
def literalA23 : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(2010/5657 : ℝ), (9077/33942 : ℝ), (-2983/33942 : ℝ), (-306/5657 : ℝ), (1147/33942 : ℝ)],
    ![(3647/5657 : ℝ), (24865/33942 : ℝ), (2983/33942 : ℝ), (306/5657 : ℝ), (-1147/33942 : ℝ)],
    ![(-1704/5657 : ℝ), (1121/5657 : ℝ), (2825/5657 : ℝ), (1661/5657 : ℝ), (-1164/5657 : ℝ)],
    ![(-1943/5657 : ℝ), (2351/33942 : ℝ), (14009/33942 : ℝ), (3690/5657 : ℝ), (8131/33942 : ℝ)],
    ![(1943/5657 : ℝ), (-2351/33942 : ℝ), (-14009/33942 : ℝ), (1967/5657 : ℝ), (25811/33942 : ℝ)]]

def literalB23 : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(4191/11338 : ℝ), (3183/11338 : ℝ), (-504/5669 : ℝ), (-609/11338 : ℝ), (399/11338 : ℝ)],
    ![(7147/11338 : ℝ), (8155/11338 : ℝ), (504/5669 : ℝ), (609/11338 : ℝ), (-399/11338 : ℝ)],
    ![(-1047/5669 : ℝ), (1737/5669 : ℝ), (2784/5669 : ℝ), (1682/5669 : ℝ), (-1102/5669 : ℝ)],
    ![(-5053/11338 : ℝ), (-291/11338 : ℝ), (2381/5669 : ℝ), (7365/11338 : ℝ), (2603/11338 : ℝ)],
    ![(5053/11338 : ℝ), (291/11338 : ℝ), (-2381/5669 : ℝ), (3973/11338 : ℝ), (8735/11338 : ℝ)]]

end C109VenuePrime31

/-! ## Selected identification statements -/

section

open Matrix
open scoped BigOperators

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
  sorry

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
  sorry

end C109VenueK4

end

namespace C109VenuePrime31

universe u

/-- C109 v0.4, §7 and Appendix G (Table 2), the conditional literal PRIME31 inverse.
Every compatible physical model has the source-oriented pair. Compatible-model
existence and identification for a different observation table are separate. -/
theorem compatible_PRIME31_unique23
    {n : ℕ} {E : Type u} [Fintype E] [DecidableEq E] (m : Model n E)
    (hc : compatiblePRIME31 m) : responseA m = literalA23 ∧ responseB m = literalB23 := by
  sorry

end C109VenuePrime31

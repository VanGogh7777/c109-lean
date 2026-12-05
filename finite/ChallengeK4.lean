module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section
noncomputable section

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

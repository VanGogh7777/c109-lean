module

public import LeanPool.C109.TwoPortPhysical
public import LeanPool.C109.SelectedSupportDeterminants
public import LeanPool.C109.ConnectedEdgeResponse

@[expose] public section

/-! Actual DRE11 29 stationary readings identify the original 1→2→3→1
triangle affinity against every positive connected compatible finite exterior,
even when the competitor has a different hidden dimension or edge type.
The measured nonflat condition is imposed only on the reference data.
Weights have already been absorbed into effective rates; no claim here proves
that absorption, topology-by-topology chart nonemptiness, or noise bounds. -/
namespace CXS61_06n.ActualTwoPort29
open Matrix CXS61.PhysicalResponse CXS61.PartialGreen
open CellObservationUniqueness PartialLocalFactors ConnectedEdgeResponse
open TwoPortForests TwoPortPhysical ForestObservations29 SupportSeparation
open SelectedSupportDeterminants
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- The actual five controlled edges in source order 01,02,12,13,23.
No third spoke, exterior topology, root star, or response identity is a field. -/
structure PhysicalTwoPort (n : ℕ) (E : Type*) [Fintype E] [DecidableEq E] where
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
  connected : ConnectedToSensor src dst
  cell_injective : Function.Injective cell
  w_injective : Function.Injective w
  tails : ∀ e, src (cell e) = vertexMap w (tail e)
  heads : ∀ e, dst (cell e) = vertexMap w (head e)

namespace PhysicalTwoPort

def A (m : PhysicalTwoPort n E) : Matrix (Fin 5) (Fin 5) ℝ :=
  (physicalA m.src m.dst m.f m.r).submatrix m.cell m.cell
def B (m : PhysicalTwoPort n E) : Matrix (Fin 5) (Fin 5) ℝ :=
  (physicalB m.src m.dst m.f m.r).submatrix m.cell m.cell
def T (m : PhysicalTwoPort n E) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((killed (rateGenerator m.src m.dst m.f m.r))⁻¹).submatrix m.w m.w
def rates (m : PhysicalTwoPort n E) : Rates ℝ :=
  localRates (m.f ∘ m.cell) (m.r ∘ m.cell)
def reading (m : PhysicalTwoPort n E) (c : E → ℝ) : ℝ :=
  ConnectedEdgeResponse.reading m.src m.dst m.f m.r m.θ c

def normalizedSetting (m : PhysicalTwoPort n E) (F : Finset (Fin 5)) (d : ℝ) : ℝ :=
  m.reading (liftIncrement m.cell F d) / m.reading 0

def Nonflat29 (m : PhysicalTwoPort n E) : Prop :=
  ∀ F ∈ family29, F ≠ ∅ → m.normalizedSetting F 1 ≠ m.normalizedSetting F 2

def Matches29 {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalTwoPort n E) (m' : PhysicalTwoPort n' E') : Prop :=
  m'.reading 0 = m.reading 0 ∧
    ∀ F ∈ family29, F ≠ ∅ → ∀ d ∈ ({1,2} : Finset ℝ),
      m'.reading (liftIncrement m'.cell F d) = m.reading (liftIncrement m.cell F d)

def cycleExponential (m : PhysicalTwoPort n E) : ℝ :=
  m.f (m.cell 2) * m.f (m.cell 4) * m.r (m.cell 3) /
    (m.r (m.cell 2) * m.r (m.cell 4) * m.f (m.cell 3))
def cycleAffinity (m : PhysicalTwoPort n E) : ℝ := Real.log m.cycleExponential

lemma numerator_factor (m : PhysicalTwoPort n E) : m.B = transfer m.rates m.T :=
  TwoPortPhysical.actual_numerator_factor m.src m.dst m.f m.r m.cell m.w m.tails m.heads

/-- Physical positivity is DERIVED from the positive connected full network,
not an assumed sign of the desired recovered ratio or a local physical chart. -/
lemma transfer_positive (m : PhysicalTwoPort n E) : Positive m.rates m.T := by
  let L := rateGenerator m.src m.dst m.f m.r
  have hcol := rateGenerator_column_sum m.src m.dst m.f m.r
  have hoff := CXS61.PositiveResponse.rateGenerator_offdiag_nonpos m.src m.dst m.f m.r
    (fun e => le_of_lt (m.fpos e)) (fun e => le_of_lt (m.rpos e))
  have hs : ∀ i j : Fin n, i ≠ j → killed L i j ≤ 0 := by
    intro i j hij
    exact hoff i.succ j.succ (fun he => hij (Fin.succ_inj.mp he))
  have hsc : ∀ j : Fin n, 0 ≤ ∑ i : Fin n, killed L i j := by
    intro j
    have hh := hcol j.succ
    rw [Fin.sum_univ_succ] at hh
    have hn := hoff 0 j.succ (Fin.succ_ne_zero j).symm
    change 0 ≤ ∑ i : Fin n, L i.succ j.succ
    linarith
  have hp := selected_green_pos (killed L) hs hsc
    (killed_reachesStrict L hcol
      (positive_paths m.src m.dst m.f m.r m.fpos m.rpos m.connected)) m.w m.w_injective
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hp.1,hp.2⟩ <;>
    first | exact m.rpos _ | exact m.fpos _

lemma valid_actual_table (m : PhysicalTwoPort n E) :
    ValidActualTable (fun F => m.normalizedSetting F 1)
      (fun F => m.normalizedSetting F 2) m.A m.B := by
  refine ⟨?_,?_,?_,?_⟩
  · intro F _ _
    rw [A, ← selected_det _ m.cell m.cell_injective F 1]
    exact positive_denominator m.src m.dst m.f m.r _ m.fpos m.rpos
      (liftIncrement_pos m.cell F 1 (by norm_num)) m.connected
  · intro F _ _
    rw [A, ← selected_det _ m.cell m.cell_injective F 2]
    exact positive_denominator m.src m.dst m.f m.r _ m.fpos m.rpos
      (liftIncrement_pos m.cell F 2 (by norm_num)) m.connected
  · intro F _ _
    rw [A,B, ← selected_det _ m.cell m.cell_injective F 1,
      ← selected_det _ m.cell m.cell_injective F 1]
    exact (reading_response m.src m.dst m.f m.r _ m.θ m.fpos m.rpos
      (liftIncrement_pos m.cell F 1 (by norm_num)) m.θpos m.connected).symm
  · intro F _ _
    rw [A,B, ← selected_det _ m.cell m.cell_injective F 2,
      ← selected_det _ m.cell m.cell_injective F 2]
    exact (reading_response m.src m.dst m.f m.r _ m.θ m.fpos m.rpos
      (liftIncrement_pos m.cell F 2 (by norm_num)) m.θpos m.connected).symm

lemma matches_valid_table {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalTwoPort n E) (m' : PhysicalTwoPort n' E') (hm : Matches29 m m') :
    ValidActualTable (fun F => m.normalizedSetting F 1)
      (fun F => m.normalizedSetting F 2) m'.A m'.B := by
  have hv := valid_actual_table m'
  refine ⟨hv.den1,hv.den2,?_,?_⟩
  · intro F hf hn
    rw [hv.obs1 F hf hn]
    unfold normalizedSetting
    rw [hm.1, hm.2 F hf hn 1 (by simp)]
  · intro F hf hn
    rw [hv.obs2 F hf hn]
    unfold normalizedSetting
    rw [hm.1, hm.2 F hf hn 2 (by simp)]

lemma rateRatio_original (m : PhysicalTwoPort n E) : rateRatio m.rates = m.cycleExponential := rfl

/-- Reference nonflat DATA alone identify the ORIGINAL triangle rate product.
No genericity premise is required on the different-exterior competitor. -/
theorem actual29_identifies_original_ratio
    {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalTwoPort n E) (m' : PhysicalTwoPort n' E')
    (hm : Matches29 m m') (hgap : Nonflat29 m) :
    m'.cycleExponential = m.cycleExponential := by
  have hv := valid_actual_table m
  have hv' := matches_valid_table m m' hm
  rw [numerator_factor] at hv hv'
  exact actual29_identifies_direct_ratio _ _ hgap m.rates m'.rates m.T m'.T
    (transfer_positive m) (transfer_positive m') m.A m'.A hv hv'

/-- Joined actual29 conclusion for stationary raw readings and the original
log affinity, preserving independent finite exterior dimensions. -/
theorem actual29_identifies_original_affinity
    {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalTwoPort n E) (m' : PhysicalTwoPort n' E')
    (hm : Matches29 m m') (hgap : Nonflat29 m) :
    m'.cycleExponential = m.cycleExponential ∧ m'.cycleAffinity = m.cycleAffinity := by
  have he := actual29_identifies_original_ratio m m' hm hgap
  exact ⟨he, congrArg Real.log he⟩

lemma cycleAffinity_sum_logs (m : PhysicalTwoPort n E) :
    m.cycleAffinity = Real.log (m.f (m.cell 2) / m.r (m.cell 2)) +
      Real.log (m.f (m.cell 4) / m.r (m.cell 4)) +
      Real.log (m.r (m.cell 3) / m.f (m.cell 3)) := by
  have hp := transfer_positive m
  have he := triangle_affinity_eq_log_forest m.rates m.T hp
  rw [forest_ratio_eq_direct m.rates m.T hp] at he
  exact he.symm

#print axioms numerator_factor
#print axioms transfer_positive
#print axioms valid_actual_table
#print axioms matches_valid_table
#print axioms rateRatio_original
#print axioms actual29_identifies_original_ratio
#print axioms actual29_identifies_original_affinity
#print axioms cycleAffinity_sum_logs
end PhysicalTwoPort
end
end CXS61_06n.ActualTwoPort29

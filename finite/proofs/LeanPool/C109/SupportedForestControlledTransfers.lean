module

public import LeanPool.C109.SupportedForestTransfers

@[expose] public section

/-! Selected actual A/B joins. The full inverse is kept throughout; only
controlled edge labels are restricted. Their exterior rate/incidence coordinates
are derived to be zero from actual core endpoints. -/
namespace CXS61_06n.SupportedForestControlledTransfers
open Matrix CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PhysicalRankOne
open SupportedForestBoundary SupportedForestTransfers CellObservationUniqueness
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
variable {n : ℕ} {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
variable (src dst : E → Fin (n+1)) (p : Fin (n+1) → Prop) [DecidablePred p]
variable (s : Selection src dst p)

lemma actual_selected_direction (f₀ r₀ : E → ℝ)
    (hs : SeedSupported src dst p f₀ r₀) (x : {i // ¬p i}) :
    forward src dst p s f₀ (s.edge x) = (if src (s.edge x) = x.val then 1 else 0) ∧
    reverse src dst p s r₀ (s.edge x) = (if dst (s.edge x) = x.val then 1 else 0) := by
  have he : ¬(p (src (s.edge x)) ∧ p (dst (s.edge x))) := by
    intro hp
    rcases s.endpoints x with ⟨hsrc,_⟩ | ⟨_,hdst⟩
    · exact x.property (hsrc ▸ hp.1)
    · exact x.property (hdst ▸ hp.2)
  obtain ⟨hf,hr⟩ := hs (s.edge x) he
  simpa [forward,reverse,hf,hr] using selected_direction src dst p s x


def coreIncidence (cell : F → E) : Matrix {i : Fin n // p i.succ} F ℝ :=
  fun i e => edgeIncidence src dst i.val.succ (cell e)

def coreRateRows (f₀ r₀ : E → ℝ) (cell : F → E) : Matrix F {i : Fin n // p i.succ} ℝ :=
  fun e i => edgeRateTranspose src dst f₀ r₀ (cell e) i.val.succ

def coreRootRates (f₀ r₀ : E → ℝ) (cell : F → E) : F → ℝ :=
  fun e => edgeRateTranspose src dst f₀ r₀ (cell e) 0

lemma controlled_incidence_coordinates (cell : F → E)
    (hc : ∀ e, p (src (cell e)) ∧ p (dst (cell e))) :
    (hiddenRows (edgeIncidence src dst (K:=ℝ))).submatrix (hiddenEquiv p) cell =
      TransientCoreInvariance.incidence (coreIncidence src dst p cell) := by
  ext i e
  cases i with
  | inl i => rfl
  | inr i =>
    have hs : i.val.succ ≠ src (cell e) := fun he => i.property (he ▸ (hc e).1)
    have hd : i.val.succ ≠ dst (cell e) := fun he => i.property (he ▸ (hc e).2)
    change edgeIncidence src dst i.val.succ (cell e) = 0
    simp [edgeIncidence,hs,hd]

lemma controlled_rate_coordinates (f₀ r₀ : E → ℝ) (cell : F → E)
    (hc : ∀ e, p (src (cell e)) ∧ p (dst (cell e))) :
    (hiddenCols (edgeRateTranspose src dst (forward src dst p s f₀) (reverse src dst p s r₀))).submatrix
      cell (hiddenEquiv p) = TransientCoreInvariance.rateRows (coreRateRows src dst p f₀ r₀ cell) := by
  ext e i
  cases i with
  | inl i =>
    change edgeRateTranspose src dst (forward src dst p s f₀) (reverse src dst p s r₀) (cell e) i.val.succ =
      edgeRateTranspose src dst f₀ r₀ (cell e) i.val.succ
    unfold edgeRateTranspose
    rw [(core_rates_preserved src dst p s f₀ r₀ (cell e) (hc e)).1,
      (core_rates_preserved src dst p s f₀ r₀ (cell e) (hc e)).2]
  | inr i =>
    have hs : i.val.succ ≠ src (cell e) := fun he => i.property (he ▸ (hc e).1)
    have hd : i.val.succ ≠ dst (cell e) := fun he => i.property (he ▸ (hc e).2)
    change edgeRateTranspose src dst (forward src dst p s f₀) (reverse src dst p s r₀) (cell e) i.val.succ = 0
    simp [edgeRateTranspose,hs,hd]

lemma controlled_full_rate_coordinates (f₀ r₀ : E → ℝ) (cell : F → E)
    (hc : ∀ e, p (src (cell e)) ∧ p (dst (cell e))) :
    (edgeRateTranspose src dst (forward src dst p s f₀) (reverse src dst p s r₀)).submatrix cell (fullEquiv p) =
      fromCols (column (coreRootRates src dst f₀ r₀ cell))
        (TransientCoreInvariance.rateRows (coreRateRows src dst p f₀ r₀ cell)) := by
  ext e i
  cases i with
  | inl i =>
    cases i
    change edgeRateTranspose src dst (forward src dst p s f₀) (reverse src dst p s r₀) (cell e) 0 =
      edgeRateTranspose src dst f₀ r₀ (cell e) 0
    unfold edgeRateTranspose
    rw [(core_rates_preserved src dst p s f₀ r₀ (cell e) (hc e)).1,
      (core_rates_preserved src dst p s f₀ r₀ (cell e) (hc e)).2]
  | inr i =>
    exact congrFun (congrFun (controlled_rate_coordinates src dst p s f₀ r₀ cell hc) e) i

lemma controlled_full_incidence_coordinates (cell : F → E)
    (hc : ∀ e, p (src (cell e)) ∧ p (dst (cell e))) :
    (zeroRootRow (edgeIncidence src dst (K:=ℝ))).submatrix (fullEquiv p) cell =
      fromRows (0 : Matrix Unit F ℝ) (TransientCoreInvariance.incidence (coreIncidence src dst p cell)) := by
  ext i e
  cases i with
  | inl i =>
    cases i
    simp [Matrix.submatrix,fullEquiv,rootEquiv,zeroRootRow,Matrix.fromRows_apply_inl]
  | inr i =>
    have hi : (hiddenEquiv p i).succ ≠ 0 := Fin.succ_ne_zero _
    change (zeroRootRow (edgeIncidence src dst (K:=ℝ))) (hiddenEquiv p i).succ (cell e) = _
    simp only [zeroRootRow,Matrix.updateRow_apply,hi,ite_false]
    exact congrFun (congrFun (controlled_incidence_coordinates src dst p cell hc) i) e

/-- Selected actual numerator transfer equals the isolated core transfer. -/
theorem actual_selected_B (f₀ r₀ : E → ℝ) (cell : F → E)
    (hs : SeedSupported src dst p f₀ r₀) (hroot : p 0)
    (hc : ∀ e, p (src (cell e)) ∧ p (dst (cell e)))
    (hS : IsUnit (coreBlock src dst p f₀ r₀)) :
    (physicalB src dst (forward src dst p s f₀) (reverse src dst p s r₀)).submatrix cell cell =
      transferB (coreBlock src dst p f₀ r₀) (coreRateRows src dst p f₀ r₀ cell) (coreIncidence src dst p cell) := by
  unfold physicalB
  rw [Matrix.submatrix_mul _ _ cell (hiddenEquiv p) cell (hiddenEquiv p).bijective,
    Matrix.submatrix_mul _ _ cell (hiddenEquiv p) (hiddenEquiv p) (hiddenEquiv p).bijective,
    ← Matrix.inv_submatrix_equiv,controlled_rate_coordinates src dst p s f₀ r₀ cell hc,
    controlled_incidence_coordinates src dst p cell hc]
  have hb : (killed (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀))).submatrix
      (hiddenEquiv p) (hiddenEquiv p) =
      TransientCoreInvariance.boundary (coreBlock src dst p f₀ r₀)
        (coupling src dst p s f₀ r₀) (hiddenExteriorBlock src dst p s) :=
    actual_killed_boundary src dst p s f₀ r₀ hs
  change TransientCoreInvariance.rateRows (coreRateRows src dst p f₀ r₀ cell) *
    ((killed (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀))).submatrix
      (hiddenEquiv p) (hiddenEquiv p))⁻¹ *
    TransientCoreInvariance.incidence (coreIncidence src dst p cell) = _
  rw [hb]
  exact TransientCoreInvariance.transferB_eq _ _ _ _ _ hS (hiddenExteriorBlock_isUnit src dst p s hroot)

/-- Selected actual denominator transfer equals the isolated core transfer,
using the actual full normalization inverse and derived zero exterior data. -/
theorem actual_selected_A (f₀ r₀ : E → ℝ) (cell : F → E)
    (hs : SeedSupported src dst p f₀ r₀) (hroot : p 0)
    (hc : ∀ e, p (src (cell e)) ∧ p (dst (cell e)))
    (hS : IsUnit (coreBlock src dst p f₀ r₀))
    (ht : normalizer (coreBlock src dst p f₀ r₀) (coreInjections src dst p f₀ r₀) ≠ 0) :
    (physicalA src dst (forward src dst p s f₀) (reverse src dst p s r₀)).submatrix cell cell =
      transferA (coreBlock src dst p f₀ r₀) (coreInjections src dst p f₀ r₀)
        (coreRootRates src dst f₀ r₀ cell) (coreRateRows src dst p f₀ r₀ cell) (coreIncidence src dst p cell) := by
  unfold physicalA
  rw [Matrix.submatrix_mul _ _ cell (fullEquiv p) cell (fullEquiv p).bijective,
    Matrix.submatrix_mul _ _ cell (fullEquiv p) (fullEquiv p) (fullEquiv p).bijective,
    ← Matrix.inv_submatrix_equiv,controlled_full_rate_coordinates src dst p s f₀ r₀ cell hc,
    controlled_full_incidence_coordinates src dst p cell hc]
  change fromCols (column (coreRootRates src dst f₀ r₀ cell))
      (TransientCoreInvariance.rateRows (coreRateRows src dst p f₀ r₀ cell)) *
    ((normalized (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀))).submatrix
      (fullEquiv p) (fullEquiv p))⁻¹ *
    fromRows (0 : Matrix Unit F ℝ) (TransientCoreInvariance.incidence (coreIncidence src dst p cell)) = _
  rw [actual_normalization_coordinates src dst p s f₀ r₀ hs hroot]
  exact TransientCoreInvariance.transferA_eq _ _ _ _ _ _ _ hS
    (hiddenExteriorBlock_isUnit src dst p s hroot) ht

#print axioms actual_selected_direction
#print axioms controlled_incidence_coordinates
#print axioms controlled_rate_coordinates
#print axioms controlled_full_rate_coordinates
#print axioms controlled_full_incidence_coordinates
#print axioms actual_selected_B
#print axioms actual_selected_A
end
end CXS61_06n.SupportedForestControlledTransfers

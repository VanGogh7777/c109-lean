module

public import LeanPool.C109.TwoPortPhysical
public import LeanPool.C109.SelectedSupportDeterminants
public import LeanPool.C109.SupportedForestTransfers

@[expose] public section

/-! Embed the actual five labelled two-port rates in an arbitrary ambient
edge set, including unused and parallel labels. The isolated generator and
normalization coordinates are conclusions, not seed-equality assumptions. -/
namespace CXS61_06n.TwoPortSeedEmbedding
open Matrix CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PhysicalRankOne
open PartialLocalFactors TwoPortPhysical SupportedForestBoundary SupportedForestTransfers
open SelectedSupportDeterminants ForestObservations29
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Only the selected actual labels receive rates. -/
def seedRate (cell : Fin 5 → E) (a : Fin 5 → ℝ) : E → ℝ :=
  fun e => ∑ k : Fin 5, if cell k = e then a k else 0

lemma seedRate_selected (cell : Fin 5 → E) (hc : Function.Injective cell)
    (a : Fin 5 → ℝ) (k : Fin 5) : seedRate cell a (cell k) = a k := by
  simp [seedRate,hc.eq_iff]

lemma seedRate_unselected (cell : Fin 5 → E) (a : Fin 5 → ℝ) (e : E)
    (he : ∀ k, cell k ≠ e) : seedRate cell a e = 0 := by
  simp [seedRate,he]

lemma seedRate_nonneg (cell : Fin 5 → E) (a : Fin 5 → ℝ)
    (ha : ∀ k, 0 ≤ a k) : ∀ e, 0 ≤ seedRate cell a e := by
  intro e
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact ha k
  · exact le_refl 0

lemma sum_seedRate (cell : Fin 5 → E) (a : Fin 5 → ℝ) (g : E → ℝ) :
    (∑ e : E, g e * seedRate cell a e) = ∑ k : Fin 5, g (cell k) * a k := by
  unfold seedRate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_ite]

/-- Ambient rate sums collapse to the actual selected labels. -/
lemma seed_generator_sum (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (f r : Fin 5 → ℝ) (i j : Fin (n+1)) :
    rateGenerator src dst (seedRate cell f) (seedRate cell r) i j =
      ∑ k : Fin 5, edgeIncidence src dst i (cell k) *
        (-f k * (if j = src (cell k) then 1 else 0) +
          r k * (if j = dst (cell k) then 1 else 0)) := by
  unfold rateGenerator
  rw [Matrix.mul_apply]
  simp only [edgeRateTranspose]
  calc
    _ = -(∑ e : E, (edgeIncidence src dst i e *
          (if j = src e then 1 else 0)) * seedRate cell f e) +
        ∑ e : E, (edgeIncidence src dst i e *
          (if j = dst e then 1 else 0)) * seedRate cell r e := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = -(∑ k : Fin 5, (edgeIncidence src dst i (cell k) *
          (if j = src (cell k) then 1 else 0)) * f k) +
        ∑ k : Fin 5, (edgeIncidence src dst i (cell k) *
          (if j = dst (cell k) then 1 else 0)) * r k := by
      rw [sum_seedRate, sum_seedRate]
    _ = _ := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring

def corePredicate (w : Fin 3 → Fin n) (i : Fin (n+1)) : Prop :=
  i = 0 ∨ ∃ j : Fin 3, (w j).succ = i

instance corePredicateDecidable (w : Fin 3 → Fin n) : DecidablePred (corePredicate w) :=
  fun _ => Classical.propDecidable _

lemma core_root (w : Fin 3 → Fin n) : corePredicate w 0 := Or.inl rfl

lemma vertexMap_zero (w : Fin 3 → Fin n) : vertexMap w 0 = 0 := rfl

lemma vertexMap_succ (w : Fin 3 → Fin n) (j : Fin 3) :
    vertexMap w j.succ = (w j).succ := by
  fin_cases j <;> rfl

lemma vertexMap_injective (w : Fin 3 → Fin n) (hw : Function.Injective w) :
    Function.Injective (vertexMap w) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [vertexMap,Fin.succ_inj,hw.eq_iff] at hij ⊢
  all_goals exact (Fin.succ_ne_zero _ hij.symm).elim

lemma vertexMap_core (w : Fin 3 → Fin n) (i : Fin 4) :
    corePredicate w (vertexMap w i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact core_root w
  · exact Or.inr ⟨j, (vertexMap_succ w j).symm⟩

lemma selected_core (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k)) (k : Fin 5) :
    corePredicate w (src (cell k)) ∧ corePredicate w (dst (cell k)) := by
  rw [hs,hd]
  exact ⟨vertexMap_core w _,vertexMap_core w _⟩

lemma outside_core_unselected (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k))
    (e : E) (he : ¬(corePredicate w (src e) ∧ corePredicate w (dst e))) :
    ∀ k, cell k ≠ e := by
  intro k hk
  apply he
  rw [← hk]
  exact selected_core src dst cell w hs hd k

theorem seed_supported (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k)) (f r : Fin 5 → ℝ) :
    SeedSupported src dst (corePredicate w) (seedRate cell f) (seedRate cell r) := by
  intro e he
  have h := outside_core_unselected src dst cell w hs hd e he
  exact ⟨seedRate_unselected cell f e h, seedRate_unselected cell r e h⟩

/-- The actual core generator equals the isolated two-port generator. -/
theorem actual_core_generator (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k)) (f r : Fin 5 → ℝ) :
    (rateGenerator src dst (seedRate cell f) (seedRate cell r)).submatrix
      (vertexMap w) (vertexMap w) = rateGenerator tail head f r := by
  ext i j
  rw [Matrix.submatrix_apply,seed_generator_sum]
  change _ = ∑ k : Fin 5, edgeIncidence tail head i k * edgeRateTranspose tail head f r k j
  apply Finset.sum_congr rfl
  intro k _
  simp only [edgeIncidence,edgeRateTranspose,hs,hd,(vertexMap_injective w hw).eq_iff]

/-- Derived actual hidden-core coordinates; no supplied core bijection. -/
def hiddenCoreEquiv (w : Fin 3 → Fin n) (hw : Function.Injective w) :
    Fin 3 ≃ {i : Fin n // corePredicate w i.succ} :=
  Equiv.ofBijective (fun j => ⟨w j,Or.inr ⟨j,rfl⟩⟩) (by
    constructor
    · intro i j hij
      exact hw (congrArg Subtype.val hij)
    · intro x
      rcases x.property with hx | ⟨j,hj⟩
      · exact (Fin.succ_ne_zero x.val hx).elim
      · exact ⟨j,Subtype.ext (Fin.succ_inj.mp hj)⟩)

theorem coreBlock_reindex (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k)) (f r : Fin 5 → ℝ) :
    (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r)).submatrix
      (hiddenCoreEquiv w hw) (hiddenCoreEquiv w hw) = killed (rateGenerator tail head f r) := by
  ext i j
  change rateGenerator src dst (seedRate cell f) (seedRate cell r) (w i).succ (w j).succ =
    rateGenerator tail head f r i.succ j.succ
  have h := congrFun (congrFun (actual_core_generator src dst cell w hw hs hd f r) i.succ) j.succ
  simpa only [Matrix.submatrix_apply,vertexMap_succ] using h

theorem coreInjections_reindex (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k)) (f r : Fin 5 → ℝ) :
    coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r) ∘
      hiddenCoreEquiv w hw = injections (rateGenerator tail head f r) := by
  funext i
  have h := congrFun (congrFun (actual_core_generator src dst cell w hw hs hd f r) i.succ) 0
  change -rateGenerator src dst (seedRate cell f) (seedRate cell r) (w i).succ 0 = _
  rw [← vertexMap_succ w i,← vertexMap_zero w]
  exact congrArg Neg.neg h

def coreNormalizationEquiv (w : Fin 3 → Fin n) (hw : Function.Injective w) :
    (Unit ⊕ Fin 3) ≃ (Unit ⊕ {i : Fin n // corePredicate w i.succ}) :=
  Equiv.sumCongr (Equiv.refl Unit) (hiddenCoreEquiv w hw)

theorem core_normalizer_eq (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k)) (f r : Fin 5 → ℝ) :
    normalizer (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)) =
    normalizer (killed (rateGenerator tail head f r)) (injections (rateGenerator tail head f r)) := by
  let S := coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r)
  let a := coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)
  let e := hiddenCoreEquiv w hw
  have hi : (S⁻¹).submatrix e e = (killed (rateGenerator tail head f r))⁻¹ := by
    have h := congrArg (fun M => M⁻¹) (coreBlock_reindex src dst cell w hw hs hd f r)
    rw [Matrix.inv_submatrix_equiv] at h
    exact h
  have ha : a ∘ e = injections (rateGenerator tail head f r) :=
    coreInjections_reindex src dst cell w hw hs hd f r
  change normalizer S a = _
  unfold normalizer injectionSolve
  simp only [Matrix.mulVec,dotProduct]
  congr 1
  rw [← e.sum_comp (fun i => ∑ j, S⁻¹ i j * a j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_comp (fun j => S⁻¹ (e i) j * a j)]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg₂ (fun x y : ℝ => x*y)
    (congrFun (congrFun hi i) j) (congrFun ha j)

theorem coreBlock_isUnit (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k)) (f r : Fin 5 → ℝ)
    (hu : IsUnit (killed (rateGenerator tail head f r))) :
    IsUnit (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r)) := by
  apply (Matrix.isUnit_submatrix_equiv (hiddenCoreEquiv w hw) (hiddenCoreEquiv w hw)).mp
  rw [coreBlock_reindex src dst cell w hw hs hd f r]
  exact hu

theorem core_normalizer_ne_zero (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k)) (f r : Fin 5 → ℝ)
    (ht : normalizer (killed (rateGenerator tail head f r)) (injections (rateGenerator tail head f r)) ≠ 0) :
    normalizer (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)) ≠ 0 := by
  rw [core_normalizer_eq src dst cell w hw hs hd f r]
  exact ht

theorem core_normalization_reindex (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k)) (f r : Fin 5 → ℝ) :
    (normalizationMatrix
      (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r))).submatrix
      (coreNormalizationEquiv w hw) (coreNormalizationEquiv w hw) =
    normalizationMatrix (killed (rateGenerator tail head f r)) (injections (rateGenerator tail head f r)) := by
  have hb := coreBlock_reindex src dst cell w hw hs hd f r
  have ha := coreInjections_reindex src dst cell w hw hs hd f r
  have h : (normalizationMatrix
      (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r))).submatrix
      (coreNormalizationEquiv w hw) (coreNormalizationEquiv w hw) =
    normalizationMatrix
      ((coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r)).submatrix
        (hiddenCoreEquiv w hw) (hiddenCoreEquiv w hw))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r) ∘ hiddenCoreEquiv w hw) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [h,hb,ha]

/-- Unconditional inverse-coordinate transport, including singular matrices.
Seed invertibility remains a separate numerical/scientific prerequisite. -/
theorem core_root_inverse_eq (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k)) (f r : Fin 5 → ℝ) :
    (normalizationMatrix
      (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)))⁻¹
      (Sum.inl ()) (Sum.inl ()) = (normalized (rateGenerator tail head f r))⁻¹ 0 0 := by
  have hi := congrArg (fun M => M⁻¹) (core_normalization_reindex src dst cell w hw hs hd f r)
  rw [Matrix.inv_submatrix_equiv] at hi
  have he := congrFun (congrFun hi (Sum.inl ())) (Sum.inl ())
  change (normalizationMatrix
    (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
    (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)))⁻¹
    (Sum.inl ()) (Sum.inl ()) = _ at he
  rw [he]
  have hj := congrArg (fun M => M⁻¹) (ActualHiddenTransfer.actual_normalization_coordinates tail head f r)
  rw [Matrix.inv_submatrix_equiv] at hj
  exact (congrFun (congrFun hj (Sum.inl ())) (Sum.inl ())).symm

def multiplier (cell : Fin 5 → E) (F : Finset (Fin 5)) (d : ℝ) : E → ℝ :=
  fun e => 1 + liftIncrement cell F d e

lemma multiplier_selected (cell : Fin 5 → E) (hc : Function.Injective cell)
    (F : Finset (Fin 5)) (d : ℝ) (k : Fin 5) :
    multiplier cell F d (cell k) = 1 + increment F d k := by
  simp [multiplier,liftIncrement,increment,Finset.mem_image,hc.eq_iff]

theorem controlled_seedRate (cell : Fin 5 → E) (hc : Function.Injective cell)
    (F : Finset (Fin 5)) (d : ℝ) (a : Fin 5 → ℝ) :
    (fun e => multiplier cell F d e * seedRate cell a e) =
      seedRate cell (fun k => (1 + increment F d k)*a k) := by
  funext e
  unfold seedRate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : cell k = e
  · subst e
    simp [multiplier_selected cell hc F d k]
  · simp [he]

theorem multiplier_outside_core (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k))
    (F : Finset (Fin 5)) (d : ℝ) (e : E)
    (he : ¬(corePredicate w (src e) ∧ corePredicate w (dst e))) :
    multiplier cell F d e = 1 := by
  have hu := outside_core_unselected src dst cell w hs hd e he
  have hm : e ∉ F.image cell := by
    intro hm
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hm
    exact hu k hk
  simp [multiplier,liftIncrement,hm]

theorem controlled_seed_supported (src dst : E → Fin (n+1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k))
    (f r : Fin 5 → ℝ) (F : Finset (Fin 5)) (d : ℝ) :
    SeedSupported src dst (corePredicate w)
      (fun e => multiplier cell F d e * seedRate cell f e)
      (fun e => multiplier cell F d e * seedRate cell r e) :=
  seed_supported_barrier src dst (corePredicate w) (seedRate cell f) (seedRate cell r)
    (multiplier cell F d) (seed_supported src dst cell w hs hd f r)

theorem controlled_core_root_inverse_eq (src dst : E → Fin (n+1))
    (cell : Fin 5 → E) (hc : Function.Injective cell)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (tail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (head k))
    (f r : Fin 5 → ℝ) (F : Finset (Fin 5)) (d : ℝ) :
    (normalizationMatrix
      (coreBlock src dst (corePredicate w)
        (fun e => multiplier cell F d e * seedRate cell f e)
        (fun e => multiplier cell F d e * seedRate cell r e))
      (coreInjections src dst (corePredicate w)
        (fun e => multiplier cell F d e * seedRate cell f e)
        (fun e => multiplier cell F d e * seedRate cell r e)))⁻¹
      (Sum.inl ()) (Sum.inl ()) =
    (normalized (rateGenerator tail head
      (fun k => (1+increment F d k)*f k)
      (fun k => (1+increment F d k)*r k)))⁻¹ 0 0 := by
  rw [controlled_seedRate cell hc F d f,controlled_seedRate cell hc F d r]
  exact core_root_inverse_eq src dst cell w hw hs hd _ _

#print axioms seedRate_selected
#print axioms seedRate_nonneg
#print axioms seed_supported
#print axioms actual_core_generator
#print axioms hiddenCoreEquiv
#print axioms coreBlock_reindex
#print axioms coreInjections_reindex
#print axioms core_normalizer_eq
#print axioms coreBlock_isUnit
#print axioms core_normalizer_ne_zero
#print axioms core_normalization_reindex
#print axioms core_root_inverse_eq
#print axioms multiplier_selected
#print axioms controlled_seedRate
#print axioms multiplier_outside_core
#print axioms controlled_seed_supported
#print axioms controlled_core_root_inverse_eq
end
end CXS61_06n.TwoPortSeedEmbedding

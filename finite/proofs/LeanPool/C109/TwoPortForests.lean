module

public import Mathlib

@[expose] public section

/-!
DRE11 §5: the four matched forest coefficients for edge order
`a=01, b=02, c=12, d=13, e=23`, in column-generator convention.
The Green block is an arbitrary 3 × 3 matrix: symmetry, a global root star,
and any desired affinity ratio are not assumptions of the determinant lemmas.
The cancellation theorem states its needed positivity explicitly; proving that
a physical killed-chain Green block satisfies it is a separate interface.
-/
namespace CXS61_06n.TwoPortForests
open Matrix

variable {K : Type*} [CommRing K]

structure Rates (K : Type*) where
  s1 : K
  s2 : K
  k12 : K
  k21 : K
  k13 : K
  k31 : K
  k23 : K
  k32 : K

/-- Local hidden coordinates are states 1,2,3, in this order. -/
def incidence : Matrix (Fin 3) (Fin 5) K :=
  !![1, 0, -1, -1, 0; 0, 1, 1, 0, -1; 0, 0, 0, 1, 1]

/-- Actual rate rows after deleting the sensor coordinate. -/
def rateRows (r : Rates K) : Matrix (Fin 5) (Fin 3) K :=
  !![r.s1, 0, 0; 0, r.s2, 0; -r.k12, r.k21, 0;
    -r.k13, 0, r.k31; 0, -r.k23, r.k32]

/-- Full-network remote dependence is retained in all entries of `T`. -/
def transfer (r : Rates K) (T : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 5) (Fin 5) K := rateRows r * T * incidence

/-- Entry expansion of the actual product, before matrix-notation simp rules. -/
theorem transfer_apply (r : Rates K) (T : Matrix (Fin 3) (Fin 3) K) (e f : Fin 5) :
    transfer r T e f =
      ∑ j : Fin 3, (∑ i : Fin 3, rateRows r e i * T i j) * incidence j f := rfl

def block2 (B : Matrix (Fin 5) (Fin 5) K) (i j : Fin 5) :
    Matrix (Fin 2) (Fin 2) K := B.submatrix (![i,j]) (![i,j])

def block3 (B : Matrix (Fin 5) (Fin 5) K) (i j k : Fin 5) :
    Matrix (Fin 3) (Fin 3) K := B.submatrix (![i,j,k]) (![i,j,k])

def green12 (T : Matrix (Fin 3) (Fin 3) K) : K :=
  (T.submatrix (![0,1]) (![0,1])).det

def beta02 (r : Rates K) (T : Matrix (Fin 3) (Fin 3) K) : K :=
  (block2 (transfer r T) 0 2).det
def beta12 (r : Rates K) (T : Matrix (Fin 3) (Fin 3) K) : K :=
  (block2 (transfer r T) 1 2).det
def beta034 (r : Rates K) (T : Matrix (Fin 3) (Fin 3) K) : K :=
  (block3 (transfer r T) 0 3 4).det
def beta134 (r : Rates K) (T : Matrix (Fin 3) (Fin 3) K) : K :=
  (block3 (transfer r T) 1 3 4).det

theorem beta02_factor (r : Rates K) (T : Matrix (Fin 3) (Fin 3) K) :
    beta02 r T = r.s1 * r.k21 * green12 T := by
  unfold beta02 block2 green12
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [transfer_apply, Fin.sum_univ_succ]
  simp [rateRows, incidence]
  ring

theorem beta12_factor (r : Rates K) (T : Matrix (Fin 3) (Fin 3) K) :
    beta12 r T = r.s2 * r.k12 * green12 T := by
  unfold beta12 block2 green12
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [transfer_apply, Fin.sum_univ_succ]
  simp [rateRows, incidence]
  ring

theorem beta034_factor (r : Rates K) (T : Matrix (Fin 3) (Fin 3) K) :
    beta034 r T = r.s1 * r.k23 * r.k31 * T.det := by
  unfold beta034 block3
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [transfer_apply, Fin.sum_univ_succ]
  simp [rateRows, incidence]
  ring

theorem beta134_factor (r : Rates K) (T : Matrix (Fin 3) (Fin 3) K) :
    beta134 r T = r.s2 * r.k13 * r.k32 * T.det := by
  unfold beta134 block3
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [transfer_apply, Fin.sum_univ_succ]
  simp [rateRows, incidence]
  ring

/-- Positive local rates and Green minors, stated without a physicality claim. -/
structure Positive (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  s1 : 0 < r.s1
  s2 : 0 < r.s2
  k12 : 0 < r.k12
  k21 : 0 < r.k21
  k13 : 0 < r.k13
  k31 : 0 < r.k31
  k23 : 0 < r.k23
  k32 : 0 < r.k32
  green12 : 0 < green12 T
  green123 : 0 < T.det

noncomputable def rateRatio (r : Rates ℝ) : ℝ :=
  r.k12 * r.k23 * r.k31 / (r.k21 * r.k32 * r.k13)

noncomputable def forestRatio (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  beta12 r T * beta034 r T / (beta02 r T * beta134 r T)

theorem selected_positive (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (h : Positive r T) :
    0 < beta02 r T ∧ 0 < beta12 r T ∧ 0 < beta034 r T ∧ 0 < beta134 r T := by
  rw [beta02_factor, beta12_factor, beta034_factor, beta134_factor]
  exact ⟨mul_pos (mul_pos h.s1 h.k21) h.green12,
    mul_pos (mul_pos h.s2 h.k12) h.green12,
    mul_pos (mul_pos (mul_pos h.s1 h.k23) h.k31) h.green123,
    mul_pos (mul_pos (mul_pos h.s2 h.k13) h.k32) h.green123⟩

/-- Direct original rates remain after matched minor cancellation. -/
theorem forest_ratio_eq_direct (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (h : Positive r T) : forestRatio r T = rateRatio r := by
  unfold forestRatio rateRatio
  rw [beta02_factor, beta12_factor, beta034_factor, beta134_factor]
  have hs1 := ne_of_gt h.s1
  have hs2 := ne_of_gt h.s2
  have hk21 := ne_of_gt h.k21
  have hk13 := ne_of_gt h.k13
  have hk32 := ne_of_gt h.k32
  have hm2 := ne_of_gt h.green12
  have hm3 := ne_of_gt h.green123
  field_simp [hs1, hs2, hk21, hk13, hk32, hm2, hm3]


noncomputable def triangleAffinity (r : Rates ℝ) : ℝ :=
  Real.log (r.k12 / r.k21) + Real.log (r.k23 / r.k32) + Real.log (r.k31 / r.k13)

theorem triangle_affinity_eq_log_forest (r : Rates ℝ)
    (T : Matrix (Fin 3) (Fin 3) ℝ) (h : Positive r T) :
    triangleAffinity r = Real.log (forestRatio r T) := by
  rw [forest_ratio_eq_direct r T h]
  unfold triangleAffinity rateRatio
  rw [← Real.log_mul (ne_of_gt (div_pos h.k12 h.k21))
    (ne_of_gt (div_pos h.k23 h.k32)),
    ← Real.log_mul (ne_of_gt (mul_pos (div_pos h.k12 h.k21) (div_pos h.k23 h.k32)))
    (ne_of_gt (div_pos h.k31 h.k13))]
  congr 1
  field_simp [ne_of_gt h.k21, ne_of_gt h.k32, ne_of_gt h.k13]


theorem rateRatio_pos (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (h : Positive r T) : 0 < rateRatio r := by
  exact div_pos (mul_pos (mul_pos h.k12 h.k23) h.k31)
    (mul_pos (mul_pos h.k21 h.k32) h.k13)

theorem exp_triangleAffinity_eq_direct (r : Rates ℝ)
    (T : Matrix (Fin 3) (Fin 3) ℝ) (h : Positive r T) :
    Real.exp (triangleAffinity r) = rateRatio r := by
  rw [triangle_affinity_eq_log_forest r T h, forest_ratio_eq_direct r T h]
  exact Real.exp_log (rateRatio_pos r T h)

#print axioms transfer_apply
#print axioms beta02_factor
#print axioms beta12_factor
#print axioms beta034_factor
#print axioms beta134_factor
#print axioms selected_positive
#print axioms forest_ratio_eq_direct
#print axioms triangle_affinity_eq_log_forest
#print axioms exp_triangleAffinity_eq_direct

end CXS61_06n.TwoPortForests

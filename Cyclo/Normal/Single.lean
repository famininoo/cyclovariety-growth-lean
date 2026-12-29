import Cyclo.Sharp.Product

/-! # Moments of directional projections of a block -/
noncomputable section
namespace Cyclo
open MeasureTheory
open scoped Classical ComplexConjugate

variable {d k : ℕ}
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

namespace Normal
open Sharp
variable {r m : ℕ}


def obs (u : ℂ) (v : Fin m → Vec d) (x : Torus d) := (u * sumAt v x).re

@[fun_prop] lemma cont_obs (u : ℂ) (v : Fin m → Vec d) : Continuous (obs u v) := by
  unfold obs;fun_prop

variable {v : Fin m → Vec d} (u : ℂ)

lemma mean_zero (hn : ∀ i, v i ≠ 0) : (∫ x, obs u v x) = 0 := by
  have h : (∫ x, sumAt v x) = 0 := by
    unfold sumAt
    rw [integral_finsetSum]
    · simp [orthogonal,hn]
    intro i _
    exact ct (continuous_chi _)
  have e : (∫ x, (u * sumAt v x).re) = (∫ x, u * sumAt v x).re :=
    integral_re (f:=fun x => u * sumAt v x) (ct (by fun_prop))
  rw [integral_const_mul,h,mul_zero,Complex.zero_re] at e
  exact e

lemma abs_le (v : Fin m → Vec d) (x) : |obs u v x| ≤ ‖u‖*‖sumAt v x‖ :=
  (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)

lemma fourth_obs (h : Circular v) :
    (∫ x, obs u v x ^ 4) ≤ ‖u‖^4 * (3*(m:ℝ)^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fourth_le h) (by positivity : 0 ≤ ‖u‖^4))
  rw [← integral_const_mul]
  apply integral_mono (ct (by fun_prop)) (ct (by fun_prop))
  intro x
  dsimp only
  simpa only [mul_pow,Even.pow_abs (by decide : Even 4)] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_le u v x) 4

lemma mean_abs (h : Circular v) (hm : 0 < m) :
    (∫ x, |obs u v x|) ≤ ‖u‖ * Real.sqrt m := by
  have hm' : (0:ℝ) < m := by positivity
  have e (x : Torus d) : 2 * Real.sqrt m * ‖sumAt v x‖ ≤ m + ‖sumAt v x‖^2 := by
    nlinarith [sq_nonneg (Real.sqrt m - ‖sumAt v x‖),Real.sq_sqrt hm'.le]
  have hi := integral_mono (ct (by fun_prop)) (ct (by fun_prop)) e
  rw [integral_const_mul,integral_add (integrable_const _) (moment_integrable v 2),
    integral_const,probReal_univ,one_smul,second h.inj] at hi
  have hh : (∫ x, ‖sumAt v x‖) ≤ Real.sqrt m := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * Real.sqrt m)
    nlinarith [Real.sq_sqrt hm'.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (norm_nonneg u))
  rw [← integral_const_mul]
  exact integral_mono (ct (by fun_prop)) (ct (by fun_prop)) (abs_le u v)

def thirdConstant (u : ℂ) := 1+3*‖u‖^4

lemma mean_third (h : Circular v) (hm : 0 < m) :
    (∫ x, |obs u v x|^3) ≤ thirdConstant u * (Real.sqrt m)^3 := by
  have hm' : (0:ℝ) < m := by positivity
  have e (x : Torus d) :
      Real.sqrt m * |obs u v x|^3 ≤ (m:ℝ)^2 + obs u v x ^ 4 := by
    rcases le_total |obs u v x| (Real.sqrt m) with le|le
    · have hh := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) le 3) (Real.sqrt_nonneg (m:ℝ))
      rw [show Real.sqrt m * Real.sqrt m ^ 3 = (m:ℝ)^2 by
        rw [← pow_succ',show (3+1:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hm'.le]] at hh
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    · have hh := mul_le_mul_of_nonneg_right le (show 0 ≤ |obs u v x|^3 by positivity)
      rw [← pow_succ',Even.pow_abs (by decide : Even (3+1))] at hh
      exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hi := integral_mono (ct (by fun_prop)) (ct (by fun_prop)) e
  rw [integral_const_mul,integral_add (integrable_const _) (ct (by fun_prop)),
    integral_const,probReal_univ,one_smul] at hi
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 hm')
  rw [mul_left_comm (Real.sqrt _) (thirdConstant _),← pow_succ',
    show (3+1:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hm'.le]
  unfold thirdConstant
  linarith [fourth_obs u h]

end Normal
end Cyclo

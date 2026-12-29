import Cyclo.Sharp.Decay

/-! # Real projections of the circular walk -/
noncomputable section
namespace Cyclo
open MeasureTheory
open scoped Classical ComplexConjugate

variable {d k : ℕ}
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

namespace Sharp

variable {m : ℕ}

def projection (v : Fin m → Vec d) (x : Torus d) := (sumAt v x).re

@[fun_prop] lemma proj_cont (v : Fin m → Vec d) :
    Continuous (projection v) := Complex.continuous_re.comp (sumAt_cont _)

lemma centered {v : Fin m → Vec d} (hv : ∀ i, v i ≠ 0) :
    (∫ x, projection v x) = 0 := by
  unfold projection
  rw [show (∫ x, (sumAt v x).re) = (∫ x, sumAt v x).re from integral_re (ct (sumAt_cont v))]
  unfold sumAt
  rw [integral_finsetSum]
  · simp [orthogonal,hv]
  intro i _;exact ct (continuous_chi _)

lemma second_real (v : Fin m → Vec d) : 0 ≤ ∫ x, ((sumAt v x)^2).re := by
  have he (x : Torus d) :
      ((sumAt v x)^2).re = ∑ i, ∑ j, (chi (v i + v j) x).re := by
    rw [sumAt,sq,Finset.sum_mul]
    simp_rw [Finset.mul_sum,Complex.re_sum,chi_add]
  simp_rw [he]
  rw [integral_finsetSum]
  all_goals try (intro i hi;apply ct;fun_prop)
  apply Finset.sum_nonneg
  intro i _
  rw [integral_finsetSum]
  all_goals try (intro i hi;apply ct;fun_prop)
  apply Finset.sum_nonneg
  intro j _
  rw [show (∫ x, (chi (v i + v j) x).re) = (∫ x, chi (v i + v j) x).re from integral_re (ct (continuous_chi _)),orthogonal]
  split <;> simp

lemma variance {v : Fin m → Vec d} (h : Circular v) :
    (m:ℝ)/2 ≤ ∫ x, projection v x ^ 2 := by
  have e (x) : 2 * projection v x ^ 2 = ‖sumAt v x‖^2 + ((sumAt v x)^2).re := by
    rw [projection,Complex.sq_norm,Complex.normSq_apply,sq (sumAt v x),Complex.mul_re]
    ring
  have H : 2 * (∫ x, projection v x ^ 2) =
      m + (∫ x, ((sumAt v x)^2).re) := by
    rw [← integral_const_mul]
    simp_rw [e]
    rw [integral_add (moment_integrable _ 2) (ct (by fun_prop)),second h.inj]
  linarith [second_real v]

lemma proj_le (v : Fin m → Vec d) (l : ℕ) :
    (∫ x, projection v x ^ (2*l)) ≤ ∫ x, ‖sumAt v x‖^(2*l) := by
  apply integral_mono (ct (by fun_prop)) (moment_integrable _ _)
  intro x
  dsimp only
  rw [pow_mul,← sq_abs,← pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

theorem block_decay {v : Fin m → Vec d} (h : Circular v) (hv : ∀ i, v i ≠ 0)
    {t : ℝ} (ht : t^2*m ≤ 1/200) :
    ‖∫ x, cis (t*projection v x)‖^2 ≤ 1 - t^2*m/16 :=
  decay (proj_cont _) (centered hv) (by positivity : 0 ≤ (m:ℝ)) (variance h)
    ((proj_le v 1).trans_eq (second h.inj)) ((proj_le v 2).trans (fourth_le h)) ht

theorem abs_bound {v : Fin m → Vec d} (h : Circular v) (hm : 0 < m) :
    (∫ x, |projection v x|) ≤ Real.sqrt m := by
  have h0 : 0 < Real.sqrt m := by positivity
  have e (x) : 2 * Real.sqrt m * |projection v x| ≤ m + projection v x ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt m - |projection v x|),sq_abs (projection v x),
      Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)]
  have hi := integral_mono (ct (by fun_prop)) (ct (by fun_prop)) e
  rw [integral_const_mul,integral_add (integrable_const _) (ct (by fun_prop)),integral_const,
    probReal_univ,one_smul] at hi
  have h2 := (proj_le v 1).trans_eq (second h.inj)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * Real.sqrt m)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)]

end Sharp
end Cyclo

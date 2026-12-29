import Cyclo.Cyclotomic
import Cyclo.Moments
import Cyclo.Normal.ExactRoots

/-! Exact second moments in every complex direction. The second
non-Hermitian moment counts antipodal pairs in the cyclotomic orbit. -/
noncomputable section
namespace Cyclo.Normal
open MeasureTheory
open scoped Classical
variable {k : ℕ}

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

variable {d : ℕ} {v : Fin k → Vec d}

lemma pair_count (hc : Circular v) (hop : ∀ i, (∃ j, v i + v j = 0) ↔ Even k) (i : Fin k) :
    (∑ j, if v i + v j = 0 then (1:ℂ) else 0) =
      if Even k then 1 else 0 := by
  by_cases h : Even k
  · obtain ⟨j,hj⟩ := (hop i).mpr h
    rw [if_pos h,Finset.sum_eq_single j]
    · rw [if_pos hj]
    · intro u _ hne
      exact if_neg (fun hu => hne (hc.inj (add_left_cancel (hu.trans hj.symm))))
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun j _ => if_neg (fun hj => h ((hop i).mp ⟨j,hj⟩)))

theorem square_mean (hc : Circular v) (hop : ∀ i, (∃ j, v i + v j = 0) ↔ Even k) :
    (∫ x, (sumAt v x)^2) = if Even k then (k:ℂ) else 0 := by
  have he (x) :
      (sumAt v x)^2 = ∑ i, ∑ j, chi (v i + v j) x := by
    rw [sumAt,sq,Finset.sum_mul]
    simp_rw [Finset.mul_sum,chi_add]
  simp_rw [he]
  rw [integral_finsetSum]
  · have hh (i : Fin k) :
        (∫ x, ∑ j, chi (v i + v j) x) = if Even k then 1 else 0 := by
      rw [integral_finsetSum]
      · simp_rw [orthogonal]
        exact pair_count hc hop i
      · exact fun j _ => (continuous_chi _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp_rw [hh]
    split <;> simp_all
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

theorem generic_variance (hc : Circular v) (hop : ∀ i, (∃ j, v i + v j = 0) ↔ Even k) (u : ℂ) :
    (∫ x, (u * sumAt v x).re ^ 2) =
      (k:ℝ) * (if Even k then u.re^2 else ‖u‖^2 / 2) := by
  let S := sumAt v
  have he (x) : 2 * (u * S x).re^2 = ‖u‖^2 * ‖S x‖^2 + (u^2 * S x^2).re := by
    have hx (z : ℂ) : 2 * z.re^2 = ‖z‖^2 + (z^2).re := by
      rw [Complex.sq_norm,Complex.normSq_apply,sq z,Complex.mul_re]
      ring
    rw [←mul_pow ‖u‖,←norm_mul,←mul_pow u]
    exact hx _
  have hi : Integrable (fun x => u^2 * S x^2) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold S
    fun_prop
  have hn : Integrable (fun x => ‖u‖^2 * ‖S x‖^2) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold S
    fun_prop
  have ht : 2 * (∫ x, (u*S x).re^2) =
      ‖u‖^2 * k + (u^2 * (if Even k then (k:ℂ) else 0)).re := by
    rw [← integral_const_mul]
    simp_rw [he]
    have hreal : Integrable (fun x => (u^2 * S x^2).re) := hi.re
    have hre : (∫ x, (u^2 * S x^2).re) = (∫ x, u^2 * S x^2).re := integral_re hi
    rw [integral_add hn hreal,integral_const_mul,hre,integral_const_mul]
    unfold S
    rw [second hc.inj,square_mean hc hop]
  unfold S at ht
  by_cases h : Even k
  · rw [if_pos h] at ht ⊢
    rw [sq u,Complex.mul_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      Complex.sq_norm,Complex.normSq_apply] at ht
    nlinarith
  · rw [if_neg h] at ht ⊢
    simp only [mul_zero,Complex.zero_re,add_zero] at ht
    nlinarith

theorem exact_variance (hk : 0 < k) (u : ℂ) :
    (∫ x, (u * sumAt (vector k) x).re ^ 2) =
      (k:ℝ) * (if Even k then u.re^2 else ‖u‖^2 / 2) :=
  generic_variance (circular hk) (opposite_iff hk) u

theorem row_variance {r m : ℕ} (hk : k = (r+1)*m) (hm : 0 < m)
    (hd : r*m.totient ≤ k.totient) (hr : 2 ≤ r) (i : Fin (r+1)) (u : ℂ) :
    (∫ x, (u * sumAt (Blocks.row hk i) x).re ^ 2) =
      (m:ℝ) * (if Even k then u.re^2 else ‖u‖^2 / 2) := by
  simp only [parity hk hm hd hr]
  exact generic_variance (Blocks.row_circular hk hm i) (row_opposite hk hm i) u

end Cyclo.Normal

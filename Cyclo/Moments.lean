import Cyclo.Wave

/-! # Second and fourth moments by Haar orthogonality -/
noncomputable section
namespace Cyclo
open MeasureTheory
open scoped Classical ComplexConjugate

variable {d k : ℕ}
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

lemma count_norm {I : Type} [Fintype I] (v : I → Vec d) :
    (∫ x, ‖∑ i, chi (v i) x‖^2) =
      ∑ i, ∑ j, if v i = v j then (1:ℝ) else 0 := by
  have e (x : Torus d) : ((‖∑ i, chi (v i) x‖^2:ℝ):ℂ) =
      ∑ i, ∑ j, chi (v i - v j) x := by
    rw [Complex.sq_norm,← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum,chi_sub]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [e]
  rw [integral_finsetSum]
  · push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases h : v i = v j <;> simp [orthogonal,sub_eq_zero,h]
    · intro j _
      exact (continuous_chi _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

theorem second {v : Fin k → Vec d} (h : Function.Injective v) :
    (∫ x, ‖sumAt v x‖^2) = k := by
  unfold sumAt
  rw [count_norm v]
  simp [h.eq_iff]

theorem fourth (v : Fin k → Vec d) :
    (∫ x, ‖sumAt v x‖^4) = energy v := by
  let p : Fin k × Fin k → Vec d := fun a => v a.1 + v a.2
  have e (x) : ‖sumAt v x‖^4 = ‖∑ a, chi (p a) x‖^2 := by
    have he : (sumAt v x)^2 = ∑ a, chi (p a) x := by
      rw [sumAt,sq,Finset.sum_mul,Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum,p,chi_add]
    rw [← he,norm_pow,← pow_mul]
  simp_rw [e]
  rw [count_norm p]
  simp only [Fintype.sum_prod_type,energy,p]
  repeat' (apply Finset.sum_congr rfl;intro _ _)
  split_ifs <;> rfl

theorem fourth_le {v : Fin k → Vec d} (h : Circular v) :
    (∫ x, ‖sumAt v x‖^4) ≤ 3 * (k:ℝ)^2 :=
  (fourth v).trans_le (energy_bound h)

end Cyclo

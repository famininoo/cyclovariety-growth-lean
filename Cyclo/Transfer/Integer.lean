import Cyclo.Transfer.Conjugates
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # The integral minimal polynomial of the Gaussian period -/

noncomputable section
namespace Cyclo.Transfer
open Finset ZMod Polynomial

variable {p k n : ℕ} [Fact p.Prime] {w : ZMod p}

theorem gaussian_integral_int (k : ℕ) (w : ZMod p) :
    IsIntegral ℤ (gaussian k w) := by
  unfold gaussian sumMod
  apply IsIntegral.sum
  intro i _
  apply IsIntegral.of_pow (NeZero.pos p)
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,
      zero_mul,AddChar.map_zero_eq_one]
  exact isIntegral_one

theorem minimal_over_int (k : ℕ) (w : ZMod p) :
    minimal k w = (minpoly ℤ (gaussian k w)).map (algebraMap ℤ ℂ) := by
  rw [minimal,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ
    (gaussian_integral_int k w),Polynomial.map_map,← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]

theorem integer_average (hw : IsPrimitiveRoot w k) (hk : 0 < k) (hp : p = k*n+1) :
    (minpoly ℤ (gaussian k w)).Monic ∧ (minpoly ℤ (gaussian k w)).natDegree = n ∧
    (∑ a ∈ univ.erase (0:ZMod p), Real.log (max 1 ‖sumMod k w a‖)) / (p-1:ℝ) =
      ((minpoly ℤ (gaussian k w)).map (algebraMap ℤ ℂ)).logMahlerMeasure / n := by
  have hm := minpoly.monic (gaussian_integral_int k w)
  refine ⟨hm,?_,?_⟩
  · have he := gaussian_degree hw hk hp
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ
      (gaussian_integral_int k w),hm.natDegree_map] at he
  rw [← minimal_over_int]
  exact log_average_mod hw hk hp

end Cyclo.Transfer

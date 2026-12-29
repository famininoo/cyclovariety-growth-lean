import Cyclo.Energy
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Angular characters and the actual iterated Mahler integral

The first variable is integrated on its own circle. The other d variables
have product Haar probability measure. The coefficients are all one.
-/
noncomputable section
namespace Cyclo
open MeasureTheory
open scoped ComplexConjugate

abbrev Vec (d : ℕ) := Fin d → ℤ
abbrev Torus (d : ℕ) := Fin d → UnitAddCircle
variable {d k : ℕ}

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

def phase (x : UnitAddCircle) : ℂ := (AddCircle.toCircle x : ℂ)

lemma phase_add (x y : UnitAddCircle) : phase (x+y) = phase x * phase y := by
  simp [phase,AddCircle.toCircle_add]

lemma phase_zsmul (n : ℤ) (x : UnitAddCircle) : phase (n • x) = phase x ^ n := by
  rw [phase,AddCircle.toCircle_zsmul,Circle.coe_zpow];rfl

def chi (v : Vec d) (x : Torus d) : ℂ := phase (∑ i, v i • x i)

@[simp] lemma chi_norm (v : Vec d) (x : Torus d) : ‖chi v x‖ = 1 := Circle.norm_coe _

@[fun_prop] lemma continuous_chi (v : Vec d) : Continuous (chi v) := by
  have h : Continuous phase := continuous_subtype_val.comp AddCircle.continuous_toCircle
  exact h.comp (by fun_prop : Continuous (fun x : Torus d => ∑ i, v i • x i))

lemma chi_prod (v : Vec d) (x : Torus d) : chi v x = ∏ i, phase (x i) ^ v i := by
  have h (S : Finset (Fin d)) :
      phase (∑ i ∈ S, v i • x i) = ∏ i ∈ S, phase (x i)^v i := by
    induction S using Finset.induction_on with
    | empty => simp [phase]
    | insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,phase_add,phase_zsmul,ih]
  exact h _

lemma chi_add (v w : Vec d) (x : Torus d) : chi (v+w) x = chi v x * chi w x := by
  simp [chi,add_smul,Finset.sum_add_distrib,phase_add]

lemma chi_sub (v w : Vec d) (x : Torus d) : chi (v-w) x = chi v x * conj (chi w x) := by
  have h := chi_add (v-w) w x
  rw [sub_add_cancel] at h
  rw [← Complex.inv_eq_conj (chi_norm w x),h,mul_inv_cancel_right₀
    (norm_ne_zero_iff.mp (by simp : ‖chi w x‖ ≠ 0))]

lemma nontrivial {v : Vec d} (h : v ≠ 0) : ∃ x : Torus d, chi v x = -1 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hs
    exact h (funext hs)
  let a : ℝ := (1/2)/(v i:ℝ)
  have he : (v i) • (a : UnitAddCircle) = (((1/2:ℝ)):UnitAddCircle) := by
    unfold a
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast hi : (v i:ℝ) ≠ 0)]
  refine ⟨Pi.single i (a:UnitAddCircle),?_⟩
  rw [chi,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by
    rw [Pi.single_eq_of_ne hj,smul_zero]),Pi.single_eq_same,he]
  simp only [phase,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one]
  rw [show 2 * Real.pi * (1/2:ℝ) = Real.pi by ring,Complex.exp_pi_mul_I]

lemma orthogonal (v : Vec d) : (∫ x, chi v x) = if v = 0 then (1:ℂ) else 0 := by
  by_cases h : v = 0
  · subst v;simp [chi,phase]
  obtain ⟨y,hy⟩ := nontrivial h
  have e (x : Torus d) : chi v (x+y) = -chi v x := by
    have he : chi v (x+y) = chi v x * chi v y := by
      simp [chi,smul_add,Finset.sum_add_distrib,phase_add]
    rw [he,hy,mul_neg_one]
  have he := integral_add_right_eq_self (μ:=volume) (chi v) y
  simp_rw [e,integral_neg] at he
  rw [if_neg h]
  linear_combination -he / 2

def sumAt (v : Fin k → Vec d) (x : Torus d) : ℂ := ∑ i, chi (v i) x
@[fun_prop] lemma sumAt_cont (v : Fin k → Vec d) : Continuous (sumAt v) := by
  unfold sumAt;fun_prop

def measure (v : Fin k → Vec d) : ℝ :=
  ∫ x : Torus d, Real.circleAverage
    (fun z => Real.log ‖z + ∑ i, ∏ j, phase (x j) ^ (v i j)‖) 0 1

lemma jensen (v : Fin k → Vec d) :
    measure v = ∫ x, Real.log (max 1 ‖sumAt v x‖) := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have h := Polynomial.logMahlerMeasure_X_add_C (sumAt v x)
  simp only [Polynomial.logMahlerMeasure,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    Real.posLog_eq_log_max_one (norm_nonneg _)] at h
  simpa only [sumAt,chi_prod] using h

end Cyclo

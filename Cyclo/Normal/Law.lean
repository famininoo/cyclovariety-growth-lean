import Cyclo.Normal.Limit
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The parity-dependent weak limits of the normalized walks

For even orders the limit is a real standard Gaussian, embedded in the
complex plane. For odd orders it is a standard Gaussian on the real
two-dimensional space ℂ rescaled by 1/√2.
-/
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

open Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace

def normalized (k : ℕ) (x : Torus k.totient) : ℂ :=
  (Real.sqrt k)⁻¹ • sumAt (vector k) x

@[fun_prop] lemma normalized_cont (k : ℕ) : Continuous (normalized k) := by
  unfold normalized;fun_prop

def law (k : ℕ) : ProbabilityMeasure ℂ :=
  ⟨(volume : Measure (Torus k.totient)).map (normalized k),
    Measure.isProbabilityMeasure_map (normalized_cont k).measurable.aemeasurable⟩

def realLaw : ProbabilityMeasure ℂ :=
  ⟨(gaussianReal 0 1).map Complex.ofReal,Measure.isProbabilityMeasure_map (by fun_prop)⟩

def circularLaw : ProbabilityMeasure ℂ :=
  ⟨(stdGaussian ℂ).map ((Real.sqrt (1/2)) • ·),Measure.isProbabilityMeasure_map (by fun_prop)⟩

lemma inner_eq (x u : ℂ) : ⟪x,u⟫ = (conj u * x).re := by
  rw [real_inner_comm,mul_comm]
  rfl

lemma char_law (k : ℕ) (u : ℂ) :
    charFun (law k : Measure ℂ) u = test k (conj u) := by
  change charFun (volume.map (normalized k)) u = _
  rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [inner_eq,normalized,Complex.real_smul,mul_left_comm (conj u),
    Complex.re_ofReal_mul,Sharp.cis,obs]

lemma char_real (u : ℂ) :
    charFun (realLaw : Measure ℂ) u = gaussian ((conj u).re^2/2) := by
  change charFun ((gaussianReal 0 1).map Complex.ofReal) u = _
  rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  have e : (∫ x, Complex.exp (↑(⟪(x:ℂ),u⟫)*Complex.I) ∂(gaussianReal 0 1)) =
      charFun (gaussianReal 0 1) u.re := by
    rw [charFun_apply_real]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by simp [mul_comm])
  rw [e,charFun_gaussianReal,gaussian,Complex.ofReal_exp]
  simp

lemma char_circular (u : ℂ) :
    charFun (circularLaw : Measure ℂ) u = gaussian (‖conj u‖^2/4) := by
  change charFun ((stdGaussian ℂ).map ((Real.sqrt (1/2)) • ·)) u = _
  rw [charFun_map_smul,charFun_stdGaussian,gaussian,Complex.ofReal_exp,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),RCLike.norm_conj]
  push_cast
  rw [mul_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  push_cast
  congr 1
  ring

theorem even_law : Tendsto (fun n : ℕ => law (2*n)) atTop (𝓝 realLaw) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro u
  simp_rw [char_law,char_real]
  exact even_limit _

theorem odd_law : Tendsto (fun n : ℕ => law (2*n+1)) atTop (𝓝 circularLaw) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro u
  simp_rw [char_law,char_circular]
  exact odd_limit _

end Normal
end Cyclo

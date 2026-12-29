import Cyclo.Growth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Characteristic-function bounds from a fourth moment -/
noncomputable section
namespace Cyclo
open MeasureTheory
open scoped Classical ComplexConjugate

variable {d k : ℕ}
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

namespace Sharp

def cis (x : ℝ) := Complex.exp ((x:ℂ) * Complex.I)

@[fun_prop] theorem continuous_cis : Continuous cis := by unfold cis;fun_prop
@[simp] lemma cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] lemma cis_re (x : ℝ) : (cis x).re = Real.cos x := Complex.exp_ofReal_mul_I_re _
lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis,cis,cis,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma linear_error (x : ℝ) : ‖cis x - 1‖ ≤ 2*|x| := by
  rcases le_total |x| 1 with hx|hx
  · have h : ‖(x:ℂ)*Complex.I‖ ≤ 1 := by simpa using hx
    simpa [cis] using Complex.norm_exp_sub_one_le h
  exact (norm_sub_le _ _).trans (by rw [cis_norm,norm_one];linarith)

lemma quadratic (x : ℝ) : ‖cis x - 1 - (x:ℂ)*Complex.I‖ ≤ 3*x^2 := by
  rcases le_total |x| 1 with hx|hx
  · have h : ‖(x:ℂ)*Complex.I‖ ≤ 1 := by simpa using hx
    apply (Complex.norm_exp_sub_one_sub_id_le h).trans
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    nlinarith
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  nlinarith [linear_error x,sq_abs x]

lemma cosine (x : ℝ) : Real.cos x ≤ 1 - x^2/8 + x^4/8 := by
  rcases le_total |x| 1 with hx|hx
  · have h := Real.cos_le_one_sub_mul_cos_sq (hx.trans (by linarith [Real.pi_gt_three]))
    have ht : 1/8 ≤ 2 / Real.pi^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_four,Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg x),sq_nonneg (x^2)]
  have e : 1 ≤ x^2 := by nlinarith [sq_abs x]
  nlinarith [Real.cos_le_one x]

section
variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    {X : Ω → ℝ}

lemma ct {E : Type} [NormedAddCommGroup E] {f : Ω → E} (h : Continuous f) :
    Integrable f :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem char_error (hc : Continuous X) (hz : (∫ x, X x) = 0) (t : ℝ) :
    ‖(∫ x, cis (t * X x)) - 1‖ ≤ (3*t^2) * (∫ x, X x ^ 2) := by
  let f := fun x => cis (t * X x)
  let g := fun x => ((t:ℂ) * X x) * Complex.I
  have hi : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have he : (∫ x, g x) = 0 := by
    unfold g
    rw [integral_mul_const,integral_const_mul,integral_complex_ofReal,hz]
    simp
  have hh : (∫ x, f x - 1 - g x) = (∫ x, cis (t * X x)) - 1 := by
    rw [integral_sub (ct (show Continuous (fun x => f x-1) by fun_prop)) (ct hg),
      integral_sub (ct hi) (integrable_const _),he,sub_zero]
    simp [f]
  rw [← hh,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (ct (by fun_prop)) (ct (by fun_prop))
  intro x
  simpa only [mul_pow,Complex.ofReal_mul,mul_assoc,f,g] using quadratic (t * X x)

theorem real_bound (hc : Continuous X) (t : ℝ) :
    (∫ x, cis (t*X x)).re ≤
      1 - (t^2/8) * (∫ x, X x ^ 2) + (t^4/8) * (∫ x, X x ^ 4) := by
  let f := fun x => cis (t * X x)
  have hf : Continuous f := by unfold f;fun_prop
  have h (x) : (f x).re ≤ 1-(t^2/8)*X x^2 + (t^4/8)*X x^4 := by
    unfold f
    rw [cis_re]
    apply (cosine _).trans
    exact le_of_eq (by ring)
  have hh := integral_mono (ct (show Continuous (fun x => (f x).re) by fun_prop)) (ct (by fun_prop)) h
  have hre : (∫ x, (f x).re) = (∫ x, f x).re := integral_re (ct hf)
  rw [hre,integral_add (ct (by fun_prop)) (ct (by fun_prop)),
    integral_sub (integrable_const _) (ct (by fun_prop)),
    integral_const_mul,integral_const_mul] at hh
  simpa [f] using hh

theorem decay (hc : Continuous X) (hz : (∫ x, X x) = 0)
    {m t : ℝ} (hm : 0 ≤ m)
    (h2 : m/2 ≤ (∫ x, X x ^ 2)) (h2' : (∫ x, X x ^ 2) ≤ m)
    (h4 : (∫ x, X x ^ 4) ≤ 3*m^2) (ht : t^2*m ≤ 1/200) :
    ‖∫ x, cis (t*X x)‖ ^ 2 ≤ 1 - t^2*m/16 := by
  let z := ∫ x, cis (t*X x)
  have h1 : ‖z-1‖ ≤ 3*t^2*m :=
    (char_error hc hz t).trans (mul_le_mul_of_nonneg_left h2' (by positivity))
  have he : ‖z‖^2 = ‖z-1‖^2 + 2*z.re-1 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp
    ring
  have hb := (mul_le_mul_of_nonneg_left h4 (show 0 ≤ t^4/8 by positivity))
  have hl := (mul_le_mul_of_nonneg_left h2 (show 0 ≤ t^2/8 by positivity))
  have hreal := real_bound hc t
  have hv := mul_le_mul_of_nonneg_left ht (show 0 ≤ t^2*m by positivity)
  have hh := pow_le_pow_left₀ (norm_nonneg _) h1 2
  unfold z at *
  linarith [show 0 ≤ t^2*m by positivity]

end
end Sharp
end Cyclo

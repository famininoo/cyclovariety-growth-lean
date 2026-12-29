import Cyclo.Normal.Single
import Cyclo.Normal.Taylor

/-! # A Gaussian approximation for one block -/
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


def phi (u : ℂ) (v : Fin m → Vec d) (t : ℝ) := ∫ x, cis (t*obs u v x)

def gaussian (b : ℝ) : ℂ := (Real.exp (-b) : ℂ)

lemma gaussian_norm {b : ℝ} (hb : 0 ≤ b) : ‖gaussian b‖ ≤ 1 := by
  rw [gaussian,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)

lemma gaussian_error {b : ℝ} (hb : 0 ≤ b) : ‖1-gaussian b‖ ≤ b := by
  rw [gaussian,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)))]
  linarith [Real.add_one_le_exp (-b)]

lemma phi_le (u : ℂ) (v : Fin m → Vec d) (t : ℝ) : ‖phi u v t‖ ≤ 1 := by
  apply (norm_integral_le_of_norm_le_const (C:=1) (Filter.Eventually.of_forall
    (fun x => (cis_norm (t*obs u v x)).le))).trans
  simp

variable {v : Fin m → Vec d} (u : ℂ) {t b : ℝ}

lemma single_error (h : Circular v) (hn : ∀ i, v i ≠ 0) (hm : 0 < m) (ht : 0 ≤ t)
    (hv : (∫ x, obs u v x ^ 2) = (m:ℝ)*b) :
    ‖phi u v t - (1 - (((t*Real.sqrt m)^2*b/2:ℝ):ℂ))‖ ≤
      8*thirdConstant u * (t*Real.sqrt m)^3 := by
  let f := fun x => cis (t*obs u v x)
  let g := fun x => (1:ℂ) + (t:ℂ) * (obs u v x:ℂ)*Complex.I -
    ((t:ℂ)^2/2)*((obs u v x ^ 2:ℝ):ℂ)
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have he : (∫ x, g x) = 1 - (((t*Real.sqrt m)^2*b/2:ℝ):ℂ) := by
    unfold g
    rw [integral_sub (ct (by fun_prop)) (ct (by fun_prop)),
      integral_add (integrable_const _) (ct (by fun_prop)),integral_const,probReal_univ,
      one_smul,integral_mul_const,integral_const_mul,integral_complex_ofReal,mean_zero u hn,
      integral_const_mul,integral_complex_ofReal,hv,mul_pow t,Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hp (x) : ‖f x - g x‖ ≤ (8*t^3) * |obs u v x|^3 := by
    have eq : g x = 1 + ((t*obs u v x:ℝ):ℂ) * Complex.I - ((t*obs u v x:ℝ):ℂ)^2/2 := by
      unfold g;push_cast;ring
    rw [eq]
    simpa only [cis,f,abs_mul,abs_of_nonneg ht,mul_pow,mul_assoc] using oscillatory (t*obs u v x)
  rw [← he,phi,← integral_sub (ct hf) (ct hg)]
  apply (norm_integral_le_integral_norm _).trans
  have hi := integral_mono (ct (by fun_prop)) (ct (by fun_prop)) hp
  rw [integral_const_mul] at hi
  apply hi.trans
  exact (mul_le_mul_of_nonneg_left (mean_third u h hm) (by positivity : 0 ≤ 8*t^3)).trans
    (le_of_eq (by ring))

def constant (u : ℂ) (b : ℝ) := 8*thirdConstant u + b^2

lemma approx (h : Circular v) (hn : ∀ i, v i ≠ 0) (hm : 0 < m) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hv : (∫ x, obs u v x ^ 2) = (m:ℝ)*b)
    (hl : t * Real.sqrt m ≤ 1) :
    ‖phi u v t - gaussian ((t*Real.sqrt m)^2*b/2)‖ ≤
      constant u b * (t*Real.sqrt m)^3 := by
  let q := t*Real.sqrt m
  have hq : 0 ≤ q := by unfold q;positivity
  let c := q^2*b/2
  have hc : 0 ≤ c := by unfold c;positivity
  have he : ‖(1:ℂ) - (c:ℂ) - gaussian c‖ ≤ b^2 * q^3 := by
    rw [gaussian,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    refine (laplace c hc).trans ?_
    have hf : q^4 ≤ q^3 := pow_le_pow_of_le_one hq hl (by decide)
    unfold c
    nlinarith [mul_le_mul_of_nonneg_left hf (sq_nonneg b), mul_nonneg (sq_nonneg b)
      (pow_nonneg hq 3)]
  unfold constant
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (1 - (c:ℂ)) _).trans
    (add_le_add (single_error u h hn hm ht hv) he)

end Normal
end Cyclo

import Cyclo.Moments
import Cyclo.Minorant

/-!
# Uniform logarithmic growth at every size

Only the second moment k and the fourth-moment bound 3 k² enter.
We retain a free real cutoff, in addition to a simple absolute constant.
-/
noncomputable section
namespace Cyclo
open MeasureTheory
open scoped Classical ComplexConjugate

variable {d k : ℕ}
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

section probability
variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

theorem from_moments {R : Ω → ℝ} (hnn : ∀ x, 0 ≤ R x)
    (hi : Integrable (fun x => Real.log (max 1 (R x))))
    (hi₂ : Integrable (fun x => R x ^ 2)) (hi₄ : Integrable (fun x => R x ^ 4))
    {a : ℝ} (ha : 1 < a) (h2 : (∫ x, R x^2) = a)
    (h4 : (∫ x, R x^4) ≤ 3*a^2) {b : ℝ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (a-b)^2 * Real.log b ≤ 6*a^2 * (∫ x, Real.log (max 1 (R x))) := by
  let V := fun x => R x^2 - b
  have hv : Integrable V := hi₂.sub (integrable_const _)
  have ev : (∫ x, V x) = a-b := by
    unfold V
    rw [integral_sub hi₂ (integrable_const _),h2]
    simp
  have e (x) : V x ^ 2 = R x^4 - (2*b)*R x^2 + b^2 := by unfold V;ring
  have hw : Integrable (fun x => V x^2) := by
    simp_rw [e]
    exact (hi₄.sub (hi₂.const_mul _)).add (integrable_const _)
  have ew : (∫ x, V x^2) ≤ 3*a^2 := by
    simp_rw [e]
    have hl : Integrable (fun x => R x^4 - 2*b*R x^2) := hi₄.sub (hi₂.const_mul _)
    rw [integral_add hl (integrable_const _),
      integral_sub hi₄ (hi₂.const_mul _),integral_const_mul,h2]
    simp only [integral_const,probReal_univ,one_smul]
    nlinarith
  let m := 3*a^2
  let w := a-b
  have i₁ := hv.const_mul (2*m*w)
  have i₂ := hw.const_mul (w^2)
  have h := integral_mono ((i₁.sub i₂).const_mul (Real.log b)) (hi.const_mul (2*m^2))
    (fun x => lower_polynomial (hnn x) hb hba)
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul,integral_const_mul,integral_sub i₁ i₂,
    integral_const_mul,integral_const_mul,ev] at h
  have hm : 0 < m := by unfold m;positivity
  apply le_of_mul_le_mul_left _ hm
  have hh := mul_le_mul_of_nonneg_left ew
    (mul_nonneg (Real.log_nonneg hb) (sq_nonneg w))
  unfold m w at *
  linarith

lemma upper_point {t a : ℝ} (ha : 1 < a) :
    2 * Real.log (max 1 t) ≤ Real.log (a+1) + (a+1)⁻¹*(t^2-a) := by
  have h1 : 0 < (max 1 t)^2 := by positivity
  have h2 : 0 < a+1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne',Real.log_pow,Nat.cast_ofNat] at h
  have hle : (max 1 t)^2 ≤ 1+t^2 := by
    rcases le_total 1 t with hu|hu
    · rw [max_eq_right hu];linarith
    · rw [max_eq_left hu];nlinarith
  have e : (1+t^2)/(a+1)-1 = (a+1)⁻¹*(t^2-a) := by field_simp;ring
  linarith [div_le_div_of_nonneg_right hle h2.le]

theorem upper_moment {R : Ω → ℝ} (hi : Integrable (fun x => Real.log (max 1 (R x))))
    (hi₂ : Integrable (fun x => R x ^ 2)) {a : ℝ} (ha : 1 < a) (h2 : (∫ x, R x^2) = a) :
    (∫ x, Real.log (max 1 (R x))) ≤ Real.log (a+1) / 2 := by
  have hl : Integrable (fun x => R x^2-a) := hi₂.sub (integrable_const (μ:=volume) a)
  have hh := integral_mono (hi.const_mul 2)
    ((integrable_const _).add (hl.const_mul (a+1)⁻¹))
    (fun x => upper_point (t:=R x) ha)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add (integrable_const _) (hl.const_mul _),
    integral_const_mul,integral_sub hi₂ (integrable_const _),h2] at hh
  simp only [integral_const,probReal_univ,one_smul,sub_self,mul_zero,add_zero] at hh
  linarith
end probability

variable {v : Fin k → Vec d}

lemma log_integrable (v : Fin k → Vec d) :
    Integrable (fun x => Real.log (max 1 ‖sumAt v x‖)) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact (continuous_const.max (sumAt_cont _).norm).log (fun _ => by positivity)

lemma moment_integrable (v : Fin k → Vec d) (n : ℕ) :
    Integrable (fun x => ‖sumAt v x‖ ^ n) :=
  ((sumAt_cont _).norm.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cutoff (h : Circular v) (hk : 2 ≤ k) {b : ℝ} (hb : 1 ≤ b) (hbk : b ≤ k) :
    ((k:ℝ)-b)^2 * Real.log b ≤ 6*(k:ℝ)^2 * measure v := by
  rw [jensen]
  exact from_moments (fun _ => norm_nonneg _) (log_integrable v)
    (moment_integrable v 2) (moment_integrable v 4)
    (by exact_mod_cast (show 1<k by omega)) (second h.inj) (fourth_le h) hb hbk

theorem growth (h : Circular v) (hk : 2 ≤ k) :
    Real.log k / 192 ≤ measure v ∧ measure v ≤ Real.log (k+1) / 2 := by
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · apply threshold h2
    exact cutoff h hk (by linarith) (by linarith)
  rw [jensen]
  exact upper_moment (log_integrable v) (moment_integrable v 2)
    (by linarith) (second h.inj)

end Cyclo

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pointwise polynomial lower bound

The only input after integration will be a second and a fourth moment.
The parameter b is a threshold for the squared modulus.
-/
namespace Cyclo

theorem lower_polynomial {t b a : ℝ} (ht : 0 ≤ t) (hb : 1 ≤ b) (ha : b ≤ a) :
    Real.log b * (2 * (3*a^2) * (a-b) * (t^2-b) - (a-b)^2 * (t^2-b)^2) ≤
      2 * (3*a^2)^2 * Real.log (max 1 t) := by
  have hlog := Real.log_nonneg hb
  have h₀ := Real.log_nonneg (le_max_left (1:ℝ) t)
  have hs := sub_nonneg.mpr ha
  rcases le_total (t^2) b with h|h
  · have lo : 2 * (3*a^2) * (a-b) * (t^2-b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hlog (sub_nonpos.mpr
      (lo.trans (by positivity)))) (by positivity)
  · have ht' : 1 ≤ t := by nlinarith
    have hl := Real.log_le_log (by linarith : 0 < b) h
    rw [Real.log_pow,Nat.cast_ofNat] at hl
    have hh : 2 * (3*a^2) * (a-b) * (t^2-b) - (a-b)^2 * (t^2-b)^2 ≤ (3*a^2)^2 := by
      nlinarith [sq_nonneg (3*a^2-(a-b)*(t^2-b))]
    rw [max_eq_right ht']
    apply (mul_le_mul_of_nonneg_left hh hlog).trans
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg (3*a^2))).trans (le_of_eq (by ring))

lemma threshold {a x : ℝ} (ha : 2 ≤ a)
    (h : (a-3*a/4)^2 * Real.log (3*a/4) ≤ 6*a^2*x) :
    Real.log a / 192 ≤ x := by
  have h₀ : 0 < a := by linarith
  have hh := Real.log_le_log h₀ (show a ≤ (3*a/4)^2 by nlinarith)
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 6*a^2)
  apply le_trans _ h
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg a)]

end Cyclo

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform Taylor bounds on two rays in the complex plane -/

namespace Cyclo.Normal

lemma oscillatory (x : ℝ) :
    ‖Complex.exp ((x:ℂ)*Complex.I) - (1 + (x:ℂ)*Complex.I - (x:ℂ)^2/2)‖ ≤ 8*|x|^3 := by
  rcases le_total |x| 1 with hx|hx
  · have h : ‖(x:ℂ)*Complex.I‖ ≤ 1 := by simpa using hx
    have e : (1 + (x:ℂ)*Complex.I - (x:ℂ)^2/2) =
        ∑ m ∈ Finset.range 3, ((x:ℂ)*Complex.I)^m / m.factorial := by
      norm_num [Finset.sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq]
      ring
    rw [e]
    refine (Complex.exp_bound h (by decide : 0 < 3)).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_comm 8]
    exact mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (by positivity)
  have h2 := pow_le_pow_right₀ hx (show 2 ≤ (3:ℕ) by decide)
  have h1 := pow_le_pow_right₀ hx (show 1 ≤ (3:ℕ) by decide)
  rw [pow_one] at h1
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I]
  refine (add_le_add le_rfl (norm_sub_le _ _)).trans ?_
  refine (add_le_add le_rfl (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  linarith [sq_abs x]

lemma laplace (x : ℝ) (h : 0 ≤ x) : |Real.exp (-x) - (1-x)| ≤ x^2 := by
  rcases le_total x 1 with hx|hx
  · have e := Real.abs_exp_sub_one_sub_id_le (x:=-x) (by rwa [abs_neg,abs_of_nonneg h])
    rw [show Real.exp (-x) - (1-x) = Real.exp (-x)-1-(-x) by ring]
    simpa only [neg_sq] using e
  have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
  have hp := Real.exp_pos (-x)
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp (-x) - (1-x))]
  nlinarith

end Cyclo.Normal

import Cyclo.Cyclotomic
import Cyclo.Growth

/-!
# The logarithmic lower bound in Conjecture 9.2.1 of Cornelissen, Hokken
and Ringeling, The asymptotic Mahler measure of Gaussian periods

The exponent matrix uses polynomial remainders as in §4.1.2. The bound
holds for every k, before restricting to k = κ(n).
-/
noncomputable section
namespace Cyclo

theorem cyclovariety_growth (k : ℕ) (hk : 2 ≤ k) :
    Real.log k / 192 ≤ cycloMeasure k ∧ cycloMeasure k ≤ Real.log (k+1) / 2 :=
  growth (circular (by omega : 0 < k)) hk

theorem cyclovariety_cutoff (k : ℕ) (hk : 2 ≤ k) (b : ℝ) (hb : 1 ≤ b) (hbk : b ≤ k) :
    ((k:ℝ)-b)^2 * Real.log b ≤ 6*(k:ℝ)^2 * cycloMeasure k :=
  cutoff (circular (by omega : 0 < k)) hk hb hbk

lemma nonnegative (k : ℕ) : 0 ≤ cycloMeasure k := by
  rw [cycloMeasure,jensen]
  exact MeasureTheory.integral_nonneg fun _ => Real.log_nonneg (le_max_left _ _)

/-- In particular the exact lower bound holds for every choice of the
index function, with no exceptions needed. -/
theorem conjecture_9_2_1 (κ : ℕ → ℕ) (n : ℕ) :
    Real.log (κ n) ≤ 192 * cycloMeasure (κ n) := by
  rcases le_or_gt 2 (κ n) with hk|hk
  · linarith [(cyclovariety_growth _ hk).1]
  have h : (κ n:ℝ) ≤ 1 := by exact_mod_cast (show κ n ≤ 1 by omega)
  exact (Real.log_nonpos (Nat.cast_nonneg _) h).trans
    (mul_nonneg (by norm_num) (nonnegative _))

/-- A lower bound with a free constant tending to 1/6. -/
theorem logarithmic_slope {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (k : ℕ) (hk : 2 ≤ k)
    (ht : 1 ≤ δ*k) :
    (1-δ)^2 / 6 * (Real.log k + Real.log δ) ≤ cycloMeasure k := by
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn : (0:ℝ) < k := by linarith
  have h := cyclovariety_cutoff k hk _ ht (mul_le_of_le_one_left hn.le hu)
  rw [Real.log_mul hδ.ne' hn.ne'] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<6*k^2)
  exact le_trans (le_of_eq (by ring)) h

end Cyclo

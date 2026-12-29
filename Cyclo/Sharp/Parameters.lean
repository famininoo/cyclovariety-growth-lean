import Cyclo.Sharp.Factors
import Mathlib.Analysis.Real.Sqrt

/-! # An explicit choice of sample spacing -/
noncomputable section
namespace Cyclo.Sharp

def needed (N : ℕ) := 65536*N^6 + 1
def spacing (N k : ℕ) : ℝ := 16*(N:ℝ)/Real.sqrt k

variable {N k r m j : ℕ}

lemma bounds (hN : 1 ≤ N) (hr : needed N ≤ r)
    (hk : k=(r+1)*m) (hm : 0 < m) (hj : 1 ≤ j) (hjn : j ≤ N) :
    let t := (j:ℝ) * spacing N k
    t^2*m ≤ 1/200 ∧ 64*(N:ℝ)^2 ≤ r*(t^2*m) ∧ 16*(N:ℝ)^2*(t^2*m) ≤ 1 := by
  intro t
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hr' : 65536*(N:ℝ)^6 + 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjn' : (j:ℝ) ≤ N := by exact_mod_cast hjn
  have hmk : (k:ℝ) = ((r:ℝ)+1)*m := by exact_mod_cast hk
  have ht : t^2 * m = 256 * (j:ℝ)^2 * (N:ℝ)^2 / ((r:ℝ)+1) := by
    unfold t spacing
    rw [mul_pow,div_pow,Real.sq_sqrt (by positivity),hmk]
    field_simp
    ring
  have he : 256*(N:ℝ)^2*(t^2*m) ≤ 1 := by
    rw [ht,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    have e := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)) hjn' 2
    linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ 65536*(N:ℝ)^4 by positivity)]
  have hu : 0 ≤ t^2*m := by positivity
  refine ⟨?_,?_,?_⟩
  · have e : (1:ℝ) ≤ (N:ℝ)^2 := one_le_pow₀ h1
    linarith [mul_le_mul_of_nonneg_right e hu]
  · rw [ht,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have h2 : (1:ℝ) ≤ r := by linarith [show 0 ≤ (N:ℝ)^6 by positivity]
    have h3 : (1:ℝ) ≤ (j:ℝ)^2 := one_le_pow₀ hj1
    linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ (r:ℝ)*N^2 by positivity),sq_nonneg (N:ℝ)]
  · linarith [mul_nonneg (sq_nonneg (N:ℝ)) hu]

lemma small_spacing (hN : 1 ≤ N) (hr : needed N ≤ r)
    (hk : k=(r+1)*m) (hm : 0 < m) :
    2*(N:ℝ)*spacing N k ≤ 1 := by
  have h := (bounds hN hr hk hm le_rfl hN).2.2
  simp only [Nat.cast_one,one_mul] at h
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  apply le_of_sq_le_sq _ (by norm_num)
  have hu := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (N:ℝ)^2*(spacing N k)^2)
  nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (sq_nonneg (spacing N k))]

end Cyclo.Sharp

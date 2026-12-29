import Cyclo.Wave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# From finitely many characteristic-function samples to Mahler growth

A squared trigonometric sum detects points where the real part of the
character sum is small. Its expectation is bounded by the prescribed
samples. Everything is on the original Haar probability space.
-/

noncomputable section
namespace Cyclo
open MeasureTheory

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

variable {k d N : ℕ}

namespace Frequency

def angle (v : Fin k → Vec d) (j : ℕ) (t : ℝ) (x : Torus d) : ℝ :=
  (j:ℝ)*t*(sumAt v x).re

def term (v : Fin k → Vec d) (t : ℝ) (i j : ℕ) (x : Torus d) : ℝ :=
  Real.cos (angle v i t x - angle v j t x)

def kernel (v : Fin k → Vec d) (N : ℕ) (t : ℝ) (x : Torus d) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, term v t i.val j.val x

lemma term_cont (v : Fin k → Vec d) (t : ℝ) (i j : ℕ) :
    Continuous (term v t i j) := by
  unfold term angle
  fun_prop

lemma continuous_kernel (v : Fin k → Vec d) (N : ℕ) (t : ℝ) :
    Continuous (kernel v N t) := by
  unfold kernel
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    term_cont v t i.val j.val

lemma nonnegative (v : Fin k → Vec d) (N : ℕ) (t : ℝ) (x : Torus d) :
    0 ≤ kernel v N t x := by
  let c := fun i : Fin N => Real.cos (angle v i.val t x)
  let s := fun i : Fin N => Real.sin (angle v i.val t x)
  have he : kernel v N t x = (∑ i, c i)^2 + (∑ i, s i)^2 := by
    simp only [kernel,term,Real.cos_sub,Finset.sum_add_distrib,sq,
      Finset.sum_mul,Finset.mul_sum,c,s]
    exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
  rw [he]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma small_angle (v : Fin k → Vec d) (i : Fin N) {t : ℝ} (ht : 0 < t)
    (x : Torus d) (hx : ‖sumAt v x‖ ≤ 1/(2*N*t)) :
    |angle v i.val t x| ≤ 1/2 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt i.isLt
  have hle : (i.val:ℝ) ≤ N := by exact_mod_cast i.isLt.le
  rw [angle,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i.val:ℝ)*t)]
  have hu := (Complex.abs_re_le_norm (sumAt v x)).trans hx
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hle ht.le) hu
    (abs_nonneg _) (by positivity)) ?_
  field_simp
  norm_num

lemma large_kernel (v : Fin k → Vec d) {t : ℝ} (ht : 0 < t)
    (x : Torus d) (hx : ‖sumAt v x‖ ≤ 1/(2*N*t)) :
    (N:ℝ)^2 / 4 ≤ kernel v N t x := by
  have hl (i j : Fin N) : (1:ℝ)/4 ≤ term v t i.val j.val x := by
    have h := (abs_sub _ _).trans (add_le_add (small_angle v i ht x hx)
      (small_angle v j ht x hx))
    have hl := abs_le.mp h
    unfold term
    apply le_trans _ Real.one_sub_sq_div_two_le_cos
    nlinarith [mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr hl.1)]
  calc
    _ = ∑ _i : Fin N, ∑ _j : Fin N, (1:ℝ)/4 := by simp;ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hl i j

lemma sample_bound (v : Fin k → Vec d) {t a : ℝ} {j : ℕ}
    (h : ‖∫ x, Complex.exp (((angle v j t x:ℝ):ℂ)*Complex.I)‖ ≤ a) :
    (∫ x, Real.cos (angle v j t x)) ≤ a := by
  have hi : Integrable (fun x => Complex.exp (((angle v j t x:ℝ):ℂ)*Complex.I)) :=
    Continuous.integrable_of_hasCompactSupport (by unfold angle;fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have he (x : Torus d) : Real.cos (angle v j t x) =
      (Complex.exp (((angle v j t x:ℝ):ℂ)*Complex.I)).re :=
    (Complex.exp_ofReal_mul_I_re _).symm
  simp_rw [he]
  exact (integral_re hi).trans_le ((Complex.re_le_norm _).trans h)

lemma term_le (v : Fin k → Vec d) {t : ℝ}
    (h : ∀ j : ℕ, 0 < j → j < N →
      ‖∫ x, Complex.exp (((angle v j t x:ℝ):ℂ)*Complex.I)‖ ≤ 1/(N:ℝ))
    {i j : Fin N} (hij : j < i) :
    (∫ x, term v t i.val j.val x) ≤ 1/(N:ℝ) := by
  have hl : j.val < i.val := hij
  have hh := sample_bound v (t:=t) (j:=i.val-j.val) (h _ (by omega) (by omega))
  have he (x : Torus d) : term v t i.val j.val x = Real.cos (angle v (i.val-j.val) t x) := by
    rw [term,angle,angle,angle,Nat.cast_sub hl.le,sub_mul,sub_mul]
  simp_rw [he]
  exact hh

lemma pair_le (v : Fin k → Vec d) {t : ℝ}
    (h : ∀ j : ℕ, 0 < j → j < N →
      ‖∫ x, Complex.exp (((angle v j t x:ℝ):ℂ)*Complex.I)‖ ≤ 1/(N:ℝ))
    (i j : Fin N) : (∫ x, term v t i.val j.val x) ≤
      (if i=j then (1:ℝ) else 0) + 1/(N:ℝ) := by
  rcases lt_trichotomy i j with hij|he|hij
  · rw [if_neg hij.ne,zero_add]
    have e (x : Torus d) : term v t i.val j.val x = term v t j.val i.val x := by
      rw [term,term,← Real.cos_neg,neg_sub]
    simp_rw [e]
    exact term_le v h hij
  · subst j
    simp only [term,sub_self,Real.cos_zero,integral_const,probReal_univ,one_smul,ite_true]
    exact le_add_of_nonneg_right (by positivity)
  rw [if_neg hij.ne',zero_add]
  exact term_le v h hij

lemma mean_le (v : Fin k → Vec d) {t : ℝ} (hp : 0 < (N:ℝ))
    (h : ∀ j : ℕ, 0 < j → j < N →
      ‖∫ x, Complex.exp (((angle v j t x:ℝ):ℂ)*Complex.I)‖ ≤ 1/(N:ℝ)) :
    (∫ x, kernel v N t x) ≤ 2*(N:ℝ) := by
  have hi (i j : Fin N) : Integrable (term v t i.val j.val) :=
    (term_cont v t _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrow (i : Fin N) : (∫ x, ∑ j : Fin N, term v t i.val j.val x) ≤ 2 := by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    refine le_trans (Finset.sum_le_sum fun j _ => pair_le v h i j) ?_
    rw [Finset.sum_add_distrib]
    simp [hp.ne']
    norm_num
  unfold kernel
  rw [integral_finsetSum]
  · refine le_trans (Finset.sum_le_sum fun i _ => hrow i) ?_
    simp [mul_comm]
  exact fun i _ => integrable_finsetSum _ (fun j _ => hi i j)

lemma lower_point (v : Fin k → Vec d) {t : ℝ} (ht : 0 < t) (hp : 0 < (N:ℝ))
    (hs : 2*(N:ℝ)*t ≤ 1) (x : Torus d) :
    (1 - (4/(N:ℝ)^2)*kernel v N t x)*Real.log (1/(2*N*t)) ≤
      Real.log (max 1 ‖sumAt v x‖) := by
  have hb : 1 ≤ 1/(2*(N:ℝ)*t) := (one_le_div (by positivity)).mpr hs
  have hl := Real.log_nonneg hb
  rcases le_total ‖sumAt v x‖ (1/(2*N*t)) with hx|hx
  · have he : 1 ≤ (4/(N:ℝ)^2)*kernel v N t x := by
      rw [div_mul_eq_mul_div,one_le_div (by positivity)]
      linarith [large_kernel v ht x hx]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hl)
      (Real.log_nonneg (le_max_left _ _))
  refine le_trans (mul_le_of_le_one_left hl (sub_le_self _
    (mul_nonneg (by positivity) (nonnegative v N t x)))) ?_
  exact Real.log_le_log (by positivity) (hx.trans (le_max_right _ _))

end Frequency
open Frequency

theorem from_samples {k d N : ℕ} (v : Fin k → Vec d) {t : ℝ} (hN : 8 < N)
    (ht : 0 < t) (hs : 2*(N:ℝ)*t ≤ 1)
    (h : ∀ j : ℕ, 0 < j → j < N →
      ‖∫ x, Complex.exp ((((j:ℝ)*t*(sumAt v x).re:ℝ):ℂ)*Complex.I)‖ ≤ 1/(N:ℝ)) :
    (1-8/(N:ℝ))*Real.log (1/(2*N*t)) ≤ measure v := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 ≤ Real.log (1/(2*N*t)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr hs)
  have hi : Integrable (kernel v N t) :=
    (continuous_kernel v N t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hii : Integrable (fun x => 1 - (4/(N:ℝ)^2)*kernel v N t x) :=
    (integrable_const _).sub (hi.const_mul _)
  have hu : Integrable (fun x => Real.log (max 1 ‖sumAt v x‖)) :=
    Continuous.integrable_of_hasCompactSupport
      ((continuous_const.max (sumAt_cont _).norm).log (fun _ => by positivity))
      (HasCompactSupport.of_compactSpace _)
  have he := integral_mono (hii.mul_const (Real.log (1/(2*N*t)))) hu (lower_point v ht hp hs)
  rw [integral_mul_const,integral_sub (integrable_const _) (hi.const_mul _),
    integral_const_mul, integral_const,probReal_univ,one_smul] at he
  rw [jensen]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hl) he
  apply sub_le_sub_left
  refine le_trans (mul_le_mul_of_nonneg_left (mean_le v hp h) (by positivity)) ?_
  field_simp
  norm_num

end Cyclo

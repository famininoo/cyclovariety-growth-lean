import Cyclo.Transfer.Reduction
import Cyclo.Sharp.Asymptotic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The upper half of the finite comparison without any exceptional indices

The tangent to the logarithm at k is nonnegative at zero for k ≥ 3.
Deleting the frequency zero gives an explicit finite correction.
-/
noncomputable section
namespace Cyclo.Transfer
open Finset Filter
open scoped Topology

variable {p k n : ℕ} [Fact p.Prime] {w : ZMod p}

lemma tangent (t a : ℝ) (ha : 3 ≤ a) :
    2 * a * Real.log (max 1 t) ≤ a * Real.log a + (t^2-a) := by
  have hp : 0 < a := by linarith
  rcases le_total t 1 with ht|ht
  · have h : 1 ≤ Real.log a := by
      linarith [Real.log_three_gt_d9,Real.log_le_log (by norm_num : (0:ℝ)<3) ha]
    rw [max_eq_left ht,Real.log_one]
    nlinarith [mul_le_mul_of_nonneg_left h hp.le,sq_nonneg t]
  have htp : 0 < t^2 := by have : 0 < t := by linarith
                           positivity
  have h := Real.log_le_sub_one_of_pos (div_pos htp hp)
  rw [Real.log_div htp.ne' hp.ne',Real.log_pow,Nat.cast_ofNat] at h
  rw [max_eq_right ht]
  have hl := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub a (t^2/a),mul_div_cancel₀ _ hp.ne'] at hl
  linarith

-- Match the instance used by the generic meanAway definition.
local instance (priority := high) classicalEq (q : ℕ) : DecidableEq (ZMod q) :=
  fun a b => Classical.propDecidable (a = b)

lemma cardinal_away :
    (((univ.erase (0:ZMod p)).card):ℝ) = (p:ℝ)-1 := by
  have := (Fact.out : p.Prime).two_le
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card,Nat.cast_sub (by omega),Nat.cast_one]

theorem uniform_upper (hk : 1 ≤ k) (hp : p=k*n+1) (hw : IsPrimitiveRoot w k) :
    normalizedMeasure k w n ≤ Real.log k := by
  have h := (Fact.out : p.Prime).two_le
  have ht : (2:ℝ) ≤ p := by exact_mod_cast h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [← average_eq hk hp hw,average,meanAway,ZMod.card,div_le_iff₀ (by linarith)]
  have he (a : ZMod p) : Real.log (max 1 ‖sumMod k w a‖) ≤ Real.log k :=
    Real.log_le_log (by positivity) (max_le hk' (norm_ceiling _ _ _))
  refine (sum_le_card_nsmul _ _ _ (fun i _ => he i)).trans ?_
  rw [nsmul_eq_mul,cardinal_away (p:=p),mul_comm]

theorem corrected_upper (hk : 3 ≤ k) (hp : p=k*n+1) (hw : IsPrimitiveRoot w k) :
    normalizedMeasure k w n ≤ Real.log k / 2 - ((k:ℝ)-1)/(2*(p-1:ℝ)) := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp' : (0:ℝ)<p-1 := by linarith
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hl := sum_le_sum (s:=univ.erase (0:ZMod p))
    (fun a _ => tangent ‖sumMod k w a‖ (k:ℝ) hk')
  rw [←mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,cardinal_away,
    sum_erase_eq_sub (f:=fun a => ‖sumMod k w a‖^2) (mem_univ _),
    second_mod hw,sumMod_zero,Complex.norm_natCast] at hl
  rw [← average_eq (by omega) hp hw,average,meanAway,ZMod.card,div_le_iff₀ hp']
  rw [sub_mul,← div_div,div_mul_cancel₀ _ hp'.ne']
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<k)
  linarith only [hl]

theorem uniform_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ {n p : ℕ} [Fact p.Prime], p = k*n+1 →
      ∀ w : ZMod p, IsPrimitiveRoot w k →
        normalizedMeasure k w n ≤ (1+ε) * cycloMeasure k := by
  have he : 1/2/(1+ε) < 1/2 := by rw [div_lt_iff₀ (by positivity)];linarith
  filter_upwards [eventually_ge_atTop 3,slope_below he] with k hk hh
  intro n p inst hp w hw
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_lt_div_iff₀ (by positivity) (Real.log_pos (by linarith))] at hh
  exact (corrected_upper hk hp hw).trans (by
    linarith [div_nonneg (show 0≤(k:ℝ)-1 by linarith) (show 0≤2*(p-1:ℝ) by linarith)])

theorem pointwise_upper (hn : 1 < n) (ho : Odd n) :
    height n ≤ 192 * torusHeight n := by
  have hn' : 0<n := by omega
  have hk := kappa_two hn ho
  let _ : Fact (kappa n*n+1).Prime := ⟨(least_multiplier hn').1⟩
  have h : height n = normalizedMeasure (kappa n) (generator n hn') n := by
    rw [height,alpha,dif_pos hn']
    rfl
  rw [h]
  exact (uniform_upper (by omega) rfl (generator_spec hn')).trans (conjecture_9_2_1 kappa n)

theorem upper_almost (ε : ℝ) (hε : 0 < ε) :
    Typical (fun n => Odd n → height n ≤ (1+ε) * torusHeight n) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (uniform_asymptotic ε hε)
  have ht : Typical (fun n => 1<n ∧ (K:ℝ)^3 ≤ Real.log n) :=
    typical_of_eventually ((eventually_gt_atTop 1).and
      (growth_log.eventually (eventually_ge_atTop _)))
  refine (ht.and no_tiny_typical).mono fun n h ho => ?_
  have hn := h.1.1
  have hn' : 0<n := by omega
  have hk := kappa_two hn ho
  have hp := (least_multiplier hn').1
  let _ : Fact (kappa n*n+1).Prime := ⟨hp⟩
  have hle : K ≤ kappa n := by
    by_contra! e
    have ht' := h.1.2.trans_lt (h.2 (kappa n) (by omega) hp)
    exact ht'.not_ge (by gcongr)
  rw [height,alpha,dif_pos hn']
  exact hK _ hle rfl _ (generator_spec hn')

theorem comparison_iff_lower :
    conjecture922 ↔ OddBound torusHeight height :=
  ⟨And.left,fun h => ⟨h,192,by norm_num,
    (typical_of_eventually (eventually_gt_atTop 1)).mono (fun _ hn => pointwise_upper hn)⟩⟩

end Cyclo.Transfer

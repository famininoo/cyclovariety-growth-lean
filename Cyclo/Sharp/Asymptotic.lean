import Cyclo.Block
import Cyclo.Frequency
import Cyclo.Sharp.Product
import Cyclo.Sharp.Parameters
import Cyclo.Result

/-!
# The leading asymptotic without factorization restrictions on k

The spacing is 16N/√k. The threshold from the arithmetic factor lemma
is independent of k for each fixed sample count N.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Cyclo
open Sharp

theorem explicit_lower {k N : ℕ} (hN : 8 < N) {r m : ℕ} (hr : needed N ≤ r)
    (hm : 0 < m) (hk : k = (r+1)*m) (hd : r*m.totient ≤ k.totient) :
    (1 - 8/(N:ℝ)) * (Real.log k / 2 - Real.log (32*(N:ℝ)^2)) ≤ cycloMeasure k := by
  have hp : 0 < k := by rw [hk];positivity
  have hnp : 0 < N := by omega
  have ht : 0 < spacing N k := by unfold spacing;positivity
  obtain ⟨v,w,hv,hn,hw,he,hind⟩ := decompose hk hm hd
  have eq : 1/(2*(N:ℝ)*spacing N k) = Real.sqrt k / (32*(N:ℝ)^2) := by
    unfold spacing;field_simp;ring
  rw [← Real.log_sqrt (Nat.cast_nonneg _),← Real.log_div
    (by positivity : Real.sqrt (k:ℝ) ≠ 0) (by positivity),← eq]
  apply from_samples (vector k) hN ht (small_spacing hnp hr hk hm)
  intro j hj hjn
  obtain ⟨hu,hl,hu'⟩ := bounds hnp hr hk hm hj hjn.le
  exact sampled hm hv hn hw he hind hnp (mul_nonneg (Nat.cast_nonneg j) ht.le) hu hl hu'

theorem eventual_lower (N : ℕ) (hN : 8 < N) :
    ∀ᶠ k : ℕ in atTop,
      (1 - 8/(N:ℝ)) * (Real.log k / 2 - Real.log (32*(N:ℝ)^2)) ≤ cycloMeasure k := by
  filter_upwards [large_factor (needed N)] with k hk
  obtain ⟨r,m,hr,hm,he,hd⟩ := hk
  exact explicit_lower hN hr hm he hd

lemma growth_log : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem slope_below {a : ℝ} (ha : a < 1/2) :
    ∀ᶠ k : ℕ in atTop, a < cycloMeasure k / Real.log k := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 8 (4/(1/2-a)))
  obtain ⟨hu,h⟩ := max_lt_iff.mp hN
  have hnp : 0 < (N:ℝ) := by linarith
  have e : a < (1-8/(N:ℝ))/2 := by
    rw [div_lt_iff₀ (by linarith)] at h
    field_simp
    linarith
  let C := (1-8/(N:ℝ)) * Real.log (32*(N:ℝ)^2)
  let b := (1-8/(N:ℝ))/2 - a
  have hb : 0 < b := sub_pos.mpr e
  filter_upwards [eventual_lower N (by exact_mod_cast hu),growth_log.eventually
    (eventually_gt_atTop (C/b)),growth_log.eventually (eventually_gt_atTop 0)] with k hl he hk
  rw [div_lt_iff₀ hb] at he
  rw [lt_div_iff₀ hk]
  unfold C b at he
  linarith

theorem slope_above {a : ℝ} (ha : 1/2 < a) :
    ∀ᶠ k : ℕ in atTop, cycloMeasure k / Real.log k < a := by
  have hb : 0 < 2*a-1 := by linarith
  filter_upwards [eventually_ge_atTop 2,growth_log.eventually
    (eventually_gt_atTop (Real.log 2/(2*a-1))),growth_log.eventually (eventually_gt_atTop 0)]
    with k hk he hp
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht := Real.log_le_log (by positivity : 0 < (k:ℝ)+1)
    (show (k:ℝ)+1 ≤ 2*k by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at ht
  rw [div_lt_iff₀ hb] at he
  rw [div_lt_iff₀ hp]
  linarith [(cyclovariety_growth k hk).2]

theorem asymptotic :
    Tendsto (fun k : ℕ => cycloMeasure k / Real.log k) atTop (𝓝 (1/2)) :=
  tendsto_order.2 ⟨fun _ ha => slope_below ha,fun _ ha => slope_above ha⟩

end Cyclo

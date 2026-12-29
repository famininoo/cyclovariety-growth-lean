import Cyclo.Normal.Product
import Cyclo.Sharp.Factors

/-!
# Directional characteristic functions at every order

The error estimate depends only on the test direction and the number
of independent blocks. Parity determines the limiting variance.
-/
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

open Filter Topology

def test (k : ℕ) (u : ℂ) := phi u (vector k) (Real.sqrt k)⁻¹
def target (k : ℕ) (u : ℂ) := gaussian (varianceAt k u / 2)
def cost (u : ℂ) := 2*‖u‖ + constant u (‖u‖^2) + ‖u‖^2/2

lemma cost_pos (u : ℂ) : 0 < cost u := by
  unfold cost constant thirdConstant
  positivity

lemma unit_scale (hk : k = (r+1)*m) (hm : 0 < m) :
    ((r:ℝ)+1) * ((Real.sqrt k)⁻¹ * Real.sqrt m)^2 = 1 := by
  have hh : (k:ℝ) = ((r:ℝ)+1)*m := by exact_mod_cast hk
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),hh]
  field_simp

lemma gaussian_pow {q b : ℝ} (he : ((r:ℝ)+1)*q^2 = 1) :
    (gaussian (q^2*b/2))^(r+1) = gaussian (b/2) := by
  unfold gaussian
  rw [← Complex.ofReal_pow,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one]
  congr 2
  linear_combination -b/2*he

theorem distance (hk : k=(r+1)*m) (hm : 0 < m)
    (hd : r*m.totient ≤ k.totient) (hr : 2 ≤ r) (u : ℂ) :
    ‖test k u - target k u‖ ≤ cost u * ((Real.sqrt k)⁻¹ * Real.sqrt m) := by
  let q := (Real.sqrt k)⁻¹ * Real.sqrt m
  let b := varianceAt k u
  let w := gaussian (q^2*b/2)
  have he : ((r:ℝ)+1)*q^2 = 1 := unit_scale hk hm
  have hq : 0 ≤ q := by unfold q;positivity
  have hq1 : q ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sq_nonneg q)]
  have hb : 0 ≤ b := variance_nonneg k u
  have hb' : b ≤ ‖u‖^2 := variance_le k u
  have hw : ‖w‖ ≤ 1 := gaussian_norm (by positivity)
  have hc : 0 ≤ constant u b := by unfold constant thirdConstant;positivity
  have hc' : constant u b ≤ constant u (‖u‖^2) :=
    add_le_add_right (pow_le_pow_left₀ hb hb' 2) _
  have hi : ‖w^r - w^(r+1)‖ ≤ q^2*b/2 := by
    rw [pow_succ,show w^r-w^r*w=w^r*(1-w) by ring,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw)).trans
      (gaussian_error (by positivity))
  have ha : (r:ℝ) * (constant u b*q^3) ≤ constant u (‖u‖^2) * q := by
    have hh : (r:ℝ)*q^2 ≤ 1 := by nlinarith [sq_nonneg q]
    have hj := mul_le_mul_of_nonneg_right hh (mul_nonneg hc hq)
    linarith [mul_le_mul_of_nonneg_right hc' hq]
  have ht : q^2*b/2 ≤ ‖u‖^2/2 * q := by
    nlinarith [mul_le_mul_of_nonneg_right (show q^2 ≤ q by nlinarith) hb,
      mul_le_mul_of_nonneg_right hb' hq]
  have hx : target k u = w^(r+1) := (gaussian_pow he).symm
  rw [hx]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (w^r) _).trans ?_
  refine (add_le_add (product_gap hk hm hd hr u (by positivity) hq1) hi).trans ?_
  change 2*‖u‖*q + r*(constant u b*q^3) + q^2*b/2 ≤ cost u * q
  unfold cost
  linarith

theorem characteristic (u : ℂ) :
    Tendsto (fun k : ℕ => test k u - target k u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt ((cost u / ε)^2)
  filter_upwards [large_factor (n+2)] with k hh
  obtain ⟨r,m,hr,hm,hk,hd⟩ := hh
  rw [dist_zero_right]
  refine lt_of_le_of_lt (distance hk hm hd (by omega) u) ?_
  let q := (Real.sqrt k)⁻¹ * Real.sqrt m
  have hp : 0 < k := by rw [hk]; positivity
  have hq : 0 < q := by unfold q;positivity
  have hc := cost_pos u
  have heq : ((r:ℝ)+1)*q^2 = 1 := unit_scale hk hm
  have ht : (cost u / ε)^2 < (r:ℝ)+1 :=
    hn.trans (by exact_mod_cast (show n < r+1 by omega))
  have hs := mul_lt_mul_of_pos_right ht (sq_pos_of_pos hq)
  rw [heq,← mul_pow] at hs
  have he' : cost u / ε * q < 1 := by nlinarith
  rw [div_mul_eq_mul_div,div_lt_one he] at he'
  exact he'

theorem even_limit (u : ℂ) :
    Tendsto (fun n : ℕ => test (2*n) u) atTop (𝓝 (gaussian (u.re^2/2))) := by
  have h := (characteristic u).comp
    (show Tendsto (fun n : ℕ => 2*n) atTop atTop by
      exact tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id)
  have he : ∀ n : ℕ, target (2*n) u = gaussian (u.re^2/2) := by
    intro n
    simp [target,varianceAt]
  have ht := h.add (tendsto_const_nhds (x:=gaussian (u.re^2/2)))
  rw [zero_add] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => by simp only [Function.comp_apply,he]; exact sub_add_cancel _ _

theorem odd_limit (u : ℂ) :
    Tendsto (fun n : ℕ => test (2*n+1) u) atTop (𝓝 (gaussian (‖u‖^2/4))) := by
  have h := (characteristic u).comp
    (show Tendsto (fun n : ℕ => 2*n+1) atTop atTop by
      exact tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id)
  have he : ∀ n : ℕ, target (2*n+1) u = gaussian (‖u‖^2/4) := by
    intro n
    simp only [target,varianceAt,if_neg (show ¬Even (2*n+1) by
      rintro ⟨x,hx⟩;omega)]
    congr 1
    ring
  have ht := h.add (tendsto_const_nhds (x:=gaussian (‖u‖^2/4)))
  rw [zero_add] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => by simp only [Function.comp_apply,he]; exact sub_add_cancel _ _

end Normal
end Cyclo

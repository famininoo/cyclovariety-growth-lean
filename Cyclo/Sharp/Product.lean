import Cyclo.Sharp.Variance

/-!
# Fourier control for sums of independent blocks with one remainder

The last block need not be independent of any other block.
-/
noncomputable section
namespace Cyclo
open MeasureTheory
open scoped Classical ComplexConjugate

variable {d k : ℕ}
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

namespace Sharp

def cf (v : Fin k → Vec d) (t : ℝ) := ∫ x, cis (t*projection v x)

variable {N r m : ℕ} {t : ℝ}

lemma product_small {u : ℝ} (hN : 0 < N) (hu : 0 ≤ u)
    (hl : 64*(N:ℝ)^2 ≤ r*u)
    (z : Fin r → ℂ) (hz : ∀ i, ‖z i‖ ^ 2 ≤ 1-u/16) :
    ‖∏ i, z i‖ ≤ 1 / (2*N:ℝ) := by
  let a := u/16
  have ha : 0 ≤ a := by unfold a;positivity
  have h (i : Fin r) : (1+a)*‖z i‖^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (hz i) (by positivity : 0 ≤ 1+a)).trans ?_
    unfold a
    nlinarith
  have h₀ : (1+a)^r * ‖∏ i, z i‖^2 ≤ 1 := by
    have hp := Finset.prod_le_one (s:=Finset.univ)
      (f:=fun i => (1+a)*‖z i‖^2) (fun _ _ => by positivity) (fun i _ => h i)
    simpa [Finset.prod_mul_distrib,Finset.prod_pow,norm_prod] using hp
  have hb : (2*N:ℝ)^2 ≤ (1+a)^r := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ a) r)
    unfold a;linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,one_pow,mul_comm]
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans h₀

lemma sum_split {v : Fin k → Vec d} {w : Fin m → Vec d} {b : Fin r → Fin m → Vec d}
    (he : ∀ x, sumAt v x = (∑ i, sumAt (b i) x) + sumAt w x)
    (t : ℝ) (x : Torus d) :
    cis (t*projection v x) = (∏ i, cis (t*projection (b i) x))*cis (t*projection w x) := by
  have h (S : Finset (Fin r)) :
      cis (∑ i ∈ S, t*projection (b i) x) = ∏ i ∈ S, cis (t*projection (b i) x) := by
    induction S using Finset.induction_on with
    | empty => simp [cis]
    | insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,cis_add,ih]
  rw [← h,← cis_add,← Finset.mul_sum,← mul_add]
  simp only [projection,he,Complex.add_re,Complex.re_sum]

lemma remainder_bound {v : Fin k → Vec d} {w : Fin m → Vec d}
    {b : Fin r → Fin m → Vec d} (hm : 0 < m) (hw : Circular w)
    (he : ∀ x, sumAt v x = (∑ i, sumAt (b i) x) + sumAt w x)
    (ht : 0 ≤ t) :
    ‖cf v t - ∫ x, ∏ i, cis (t*projection (b i) x)‖ ≤ 2*t*Real.sqrt m := by
  let g := fun x => ∏ i, cis (t*projection (b i) x)
  have h1 : Continuous (fun x => cis (t*projection v x)) := by fun_prop
  have h2 : Continuous g := by unfold g;fun_prop
  have hi (x) : ‖cis (t*projection v x)-g x‖ ≤ 2*t*|projection w x| := by
    have hn : ‖g x‖=1 := by simp [g,norm_prod]
    rw [sum_split he]
    change ‖g x*_ - g x‖ ≤ _
    rw [← mul_sub_one,norm_mul,hn,one_mul]
    exact (linear_error _).trans (by rw [abs_mul,abs_of_nonneg ht,mul_assoc])
  rw [cf,← integral_sub (ct h1) (ct h2)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle := integral_mono (ct ((h1.sub h2).norm)) (ct (by fun_prop)) hi
  rw [integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (abs_bound hw hm) (by positivity))

theorem sampled {v : Fin k → Vec d} {w : Fin m → Vec d} {b : Fin r → Fin m → Vec d}
    (hm : 0 < m) (hb : ∀ i, Circular (b i)) (hn : ∀ i j, b i j ≠ 0) (hw : Circular w)
    (he : ∀ x, sumAt v x = (∑ i, sumAt (b i) x) + sumAt w x)
    (hind : ∀ f : Fin r → ℂ → ℂ, (∀ i, Continuous (f i)) →
      (∫ x, ∏ i, f i (sumAt (b i) x)) = ∏ i, ∫ x, f i (sumAt (b i) x))
    (hN : 0 < N) (ht : 0 ≤ t) (hu : t^2*m ≤ 1/200)
    (hl : 64*(N:ℝ)^2 ≤ r*(t^2*m)) (hu' : 16*(N:ℝ)^2*(t^2*m) ≤ 1) :
    ‖cf v t‖ ≤ 1/(N:ℝ) := by
  have hh := remainder_bound hm hw he ht
  have hfac : (∫ x, ∏ i, cis (t*projection (b i) x)) = ∏ i, cf (b i) t :=
    hind (fun _ z => cis (t*z.re)) (fun _ => by fun_prop)
  rw [hfac] at hh
  have hf := product_small hN (by positivity) hl (fun i => cf (b i) t)
    (fun i => block_decay (hb i) (hn i) hu)
  have hN' : 0 < (N:ℝ) := by positivity
  have hr : 2*t*Real.sqrt m ≤ 1/(2*N:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith
  have ha := norm_le_norm_sub_add (cf v t) (∏ i, cf (b i) t)
  exact ha.trans ((add_le_add (hh.trans hr) hf).trans (le_of_eq (by field_simp;ring)))

end Sharp
end Cyclo

import Cyclo.Normal.Approx
import Cyclo.Normal.Exact

/-! # The characteristic function of the whole sum -/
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

open Blocks

lemma telescoping {ι : Type} (s : Finset ι) (z : ι → ℂ) {w : ℂ} {ε : ℝ}
    (h : ∀ i, ‖z i‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hh : ∀ i, ‖z i - w‖ ≤ ε) :
    ‖(∏ i ∈ s, z i) - w^s.card‖ ≤ s.card*ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ',Nat.cast_succ]
    let y := ∏ j ∈ s, z j
    change ‖z i * y - w*w^s.card‖ ≤ _
    rw [show z i * y - w*w^s.card = z i*(y - w^s.card) + (z i-w)*w^s.card by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (h i)).trans ih)
      ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)).trans (hh i))

lemma split {v : Fin k → Vec d} {w : Fin m → Vec d} {b : Fin r → Fin m → Vec d}
    (he : ∀ x, sumAt v x = (∑ i, sumAt (b i) x) + sumAt w x)
    (u : ℂ) (t : ℝ) (x : Torus d) :
    cis (t*obs u v x) = (∏ i, cis (t*obs u (b i) x))*cis (t*obs u w x) := by
  have h (S : Finset (Fin r)) :
      cis (∑ i ∈ S, t*obs u (b i) x) = ∏ i ∈ S, cis (t*obs u (b i) x) := by
    induction S using Finset.induction_on with
    | empty => simp [cis]
    | insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,cis_add,ih]
  rw [← h,← cis_add,← Finset.mul_sum,← mul_add]
  simp only [obs,he,mul_add,Finset.mul_sum,Complex.add_re,Complex.re_sum]

theorem remainder {t : ℝ} (hk : k=(r+1)*m) (hm : 0 < m)
    (hd : r*m.totient ≤ k.totient) (u : ℂ) (ht : 0 ≤ t) :
    ‖phi u (vector k) t - ∏ i : Fin r, phi u (row hk i.castSucc) t‖ ≤
      2*‖u‖*(t*Real.sqrt m) := by
  let w := row hk (Fin.last r)
  let v := fun i : Fin r => row hk i.castSucc
  let g := fun x => ∏ i, cis (t*obs u (v i) x)
  have h1 : Continuous (fun x => cis (t*obs u (vector k) x)) := by fun_prop
  have h2 : Continuous g := by unfold g;fun_prop
  have hi (x) : ‖cis (t*obs u (vector k) x)-g x‖ ≤ 2*t*|obs u w x| := by
    have hn : ‖g x‖=1 := by simp [g,norm_prod]
    rw [split (b:=v) (w:=w) (split_sum hk)]
    change ‖g x*_ - g x‖ ≤ _
    rw [← mul_sub_one,norm_mul,hn,one_mul]
    exact (linear_error _).trans (by rw [abs_mul,abs_of_nonneg ht,mul_assoc])
  have hf : (∫ x, g x) = ∏ i : Fin r, phi u (row hk i.castSucc) t :=
    factor_averages v (translate hk hm hd) (fun _ z => cis (t*(u*z).re)) (fun _ => by fun_prop)
  rw [← hf,phi,← integral_sub (ct h1) (ct h2)]
  apply (norm_integral_le_integral_norm _).trans
  have hle := integral_mono (ct ((h1.sub h2).norm)) (ct (by fun_prop)) hi
  rw [integral_const_mul] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_left (mean_abs u (row_circular hk hm _) hm)
    (by positivity : 0 ≤ 2*t)).trans (le_of_eq (by ring)))

def varianceAt (k : ℕ) (u : ℂ) := if Even k then u.re^2 else ‖u‖^2/2

lemma variance_nonneg (k : ℕ) (u : ℂ) : 0 ≤ varianceAt k u := by
  unfold varianceAt; split <;> positivity

lemma variance_le (k : ℕ) (u : ℂ) : varianceAt k u ≤ ‖u‖^2 := by
  unfold varianceAt
  split
  · simpa using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm u) 2
  · nlinarith

theorem product_gap {t : ℝ} (hk : k=(r+1)*m) (hm : 0 < m) (hd : r*m.totient ≤ k.totient)
    (hr : 2 ≤ r) (u : ℂ) (ht : 0 ≤ t) (hl : t*Real.sqrt m ≤ 1) :
    let q := t*Real.sqrt m
    let b := varianceAt k u
    let w := gaussian (q^2*b/2)
    ‖phi u (vector k) t - w^r‖ ≤ 2*‖u‖*q + r*(constant u b*q^3) := by
  intro q b w
  have hb := variance_nonneg k u
  have hw : ‖w‖ ≤ 1 := gaussian_norm (by unfold q b;positivity)
  have hh := telescoping (Finset.univ : Finset (Fin r)) (fun i => phi u (row hk i.castSucc) t)
    (fun _ => phi_le _ _ _) hw (fun i => approx u (row_circular hk hm _) (row_nonzero hk hm _)
      hm ht hb (row_variance hk hm hd hr _ u) hl)
  rw [Finset.card_univ,Fintype.card_fin] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (remainder hk hm hd u ht) hh)

end Normal
end Cyclo

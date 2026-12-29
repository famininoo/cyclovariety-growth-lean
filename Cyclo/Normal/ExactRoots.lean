import Cyclo.Cyclotomic
import Cyclo.Moments
import Cyclo.Block

/-! Exact second moments in every complex direction. The second
non-Hermitian moment counts antipodal pairs in the cyclotomic orbit. -/
noncomputable section
namespace Cyclo.Normal
open MeasureTheory
open scoped Classical
variable {k : ℕ}

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

theorem nonzero (hk : 0 < k) (i : Fin k) : vector k i ≠ 0 := by
  obtain ⟨f,_,hn⟩ := circular hk
  intro he
  have h := hn i
  rw [he,map_zero,norm_zero] at h
  exact zero_ne_one h

set_option maxHeartbeats 800000 in
lemma label_zero {z : ℂ} (hk : 0 < k) (hz : IsPrimitiveRoot z k)
    {v : Vec k.totient} (hv : label k.totient z v = 0) : v = 0 := by
  have he : ∑ j, (v j:ℚ) • z^j.val = 0 := by
    simpa [label,Algebra.smul_def] using hv
  have hi := Fintype.linearIndependent_iff.mp (Blocks.basic_independent hk hz)
    (fun j => (v j:ℚ)) he
  funext j
  exact_mod_cast hi j

lemma half_power {z : ℂ} (hz : IsPrimitiveRoot z k) (hk : 0 < k) (he : Even k) :
    z^(k/2) = -1 := by
  obtain ⟨m,hm⟩ := he
  have hp : 0 < m := by omega
  have hd : m ∣ k := ⟨2,by omega⟩
  have h₂ : k/m = 2 := by rw [show k = m*2 by omega,Nat.mul_div_cancel_left _ hp]
  have hroot := hz.pow_of_dvd hp.ne' hd
  rw [h₂] at hroot
  rw [show k/2 = m by omega]
  exact hroot.eq_neg_one_of_two_right

lemma opposite_pow {z : ℂ} (hk : 0 < k) (hz : IsPrimitiveRoot z k) (i : Fin k) :
    (∃ j : Fin k, z^i.val + z^j.val = 0) ↔ Even k := by
  constructor
  · rintro ⟨j,hj⟩
    have ha := congrArg (· ^ k) (add_eq_zero_iff_eq_neg.mp hj)
    have hup (l : ℕ) : (z ^ l) ^ k = 1 := by
      rw [←pow_mul,mul_comm l,pow_mul,hz.pow_eq_one,one_pow]
    rw [neg_eq_neg_one_mul,mul_pow,hup,hup,mul_one] at ha
    by_contra h
    have ho : Odd k := Nat.not_even_iff_odd.mp h
    rw [ho.neg_one_pow] at ha
    norm_num at ha
  · intro he
    let j : Fin k := ⟨(i.val+k/2)%k,Nat.mod_lt _ hk⟩
    have he' : z^j.val = z^(i.val+k/2) := by
      have h := pow_mod_orderOf z (i.val+k/2)
      rw [←hz.eq_orderOf] at h
      exact h
    exact ⟨j,by rw [he',pow_add,half_power hz hk he,mul_neg_one,add_neg_cancel]⟩

lemma opposite_iff (hk : 0 < k) (i : Fin k) :
    (∃ j, vector k i + vector k j = 0) ↔ Even k := by
  let z := Complex.exp (2 * Real.pi * Complex.I / k)
  have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk.ne'
  rw [←opposite_pow hk hz i]
  apply exists_congr
  intro j
  have he : label k.totient z (vector k i + vector k j) = z^i.val + z^j.val := by
    rw [map_add,power hk hz,power hk hz]
  rw [←he]
  exact ⟨fun e => by rw [e,map_zero],label_zero hk hz⟩

lemma parity {r m : ℕ} (hk : k = (r+1)*m) (hm : 0 < m)
    (hd : r*m.totient ≤ k.totient) (hr : 2 ≤ r) :
    Even k ↔ Even m := by
  constructor
  · intro he
    by_contra h
    obtain ⟨l,hl⟩ := Nat.not_even_iff_odd.mp h
    have hp : 0 < k := by rw [hk]; positivity
    let z := Complex.exp (2 * Real.pi * Complex.I / k)
    have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hp.ne'
    have he₀ := half_power hz hp he
    let i : Fin r := ⟨0,by omega⟩
    let j : Fin r := ⟨(r+1)/2,by omega⟩
    have hj : j ≠ i := by
      intro e
      have heq : (r+1)/2 = 0 := congrArg Fin.val e
      omega
    have hh : j.val + (r+1)*l = k/2 := by
      change (r+1)/2 + (r+1)*l = k/2
      have : k = 2*((r+1)*l) + (r+1) := by rw [hk,hl];ring
      omega
    obtain ⟨F,hF⟩ := Blocks.select hk hm hd hz i
    have h₁ : F 1 = 1 := by simpa [i] using hF i 0
    have h₂ := hF j l
    rw [if_neg hj,hh,he₀,map_neg,h₁] at h₂
    norm_num at h₂
  · intro h
    rw [hk]
    exact h.mul_left _

lemma row_opposite {r m : ℕ} (hk : k = (r+1)*m) (hm : 0 < m)
    (i : Fin (r+1)) (l : Fin m) :
    (∃ j, Blocks.row hk i l + Blocks.row hk i j = 0) ↔ Even m := by
  have hp : 0 < k := by rw [hk];positivity
  let z := Complex.exp (2 * Real.pi * Complex.I / k)
  have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hp.ne'
  have hw : IsPrimitiveRoot (z^(r+1)) m := by
    have h := hz.pow_of_dvd (Nat.succ_ne_zero r) (by rw [hk];exact dvd_mul_right _ _)
    rwa [hk,Nat.mul_div_cancel_left _ (Nat.succ_pos r)] at h
  have hne : z^i.val ≠ 0 := pow_ne_zero _ (hz.ne_zero hp.ne')
  have he (j : Fin m) :
      label k.totient z (Blocks.row hk i j) = z^i.val * (z^(r+1))^j.val := by
    rw [←pow_mul,←pow_add]
    exact power hp hz (Blocks.index hk (j,i))
  rw [←opposite_pow hm hw l]
  apply exists_congr
  intro j
  have hh : Blocks.row hk i l + Blocks.row hk i j = 0 ↔
      label k.totient z (Blocks.row hk i l + Blocks.row hk i j) = 0 :=
    ⟨fun e => by rw [e,map_zero],label_zero hp hz⟩
  rw [hh,map_add,he,he,←mul_add,mul_eq_zero]
  exact or_iff_right hne

end Cyclo.Normal

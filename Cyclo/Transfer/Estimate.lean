import Cyclo.Result
import Mathlib.Data.ZMod.Basic

/-! # Finite moment and comparison inequalities -/
noncomputable section
namespace Cyclo.Transfer
open Finset
open scoped Classical

lemma energy_le {I G : Type} [AddCommGroup I] [AddCommGroup G]
    {k : ℕ} {v : Fin k → I} {w : Fin k → G}
    (h : ∀ i j a b, v i + v j = v a + v b → w i + w j = w a + w b) :
    energy v ≤ energy w := by
  unfold energy
  apply Finset.sum_le_sum;intro i _
  apply Finset.sum_le_sum;intro j _
  apply Finset.sum_le_sum;intro a _
  apply Finset.sum_le_sum;intro b _
  split
  · rename_i he
    rw [if_pos (h _ _ _ _ he)]
  split <;> norm_num

lemma averaged {I : Type} [Fintype I] {p : ℕ} (hp : Fintype.card I = p)
    (R : I → ℝ) (hnn : ∀ i, 0 ≤ R i) {a : ℝ} (ha : 2 ≤ a)
    (h2 : (∑ i, R i^2) = p*a) (h4 : (∑ i, R i^4) ≤ p * (4*a^2)) :
    (p:ℝ)*Real.log a ≤ 288 * ∑ i, Real.log (max 1 (R i)) := by
  let b := 3*a/4
  let V := fun i => R i^2 - b
  have hb : 1 ≤ b := by unfold b;linarith
  have hba : b ≤ a := by unfold b;linarith
  have ev : (∑ i, V i) = p * (a-b) := by
    unfold V
    rw [sum_sub_distrib,h2,sum_const,card_univ,hp,nsmul_eq_mul,mul_sub]
  have ew : (∑ i, V i ^ 2) ≤ p * (4*a^2) := by
    have e (i) : V i ^ 2 = R i^4 - (2*b)*R i^2 + b^2 := by unfold V;ring
    simp_rw [e]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,h2,sum_const,card_univ,hp,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (show b^2 ≤ 2*b*a by nlinarith)
      (Nat.cast_nonneg (α:=ℝ) p)]
  have h := Finset.sum_le_sum (s:=univ) (fun i _ => lower_polynomial (hnn i) hb hba)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at h
  change Real.log b * (2 * (3*a^2) * (a-b) * (∑ i, V i) -
    (a-b)^2 * (∑ i, V i ^ 2)) ≤ _ at h
  rw [ev] at h
  have h' : (p:ℝ)*(a-b)^2*Real.log b ≤ 9*a^2 * ∑ i, Real.log (max 1 (R i)) := by
    have hl := Real.log_nonneg hb
    have he := mul_le_mul_of_nonneg_left ew (mul_nonneg hl (sq_nonneg (a-b)))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a^2)
    linarith
  have hlog := Real.log_le_log (by linarith : 0 < a)
    (show a ≤ b^2 by unfold b;nlinarith)
  rw [Real.log_pow,Nat.cast_ofNat] at hlog
  have hc := mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ (p:ℝ)*a^2)
  unfold b at h' hc
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a^2)
  linarith

def meanAway {I : Type} [Zero I] [Fintype I] (R : I → ℝ) : ℝ :=
  (∑ i ∈ univ.erase (0:I), Real.log (max 1 (R i))) / ((Fintype.card I:ℝ) - 1)

theorem away {I : Type} [Zero I] [Fintype I] {p : ℕ} (hp : Fintype.card I = p)
    (hp' : 576 ≤ p) (R : I → ℝ) (hnn : ∀ i, 0 ≤ R i)
    {a : ℝ} (ha : 2 ≤ a) (hr : ∀ i, R i ≤ a)
    (h2 : (∑ i, R i^2) = p*a) (h4 : (∑ i, R i^4) ≤ p * (4*a^2)) :
    Real.log a / 576 ≤ meanAway R ∧ meanAway R ≤ Real.log a := by
  have hp0 : (576:ℝ) ≤ p := by exact_mod_cast hp'
  have hc : 0 < (p:ℝ)-1 := by linarith
  have hle (i) : Real.log (max 1 (R i)) ≤ Real.log a :=
    Real.log_le_log (by positivity) (max_le (by linarith) (hr i))
  rw [meanAway,hp]
  constructor
  · rw [le_div_iff₀ hc,sum_erase_eq_sub (mem_univ _)]
    linarith [averaged hp R hnn ha h2 h4,hle 0,
      mul_le_mul_of_nonneg_right hp0 (Real.log_nonneg (by linarith : 1 ≤ a)),
      Real.log_nonneg (by linarith : 1 ≤ a)]
  rw [div_le_iff₀ hc]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hle i)).trans (by
    rw [nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,hp,Nat.cast_sub (by omega),
      Nat.cast_one,mul_comm])

end Cyclo.Transfer

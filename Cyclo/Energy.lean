import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FieldSimp

/-!
# Additive energy of a set labeled by distinct points of a circle

An additive relation among exponent vectors gives exactly the same
relation among their labels. A non-diameter chord is determined by its
midpoint. Zero midpoint contributes at most k² ordered quadruples.
-/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclo

lemma chord {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) (he : a+b=c+d) (hne : a+b ≠ 0) : c=a ∨ c=b := by
  have hn (x : ℂ) (hx : ‖x‖ = 1) : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx];norm_num)
  have h := congrArg (starRingEnd ℂ) he
  rw [map_add,map_add,← Complex.inv_eq_conj ha,← Complex.inv_eq_conj hb,
    ← Complex.inv_eq_conj hc,← Complex.inv_eq_conj hd] at h
  have hp : a*b = c*d := by
    have h1 := hn a ha
    have h2 := hn b hb
    have h3 := hn c hc
    have h4 := hn d hd
    have e : (a+b)/(a*b) = (c+d)/(c*d) := by
      rw [add_div,add_div]
      field_simp at h ⊢
      ring_nf at h ⊢
      exact h
    rw [← he] at e
    exact (mul_left_cancel₀ hne ((div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)).mp e)).symm
  apply or_iff_not_imp_left.mpr
  intro hca
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hca)
  rw [mul_zero]
  linear_combination hp - c * he

variable {k : ℕ} {G : Type} [AddCommGroup G]

def Circular (v : Fin k → G) := ∃ f : G →+ ℂ,
  Function.Injective (fun i => f (v i)) ∧ ∀ i, ‖f (v i)‖ = 1

lemma Circular.inj {v : Fin k → G} (h : Circular v) : Function.Injective v := by
  obtain ⟨f,hf,_⟩ := h
  exact fun i j e => hf (congrArg f e)

def energy (v : Fin k → G) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, if v i + v j = v a + v b then (1:ℝ) else 0

lemma at_most_one (p : Fin k → Prop) (h : ∀ i j, p i → p j → i=j) :
    (∑ i, if p i then (1:ℝ) else 0) ≤ 1 := by
  by_cases he : ∃ i, p i
  · obtain ⟨a,ha⟩ := he
    rw [Finset.sum_eq_single_of_mem a (mem_univ _) (fun j _ hj =>
      if_neg (fun hh => hj (h j a hh ha))),if_pos ha]
  push Not at he
  simp [he]

theorem energy_bound {v : Fin k → G} (h : Circular v) :
    energy v ≤ 3 * (k:ℝ)^2 := by
  have vi := h.inj
  obtain ⟨f,hf,hn⟩ := h
  have row (i j a : Fin k) : (∑ b, if v i + v j = v a + v b then (1:ℝ) else 0) ≤
      (if a=i then (1:ℝ) else 0) + (if a=j then 1 else 0) +
        (if f (v i)+f (v j)=0 then 1 else 0) := by
    by_cases hex : ∃ b, v i + v j = v a + v b
    · obtain ⟨b,hb⟩ := hex
      have hm : f (v i)+f (v j) = f (v a)+f (v b) := by simpa using congrArg f hb
      have hs : a=i ∨ a=j ∨ f (v i)+f (v j)=0 := by
        by_cases h0 : f (v i)+f (v j)=0
        · exact .inr (.inr h0)
        exact (chord (hn i) (hn j) (hn a) (hn b) hm h0).imp (fun e => hf e) (fun e => .inl (hf e))
      have le : (∑ b, if v i + v j = v a + v b then (1:ℝ) else 0) ≤ 1 := by
        apply at_most_one
        intro b c e g
        exact vi (add_left_cancel (e.symm.trans g))
      apply le.trans
      split_ifs <;> norm_num
      tauto
    · push Not at hex
      simp only [if_neg (hex _),sum_const_zero]
      split_ifs <;> norm_num
  have partial_sum (i j : Fin k) :
      (∑ a, ∑ b, if v i + v j = v a + v b then (1:ℝ) else 0) ≤
      2 + k * (if f (v i)+f (v j)=0 then (1:ℝ) else 0) := by
    apply le_trans (Finset.sum_le_sum (fun a _ => row i j a))
    simp [sum_add_distrib]
    norm_num
  have each (i : Fin k) :
      (∑ j, ∑ a, ∑ b, if v i + v j = v a + v b then (1:ℝ) else 0) ≤
      (k:ℝ) * 3 := by
    apply le_trans (Finset.sum_le_sum (fun j _ => partial_sum i j))
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have he := at_most_one (fun j => f (v i)+f (v j)=0)
      (fun u w hu hw => hf (add_left_cancel (hu.trans hw.symm)))
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) k)]
  unfold energy
  apply le_trans (Finset.sum_le_sum (fun i _ => each i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Cyclo

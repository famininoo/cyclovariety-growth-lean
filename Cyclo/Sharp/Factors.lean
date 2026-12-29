import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
# A large factor with almost full relative cyclotomic degree

Choose a large prime factor if one is available. Otherwise retain in m
a complete set of prime divisors while bounding m by the fixed factorial.
-/
namespace Cyclo.Sharp
open Nat Filter

lemma large_factor (B : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ r m : ℕ, B ≤ r ∧ 0 < m ∧ k=(r+1)*m ∧ r*m.totient ≤ k.totient := by
  filter_upwards [eventually_gt_atTop (B*B.factorial)] with k hk
  have hn := Nat.pos_of_ne_zero (by omega : k ≠ 0)
  by_cases h : ∃ p ∈ k.primeFactors, B < p
  · obtain ⟨p,hp,hb⟩ := h
    have hpr := prime_of_mem_primeFactors hp
    obtain ⟨m,he⟩ := dvd_of_mem_primeFactors hp
    refine ⟨p-1,m,by omega,(Nat.pos_of_mul_pos_left (he ▸ hn)),?_,?_⟩
    · rw [Nat.sub_add_cancel hpr.pos];exact he
    · rw [he,← totient_prime hpr]
      exact totient_super_multiplicative _ _
  push Not at h
  let m := k.gcd B.factorial
  have hm : 0 < m := Nat.gcd_pos_of_pos_left B.factorial hn
  have hd : m ∣ k := Nat.gcd_dvd_left _ _
  have hle : m ≤ B.factorial := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.gcd_dvd_right _ _)
  have eq : m.primeFactors = k.primeFactors := by
    apply Finset.Subset.antisymm (primeFactors_mono hd hn.ne')
    intro p hp
    exact mem_primeFactors.mpr ⟨prime_of_mem_primeFactors hp,Nat.dvd_gcd
      (dvd_of_mem_primeFactors hp) (Nat.dvd_factorial (pos_of_mem_primeFactors hp) (h p hp)),hm.ne'⟩
  let q := k / m
  have he : q*m = k := Nat.div_mul_cancel hd
  have hl : B < q := by
    by_contra! hh
    exact hk.not_ge (he ▸ Nat.mul_le_mul hh hle)
  have e : q*m.totient = k.totient := by
    have h0 : 0 < ∏ p ∈ k.primeFactors, p := Finset.prod_pos fun _ h => pos_of_mem_primeFactors h
    have h1 := totient_mul_prod_primeFactors m
    rw [eq] at h1
    apply mul_right_cancel₀ h0.ne'
    rw [mul_assoc,h1,totient_mul_prod_primeFactors,← mul_assoc,he]
  exact ⟨q-1,m,by omega,hm,by rw [Nat.sub_add_cancel (by omega : 1 ≤ q),he],
    (Nat.mul_le_mul_right _ (Nat.sub_le q 1)).trans e.le⟩

end Cyclo.Sharp

import Cyclo.Transfer.Comparison
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Associated

/-!
# A single integer certificate for all the exceptional primes

Normalize a quadruple by dividing by its first entry. Omit the
identically vanishing cyclotomic relations from the product.
-/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Cyclo.Transfer

abbrev Triples (k : ℕ) := Fin k × Fin k × Fin k
variable {k p : ℕ}

def relation (t : Triples k) : ℤ[X] :=
  1 + X ^ t.1.val - (X ^ t.2.1.val + X ^ t.2.2.val)

def collision {K : Type} [Field K] (z : K) (t : Triples k) : Prop :=
  1 + z^t.1.val = z^t.2.1.val + z^t.2.2.val

theorem test_zero {K : Type} [Field K] (z : K) (t : Triples k) :
    aeval z (relation t) = 0 ↔ collision z t := by
  simp [relation,collision,sub_eq_zero]

lemma transfer_zero (hk : 0 < k) {z : ℂ} (hz : IsPrimitiveRoot z k) (t : Triples k)
    (h : res k (relation t) = 0) : collision z t := by
  rw [← test_zero]
  let f := relation t
  have hprod : (∏ u ∈ primitiveRoots k ℂ, aeval u f) = 0 := by
    rw [←res_product hz,show res k f = 0 from h,Int.cast_zero]
  obtain ⟨u,hu,hf⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hprim := (mem_primitiveRoots hk).mp hu
  have hd := minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hk) hf
  rw [←cyclotomic_eq_minpoly hprim hk,cyclotomic_eq_minpoly hz hk] at hd
  change aeval z f = 0
  obtain ⟨g,hg⟩ := hd
  rw [hg,map_mul,minpoly.aeval,zero_mul]

def witness (t : Triples k) := max 1 (res k (relation t)).natAbs
def certificate (k : ℕ) := ∏ t : Triples k, witness t

theorem witness_le (hk : 0 < k) (t : Triples k) : witness t ≤ 4^k.totient := by
  apply max_le (one_le_pow₀ (by norm_num))
  apply res_bound hk (Complex.isPrimitiveRoot_exp k hk.ne')
  intro z hz
  have h := hz.norm'_eq_one hk.ne'
  rw [relation,map_sub,map_add,map_one,map_add,map_pow,map_pow,map_pow,aeval_X]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  norm_num [norm_pow,h]

theorem certificate_bounds (hk : 0 < k) :
    0 < certificate k ∧ certificate k ≤ (4^(k^2))^(k.totient*k) := by
  constructor
  · exact Finset.prod_pos (fun t _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  · refine (Finset.prod_le_prod (s:=univ) (fun _ _ => Nat.zero_le _) (fun t _ => witness_le hk t)).trans ?_
    rw [prod_const,card_univ]
    simp only [Triples,Fintype.card_prod,Fintype.card_fin,← pow_mul]
    exact le_of_eq (by congr 1;ring)

lemma primes_coprime {P : Finset ℕ} {m d : ℕ}
    (h : ∀ p ∈ P, Nat.Prime p) (hd : ∀ p ∈ P, p^d ∣ m) :
    (∏ p ∈ P, p)^d ∣ m := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hp := h a (mem_insert_self _ _)
    have hs : ∀ p ∈ S, Nat.Prime p := fun p h₁ => h p (mem_insert_of_mem h₁)
    have e : Nat.Coprime a (∏ p ∈ S, p) := by
      rw [hp.coprime_iff_not_dvd]
      intro he
      obtain ⟨q,hq,hq'⟩ := (hp.prime.dvd_finsetProd_iff _).mp he
      exact ha (((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hq').symm ▸ hq)
    rw [prod_insert ha,mul_pow]
    exact ((e.pow_left d).pow_right d).mul_dvd_of_dvd_of_dvd (hd a (mem_insert_self _ _))
      (ih hs (fun p h₁ => hd p (mem_insert_of_mem h₁)))

theorem product_bound (hk : 0 < k) (P : Finset ℕ) (h : ∀ p ∈ P, Nat.Prime p)
    (hd : ∀ p ∈ P, p^(k.totient*k) ∣ certificate k) :
    (∏ p ∈ P, p) ≤ 4^(k^2) := by
  obtain ⟨hc,he⟩ := certificate_bounds hk
  have hl := (Nat.le_of_dvd hc (primes_coprime h hd)).trans he
  by_contra! hbad
  exact hl.not_gt (Nat.pow_lt_pow_left hbad (Nat.mul_pos (Nat.totient_pos.mpr hk) hk).ne')

end Cyclo.Transfer

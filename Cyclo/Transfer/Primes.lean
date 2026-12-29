import Cyclo.Transfer.Certificate
import Cyclo.Transfer.Multiplicity
import Cyclo.Transfer.Normalize

/-!
# A uniform bound on the product of exceptional primes

For fixed k, the product of primes p where the k-element subgroup
has additive energy above 4 k² is at most 4^(k²). Count all primitive
generators before taking the resultant bound.
-/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace Cyclo.Transfer

variable {k p : ℕ}

def hits (k : ℕ) {K : Type} [Field K] (z : K) : Finset (Triples k) :=
  univ.filter (collision z)

def extra (k : ℕ) {K : Type} [Field K] (z : K) (t : Triples k) :=
  collision z t ∧ res k (relation t) ≠ 0

lemma normalized {K : Type} [Field K] (hk : 0 < k) {z : K} (hz : IsPrimitiveRoot z k) :
    energy (fun i : Fin k => z^i.val) = (k:ℝ) * (hits k z).card :=
  normalized_energy hk hz

lemma small_complex (hk : 0 < k) {z : ℂ} (hz : IsPrimitiveRoot z k) :
    (hits k z).card ≤ 3*k := by
  have h : Circular (fun i : Fin k => z^i.val) := by
    refine ⟨AddMonoidHom.id ℂ,fun i j e => Fin.ext (hz.pow_inj i.isLt j.isLt e),?_⟩
    intro i
    change ‖z^i.val‖=1
    rw [norm_pow,hz.norm'_eq_one hk.ne',one_pow]
  have he := energy_bound h
  rw [normalized hk hz] at he
  have e : ((hits k z).card:ℝ) ≤ 3*k := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by positivity)
    exact he.trans_eq (by ring)
  exact_mod_cast e

lemma many_extras {K : Type} [Field K] (hk : 0 < k) {w : K} (hw : IsPrimitiveRoot w k)
    (he : 4*(k:ℝ)^2 < energy (fun i : Fin k => w^i.val)) :
    k ≤ (univ.filter (extra k w)).card := by
  let z := Complex.exp (2 * Real.pi * Complex.I / k)
  have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk.ne'
  have hs : hits k w ⊆ hits k z ∪ univ.filter (extra k w) := by
    intro t ht
    by_cases h : res k (relation t) = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,transfer_zero hk hz t h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2,h⟩)
  have ht := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hl := small_complex hk hz
  rw [normalized hk hw] at he
  have hg : 4*k < (hits k w).card := by
    have h : 4*(k:ℝ) < (hits k w).card := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k:ℝ) by positivity)
      linarith
    exact_mod_cast h
  omega

variable [Fact p.Prime] {w : ZMod p}

lemma witness_dvd (hk : 0 < k) (hw : IsPrimitiveRoot w k) (t : Triples k) :
    p^((primitiveRoots k (ZMod p)).filter (fun z => extra k z t)).card ∣ witness t := by
  by_cases h : res k (relation t) = 0
  · simp [extra,h]
  have hv : witness t = (res k (relation t)).natAbs :=
    max_eq_right (Int.natAbs_pos.mpr h)
  rw [hv]
  apply dvd_trans _ (many_dvd hk hw (relation t))
  apply pow_dvd_pow
  apply card_le_card
  intro z hz
  obtain ⟨hu,hh,_⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hu,(test_zero _ _).mpr hh⟩

theorem exceptional_dvd (hk : 0 < k) (hw : IsPrimitiveRoot w k)
    (he : 4*(k:ℝ)^2 < energy (fun i : Fin k => w^i.val)) :
    p^(k.totient*k) ∣ certificate k := by
  let S := primitiveRoots k (ZMod p)
  let c := fun t : Triples k => (S.filter (fun z => extra k z t)).card
  have hh : k.totient*k ≤ ∑ t : Triples k, c t := by
    calc
      k.totient*k = ∑ _z ∈ S, k := by
        rw [sum_const,nsmul_eq_mul,show S.card = k.totient from hw.card_primitiveRoots,Nat.cast_id]
      _ ≤ ∑ z ∈ S, (univ.filter (extra k z)).card := by
        apply sum_le_sum
        intro z hz
        have h := (mem_primitiveRoots hk).mp hz
        exact many_extras hk h (by rw [← energy_eq hk hw h];exact he)
      _ = ∑ t : Triples k, c t := by
        simp only [c,Finset.card_filter]
        exact sum_comm
  apply dvd_trans (pow_dvd_pow p hh)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun t _ => witness_dvd hk hw t

def Bad (k p : ℕ) : Prop :=
  ∃ w : ZMod p, IsPrimitiveRoot w k ∧ 4*(k:ℝ)^2 < energy (fun i : Fin k => w^i.val)

omit [Fact p.Prime] in
theorem bad_product (hk : 0 < k) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ Bad k p) :
    (∏ p ∈ P, p) ≤ 4^(k^2) := by
  apply product_bound hk P (fun p h => (hp p h).1)
  intro p h
  obtain ⟨hr,w,hw,he⟩ := hp p h
  let : Fact p.Prime := ⟨hr⟩
  exact exceptional_dvd hk hw he

end Cyclo.Transfer

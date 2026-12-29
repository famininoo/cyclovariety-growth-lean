import Cyclo.Energy
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Fintype.BigOperators

/-! Count the relations of a cyclic multiplicative subgroup by
normalizing the first summand to one. -/
noncomputable section
namespace Cyclo.Transfer
open Finset
open scoped Classical

private lemma rootPerm {K : Type} [Field K] {w : K} {k : ℕ}
    (hk : 0 < k) (hw : IsPrimitiveRoot w k) (v : Fin k → K)
    (hi : Function.Injective v) (hv : ∀ i, (v i)^k=1) :
    ∃ e : Equiv.Perm (Fin k), ∀ i, w^(e i).val=v i := by
  let : NeZero k := ⟨hk.ne'⟩
  have he (i : Fin k) : ∃ j : Fin k, w^j.val=v i := by
    obtain ⟨j,hj,h⟩ := hw.eq_pow_of_pow_eq_one (hv i)
    exact ⟨⟨j,hj⟩,h⟩
  choose f hf using he
  have hin : Function.Injective f := by
    intro a b h
    apply hi
    rw [← hf a,← hf b,h]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin),hf⟩

private lemma rootPow {K : Type} [Field K] {w : K} {k : ℕ}
    (hw : IsPrimitiveRoot w k) (i : Fin k) : (w^i.val)^k=1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]

theorem normalized_energy {K : Type} [Field K] {w : K} {k : ℕ}
    (hk : 0 < k) (hw : IsPrimitiveRoot w k) :
    energy (fun i : Fin k => w^i.val) = (k:ℝ) *
      (((Finset.univ : Finset (Fin k × Fin k × Fin k)).filter
        (fun t => 1 + w^t.1.val = w^t.2.1.val + w^t.2.2.val)).card:ℝ) := by
  let p (t : Fin k × Fin k × Fin k) := 1 + w^t.1.val = w^t.2.1.val + w^t.2.2.val
  have row (i : Fin k) :
      (∑ j : Fin k, ∑ a : Fin k, ∑ b : Fin k,
        if w^i.val + w^j.val = w^a.val + w^b.val then (1:ℝ) else 0) =
      ((univ.filter p).card : ℝ) := by
    have hn := pow_ne_zero i.val (hw.ne_zero hk.ne')
    have hi : Function.Injective (fun j : Fin k => w^i.val*w^j.val) := by
      intro j l h
      exact Fin.ext (hw.pow_inj j.isLt l.isLt (mul_left_cancel₀ hn h))
    obtain ⟨e,he⟩ := rootPerm hk hw _ hi (fun j => by
      rw [mul_pow,rootPow hw,rootPow hw,one_mul])
    symm
    rw [← Finset.sum_boole]
    simp only [Fintype.sum_prod_type,p]
    apply Fintype.sum_equiv e
    intro j
    apply Fintype.sum_equiv e
    intro a
    apply Fintype.sum_equiv e
    intro b
    rw [he,he,he,← mul_add,
      show w^i.val+w^i.val*w^j.val=w^i.val*(1+w^j.val) by rw [mul_add,mul_one],
      mul_right_inj' hn]
  unfold energy
  simp only [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,p]

theorem energy_eq {K : Type} [Field K] {w z : K} {k : ℕ}
    (hk : 0 < k) (hw : IsPrimitiveRoot w k) (hz : IsPrimitiveRoot z k) :
    energy (fun i : Fin k => w^i.val) = energy (fun i : Fin k => z^i.val) := by
  have hi : Function.Injective (fun i : Fin k => w^i.val) :=
    fun i j h => Fin.ext (hw.pow_inj i.isLt j.isLt h)
  obtain ⟨e,he⟩ := rootPerm hk hz _ hi (rootPow hw)
  unfold energy
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  apply Fintype.sum_equiv e
  intro a
  apply Fintype.sum_equiv e
  intro b
  simp only [he]

end Cyclo.Transfer

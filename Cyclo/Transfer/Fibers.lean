import Cyclo.Transfer.Orbit

/-!
# How often does each conjugate occur?

Fourier inversion recovers a multiplicative translate from all its
additive sums. Galois symmetry therefore detects the full coset.
-/

noncomputable section
namespace Cyclo.Transfer
open Finset ZMod
open scoped Classical ComplexConjugate

variable {p k : ℕ} [Fact p.Prime] {w : ZMod p}

lemma indicator_sum (a b : ZMod p) :
    (∑ t : ZMod p, sumMod k w (t*a) * conj (stdAddChar (t*b))) =
      ∑ i : Fin k, if a*w^i.val = b then (p:ℂ) else 0 := by
  unfold sumMod
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => finite_orthogonality _ _

lemma permute (hw : IsPrimitiveRoot w k) (hk : 0 < k)
    (a : ZMod p) (j : Fin k) :
    sumMod k w (a*w^j.val) = sumMod k w a := by
  let : NeZero k := ⟨hk.ne'⟩
  unfold sumMod
  apply Fintype.sum_equiv (Equiv.addLeft j)
  intro i
  change stdAddChar (a * w^j.val * w^i.val) =
    stdAddChar (a*w^((j.val+i.val)%k))
  rw [mul_assoc,← pow_add,← pow_eq_pow_mod _ hw.pow_eq_one]

theorem equals_iff (hw : IsPrimitiveRoot w k) (hk : 0 < k)
    (a b : ZMod p) :
    sumMod k w a = sumMod k w b ↔ ∃ i : Fin k, a*w^i.val = b := by
  constructor
  · intro h
    have he (t : ZMod p) : sumMod k w (t*a) = sumMod k w (t*b) := by
      by_cases ht : t=0
      · simp [ht]
      exact (equal_rotate k w a b (Units.mk0 t ht)).mpr h
    have eq : (∑ i : Fin k, if a*w^i.val = b then (p:ℂ) else 0) =
        ∑ i : Fin k, if b*w^i.val = b then (p:ℂ) else 0 := by
      rw [← indicator_sum,← indicator_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [he]
    by_contra! ha
    have hb : (univ.filter (fun i : Fin k => b*w^i.val = b)).Nonempty :=
      ⟨⟨0,hk⟩,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
    have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    simp only [ha,if_false,Finset.sum_const_zero] at eq
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at eq
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hb.card_pos.ne') hp) eq.symm
  rintro ⟨i,rfl⟩
  exact (permute hw hk a i).symm

def unitSum (k : ℕ) (w : ZMod p) (a : (ZMod p)ˣ) := sumMod k w a

lemma multiplicity (hw : IsPrimitiveRoot w k) (hk : 0 < k) (a : (ZMod p)ˣ) :
    (univ.filter (fun b : (ZMod p)ˣ => unitSum k w b = unitSum k w a)).card = k := by
  have hw' := hw.isUnit hk.ne'
  let f : Fin k → (ZMod p)ˣ := fun i => a * hw'.unit ^ i.val
  have hf (i : Fin k) : (f i:ZMod p) = (a:ZMod p) * w^i.val := by
    simp only [f,Units.val_mul,Units.val_pow_eq_pow_val,hw'.unit_spec]
  have hi : Function.Injective f := by
    intro i j e
    have h := congrArg Units.val e
    rw [hf,hf] at h
    exact Fin.ext (hw.pow_inj i.isLt j.isLt (mul_left_cancel₀ a.ne_zero h))
  have he : univ.filter (fun b : (ZMod p)ˣ => unitSum k w b = unitSum k w a) =
      univ.image f := by
    ext b
    simp only [mem_filter,mem_image,mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨i,hb⟩ := (equals_iff hw hk (a:ZMod p) (b:ZMod p)).mp h.symm
      exact ⟨i,Units.ext ((hf i).trans hb)⟩
    rintro ⟨i,rfl⟩
    rw [unitSum,unitSum,hf,permute hw hk]
  rw [he,Finset.card_image_of_injective _ hi,card_univ,Fintype.card_fin]

end Cyclo.Transfer

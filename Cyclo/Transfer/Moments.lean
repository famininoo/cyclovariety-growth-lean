import Cyclo.Energy
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Finite cyclic moments by additive orthogonality

The frequency zero is included. Its contribution to the r-th moment
is exactly k^r. The fourth-moment identity uses no injectivity assumption.
-/

noncomputable section
namespace Cyclo.Transfer
open ZMod Finset
open scoped ComplexConjugate

def sumMod {p : ℕ} [NeZero p] (k : ℕ) (w a : ZMod p) : ℂ :=
  ∑ i : Fin k, stdAddChar (a*w^i.val)

lemma sumMod_zero {p : ℕ} [NeZero p] (k : ℕ) (w : ZMod p) :
    sumMod k w 0 = (k:ℂ) := by
  simp [sumMod,AddChar.map_zero_eq_one]

lemma finite_orthogonality {p : ℕ} [NeZero p] (x y : ZMod p) :
    ∑ a : ZMod p, stdAddChar (a*x) * conj (stdAddChar (a*y)) =
      if x=y then (p:ℂ) else 0 := by
  simp only [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,← sub_eq_add_neg,
      ← mul_sub,AddChar.sum_mulShift _ (isPrimitive_stdAddChar p),sub_eq_zero,ZMod.card]
  split <;> simp

lemma finite_square {p : ℕ} [NeZero p] {I : Type} [Fintype I] (v : I → ZMod p) :
    (∑ a : ZMod p, ‖∑ i, stdAddChar (a*v i)‖^2) =
      (p:ℝ) * ∑ i, ∑ j, if v i = v j then (1:ℝ) else 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.sq_norm,← Complex.mul_conj,map_sum]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finite_orthogonality]
  by_cases h : v j = v i
  · rw [if_pos h,if_pos h.symm];simp
  rw [if_neg h,if_neg (Ne.symm h)];simp

theorem second_mod {p k : ℕ} [Fact p.Prime] {w : ZMod p} (hw : IsPrimitiveRoot w k) :
    (∑ a : ZMod p, ‖sumMod k w a‖^2) = (p:ℝ)*k := by
  have hi : Function.Injective (fun i : Fin k => w^i.val) :=
    fun i j e => Fin.ext (hw.pow_inj i.isLt j.isLt e)
  unfold sumMod
  rw [finite_square (fun i : Fin k => w^i.val)]
  simp [hi.eq_iff]

theorem fourth_mod {p k : ℕ} [Fact p.Prime] (w : ZMod p) :
    (∑ a : ZMod p, ‖sumMod k w a‖^4) =
      (p:ℝ)*energy (fun i : Fin k => w^i.val) := by
  let v (u : Fin k × Fin k) := w^u.1.val + w^u.2.val
  have he (a : ZMod p) : sumMod k w a ^ 2 = ∑ u, stdAddChar (a*v u) := by
    rw [sumMod,sq,Finset.sum_mul,Fintype.sum_prod_type]
    simp only [v,mul_add,AddChar.map_add_eq_mul,Finset.mul_sum]
  have hn (a : ZMod p) : ‖sumMod k w a‖^4 =
      ‖∑ u, stdAddChar (a*v u)‖^2 := by
    rw [← he,norm_pow,← pow_mul]
  simp_rw [hn]
  rw [finite_square]
  simp only [Fintype.sum_prod_type,v,energy]
  congr 1
  repeat' (apply Finset.sum_congr rfl;intro _ _)
  split_ifs <;> rfl

end Cyclo.Transfer

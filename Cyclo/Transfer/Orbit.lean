import Cyclo.Transfer.Moments
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-!
# The exact Galois orbit of a Gaussian period

Work inside the algebraic closure of the rationals in the complex numbers.
Every unit multiplier is realized by an automorphism on the generating
root of unity. Conversely, every conjugate is produced in this manner.
-/

noncomputable section
namespace Cyclo.Transfer
open ZMod Polynomial
open scoped Classical

abbrev A := algebraicClosure ℚ ℂ

local instance : Normal ℚ A :=
  @IsAlgClosure.normal ℚ (algebraicClosure ℚ ℂ) _ _ _ (algebraicClosure.isAlgClosure ℚ ℂ)

variable {p : ℕ} [NeZero p]

def root (a : ZMod p) : A := ⟨stdAddChar a,by
  apply IsIntegral.of_pow (NeZero.pos p)
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
    AddChar.map_zero_eq_one]
  exact isIntegral_one⟩

lemma root_val (a : ZMod p) : (root a:ℂ) = stdAddChar a := rfl

lemma root_mul (a b : ZMod p) : root (a*b) = root a ^ b.val := by
  apply Subtype.ext
  rw [root_val,IntermediateField.coe_pow,root_val,
    ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]

lemma primitive (u : (ZMod p)ˣ) : IsPrimitiveRoot (root (u:ZMod p)) p := by
  apply IsPrimitiveRoot.of_map_of_injective (f:=algebraMap A ℂ) _
    (algebraMap A ℂ).injective
  change IsPrimitiveRoot (stdAddChar (u:ZMod p)) p
  rw [stdAddChar_apply,toCircle_apply,mul_div_assoc]
  exact Complex.isPrimitiveRoot_exp_of_coprime _ _ (NeZero.ne p) (ZMod.val_coe_unit_coprime u)

lemma primitive_one (p : ℕ) [NeZero p] : IsPrimitiveRoot (root (1:ZMod p)) p :=
  primitive (1 : (ZMod p)ˣ)

def orbitSum (k : ℕ) (w a : ZMod p) : A :=
  ∑ i : Fin k, root (a*w^i.val)

lemma orbitSum_val (k : ℕ) (w a : ZMod p) :
    (orbitSum k w a:ℂ) = sumMod k w a := by
  simp only [orbitSum,IntermediateField.coe_sum,root_val,sumMod]

lemma action (k : ℕ) (w a : ZMod p) {u : (ZMod p)ˣ} {σ : A ≃ₐ[ℚ] A}
    (h : σ (root (1:ZMod p)) = root (u:ZMod p)) :
    σ (orbitSum k w a) = orbitSum k w ((u:ZMod p)*a) := by
  rw [orbitSum,map_sum,orbitSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (x : ZMod p) : root x = root (1:ZMod p)^x.val := by
    simpa only [one_mul] using root_mul 1 x
  rw [he,map_pow,h,mul_assoc,root_mul (u:ZMod p)]

lemma choose_action (u : (ZMod p)ˣ) :
    ∃ σ : A ≃ₐ[ℚ] A, σ (root (1:ZMod p)) = root (u:ZMod p) := by
  have e : IsConjRoot ℚ (root (u:ZMod p)) (root (1:ZMod p)) := by
    rw [isConjRoot_def,← cyclotomic_eq_minpoly_rat (primitive u) (NeZero.pos _),
      ← cyclotomic_eq_minpoly_rat (primitive_one p) (NeZero.pos _)]
  exact e.exists_algEquiv

lemma action_index (σ : A ≃ₐ[ℚ] A) :
    ∃ u : (ZMod p)ˣ, σ (root (1:ZMod p)) = root (u:ZMod p) := by
  have he : IsPrimitiveRoot (σ (root (1:ZMod p))) p :=
    (primitive_one p).map_of_injective σ.injective
  obtain ⟨i,hi,hc,h⟩ := (primitive_one p).isPrimitiveRoot_iff.mp he
  refine ⟨ZMod.unitOfCoprime i hc,?_⟩
  change σ _ = root (i:ZMod p)
  have e := root_mul (1:ZMod p) (i:ZMod p)
  rw [one_mul,ZMod.val_natCast_of_lt hi,h] at e
  exact e.symm

def gaussian (k : ℕ) (w : ZMod p) : ℂ := sumMod k w 1

lemma integral_gaussian (k : ℕ) (w : ZMod p) : IsIntegral ℚ (gaussian k w) := by
  rw [gaussian,← orbitSum_val]
  exact (orbitSum k w 1).property

theorem conjugate_iff (k : ℕ) (w : ZMod p) (z : ℂ) :
    IsConjRoot ℚ (gaussian k w) z ↔ ∃ u : (ZMod p)ˣ, sumMod k w u = z := by
  rw [gaussian,← orbitSum_val]
  constructor
  · intro h
    let y : A := ⟨z,IsConjRoot.isIntegral (orbitSum k w 1).property h⟩
    have hc : IsConjRoot ℚ (orbitSum k w 1) y :=
      (isConjRoot_algHom_iff A.val).mp h
    obtain ⟨σ,hσ⟩ := hc.symm.exists_algEquiv
    obtain ⟨u,hu⟩ := action_index (p:=p) σ
    rw [action k w 1 hu,mul_one] at hσ
    exact ⟨u,(orbitSum_val _ _ _).symm.trans (congrArg Subtype.val hσ)⟩
  rintro ⟨u,rfl⟩
  obtain ⟨σ,hσ⟩ := choose_action u
  have h := isConjRoot_of_algEquiv (orbitSum k w 1) σ
  rw [action k w 1 hσ,mul_one] at h
  rw [← orbitSum_val]
  exact (isConjRoot_algHom_iff A.val).mpr h

lemma equal_rotate (k : ℕ) (w a b : ZMod p) (u : (ZMod p)ˣ) :
    sumMod k w ((u:ZMod p)*a) = sumMod k w ((u:ZMod p)*b) ↔
    sumMod k w a = sumMod k w b := by
  obtain ⟨σ,hσ⟩ := choose_action u
  simp only [← orbitSum_val,Subtype.val_inj,← action k w a hσ,← action k w b hσ,σ.injective.eq_iff]

end Cyclo.Transfer

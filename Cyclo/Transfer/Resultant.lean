import Cyclo.Cyclotomic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
A cyclotomic resultant transfers a bounded polynomial identity from a
prime field to the complex numbers. In particular, the transfer applies
to every equality between two sums of two subgroup elements.
-/
noncomputable section
namespace Cyclo.Transfer
open Polynomial

variable {k p : ℕ}

def res (k : ℕ) (f : ℤ[X]) : ℤ :=
  resultant (cyclotomic k ℤ) f k.totient f.natDegree

lemma res_product {K : Type} [Field K] {z : K} (hz : IsPrimitiveRoot z k) (f : ℤ[X]) :
    (res k f : K) = ∏ u ∈ primitiveRoots k K, aeval u f := by
  have he : cyclotomic k K = cyclotomic' k K := cyclotomic_eq_prod_X_sub_primitiveRoots hz
  have hs : (cyclotomic k K).Splits := by rw [he];exact cyclotomic'_splits k
  change (algebraMap ℤ K) (resultant (cyclotomic k ℤ) f k.totient f.natDegree) = _
  rw [←resultant_map_map,map_cyclotomic,←natDegree_cyclotomic k K,
    resultant_eq_prod_eval _ _ _ natDegree_map_le hs,(cyclotomic.monic k K).leadingCoeff,
    one_pow,one_mul,he,roots_of_cyclotomic]
  simp only [eval_map_algebraMap]
  rfl

lemma res_bound (hk : 0 < k) {ζ : ℂ} (hz : IsPrimitiveRoot ζ k)
    (f : ℤ[X]) {M : ℕ} (hb : ∀ z : ℂ, IsPrimitiveRoot z k → ‖aeval z f‖ ≤ M) :
    (res k f).natAbs ≤ M^k.totient := by
  have h : ‖(res k f : ℂ)‖ ≤ (M:ℝ)^k.totient := by
    rw [res_product hz,norm_prod,←hz.card_primitiveRoots,←Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun u hu => hb _ ((mem_primitiveRoots hk).mp hu))
  rw [Complex.norm_intCast] at h
  have he : |res k f| ≤ ((M^k.totient:ℕ):ℤ) := by exact_mod_cast h
  rw [←Int.natCast_natAbs] at he
  exact_mod_cast he

lemma res_zero [Fact p.Prime] (hk : 0 < k) {w : ZMod p} (hw : IsPrimitiveRoot w k)
    {f : ℤ[X]} (h : aeval w f = 0) (hb : (res k f).natAbs < p) :
    res k f = 0 := by
  have hd : (p:ℤ) ∣ res k f := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [res_product hw]
    exact Finset.prod_eq_zero ((mem_primitiveRoots hk).mpr hw) h
  have he : p ∣ (res k f).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  by_contra hne
  exact hb.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) he)

theorem lift_polynomial [Fact p.Prime] (hk : 0 < k) {M : ℕ} (hp : M^k.totient < p)
    {w : ZMod p} (hw : IsPrimitiveRoot w k) {ζ : ℂ} (hz : IsPrimitiveRoot ζ k)
    {f : ℤ[X]} (hb : ∀ z : ℂ, IsPrimitiveRoot z k → ‖aeval z f‖ ≤ M)
    (h : aeval w f = 0) : aeval ζ f = 0 := by
  have he := res_zero hk hw h ((res_bound hk hz f hb).trans_lt hp)
  have hprod : (∏ u ∈ primitiveRoots k ℂ, aeval u f) = 0 := by
    rw [←res_product hz,he,Int.cast_zero]
  obtain ⟨u,hu,hf⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hprim := (mem_primitiveRoots hk).mp hu
  have hd := minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hk) hf
  rw [←cyclotomic_eq_minpoly hprim hk,cyclotomic_eq_minpoly hz hk] at hd
  obtain ⟨g,rfl⟩ := hd
  rw [map_mul,minpoly.aeval,zero_mul]

theorem chord_lift [Fact p.Prime] (hk : 0 < k) (hp : 4^k.totient < p)
    {w : ZMod p} (hw : IsPrimitiveRoot w k) {ζ : ℂ} (hz : IsPrimitiveRoot ζ k)
    (a b c d : Fin k) (h : w^a.val + w^b.val = w^c.val + w^d.val) :
    ζ^a.val + ζ^b.val = ζ^c.val + ζ^d.val := by
  let f : ℤ[X] := X^a.val + X^b.val - (X^c.val + X^d.val)
  have hb (z : ℂ) (hu : IsPrimitiveRoot z k) : ‖aeval z f‖ ≤ (↑(4:ℕ):ℝ) := by
    have hn := hu.norm'_eq_one hk.ne'
    unfold f
    rw [map_sub,map_add,map_add,map_pow,map_pow,map_pow,map_pow,aeval_X]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    norm_num [norm_pow,hn]
  have hz' : aeval w f = 0 := by simp [f,h]
  have he := lift_polynomial hk hp hw hz hb hz'
  simpa [f,sub_eq_zero] using he

end Cyclo.Transfer

import Cyclo.Transfer.Resultant
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
Each distinct common root mod p contributes a factor of p to the
integer resultant. Transform the initial rows of the Sylvester matrix
by the evaluation functionals and retain the other rows as coordinates.
The reduction of this transformation is block upper triangular with
a Vandermonde block and identity on the diagonal.
-/
noncomputable section
namespace Cyclo.Transfer
open Polynomial Matrix Finset

variable {n r p : ℕ}

/-- Integer representatives for r point evaluations, followed by coordinate rows. -/
def testing (n : ℕ) (z : Fin r → ZMod p) [NeZero p] : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if hi : i.val < r then (↑(z ⟨i.val,hi⟩).val : ℤ)^j.val else if i = j then 1 else 0

lemma beyond {i : Fin n} (hr : r ≤ n) :
    i ∉ Set.range (Fin.castLE hr) ↔ ¬ i.val < r := by
  constructor
  · intro h hi
    exact h ⟨⟨i.val,hi⟩,rfl⟩
  · rintro h ⟨j,rfl⟩
    exact h j.isLt

lemma cast_inj (hr : r ≤ n) : Function.Injective (Fin.castLE hr) :=
  fun _ _ he => Fin.ext (congrArg (fun t : Fin n => t.val) he)

theorem rows_dvd (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i : Fin r, ∀ j, (p:ℤ) ∣ A (Fin.castLE hr i) j) : (p:ℤ)^r ∣ A.det := by
  let d (i : Fin n) : ℤ := if i.val < r then (p:ℤ) else 1
  have hd : (p:ℤ)^r = ∏ i, d i := by
    have he := Fintype.prod_of_injective (Fin.castLE hr) (cast_inj hr)
      (fun _ => (p:ℤ)) d (fun i hi => if_neg ((beyond hr).mp hi))
        (fun i => (if_pos i.isLt).symm)
    simpa only [prod_const,card_univ,Fintype.card_fin] using he
  have he (i j : Fin n) : ∃ b : ℤ, A i j = d i * b := by
    by_cases hi : i.val < r
    · rw [show d i = p from if_pos hi]
      exact h ⟨i.val,hi⟩ j
    · exact ⟨A i j,by simp [d,hi]⟩
  choose B hB using he
  have eq : A = Matrix.of (fun i j => d i * Matrix.of B i j) := Matrix.ext hB
  rw [eq,det_mul_column d (Matrix.of B),←hd]
  exact dvd_mul_right _ _

variable [Fact p.Prime]

lemma testing_not_dvd (hr : r ≤ n) {z : Fin r → ZMod p} (hz : Function.Injective z) :
    ¬(p:ℤ) ∣ (testing n z).det := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  let V := (Int.castRingHom (ZMod p)).mapMatrix (testing n z)
  change ¬(Int.castRingHom (ZMod p)) (testing n z).det = 0
  rw [RingHom.map_det]
  change V.det ≠ 0
  intro h
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have heq (i : Fin n) : ∑ j, V i j * x j = 0 := congrFun he i
  have tail_zero (i : Fin n) (hi : ¬ i.val < r) : x i = 0 := by
    have ht := heq i
    rw [sum_eq_single i] at ht
    · simpa [V,testing,hi] using ht
    · intro j _ hji
      simp [V,testing,hi,hji.symm]
    · simp
  let y : Fin r → ZMod p := fun i => x (Fin.castLE hr i)
  have hy : vandermonde z *ᵥ y = 0 := by
    funext i
    refine Eq.trans ?_ (heq (Fin.castLE hr i))
    apply Fintype.sum_of_injective (Fin.castLE hr) (cast_inj hr)
    · intro j hj
      rw [tail_zero j ((beyond hr).mp hj),mul_zero]
    · intro j
      simp [V,testing,i.isLt,y,vandermonde_apply]
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero (det_vandermonde_ne_zero_iff.mpr hz) hy
  apply hx
  funext i
  by_cases hi : i.val < r
  · exact congrFun hzero ⟨i.val,hi⟩
  · exact tail_zero i hi

lemma column_eval (f : ℤ[X]) {j m : ℕ} (hf : f.natDegree ≤ m) (hj : j + m < n)
    (w : ZMod p) :
    (∑ t : Fin n, w^t.val * ((if t.val ∈ Set.Icc j (j+m) then f.coeff (t.val-j)
      else 0:ℤ) : ZMod p)) = aeval w f * w^j := by
  let g := f * X^j
  have hg : g.natDegree < n := by
    have hd := natDegree_mul_le (p:=f) (q:=(X^j:ℤ[X]))
    rw [natDegree_X_pow] at hd
    unfold g
    omega
  have he (t : ℕ) : (if t ∈ Set.Icc j (j+m) then f.coeff (t-j) else 0:ℤ) = g.coeff t := by
    rw [show g = f * X^j from rfl,coeff_mul_X_pow']
    simp only [Set.mem_Icc]
    split_ifs with h h'
    · rfl
    · exact False.elim (h' h.1)
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · rfl
  have e := congrArg (aeval w) (g.as_sum_range_C_mul_X_pow' hg)
  rw [map_sum] at e
  have eg : aeval w g = aeval w f * w^j := by rw [show g = f * X^j from rfl,map_mul,map_pow,aeval_X]
  rw [←eg,e]
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro t _
  rw [he,map_mul,aeval_C,map_pow,aeval_X,algebraMap_int_eq,Int.coe_castRingHom,mul_comm]

lemma transformed_dvd {z : Fin r → ZMod p} {m n : ℕ} (hr : r ≤ m+n)
    {f g : ℤ[X]} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hzf : ∀ i, aeval (z i) f = 0) (hzg : ∀ i, aeval (z i) g = 0)
    (i : Fin r) (j : Fin (m+n)) :
    (p:ℤ) ∣ (testing (m+n) z * sylvester f g m n) (Fin.castLE hr i) j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Matrix.mul_apply,Int.cast_sum]
  have ht (t : Fin (m+n)) :
      ((testing (m+n) z (Fin.castLE hr i) t:ℤ) : ZMod p) = z i ^ t.val := by
    simp [testing,i.isLt]
  simp only [Int.cast_mul,ht]
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
    rw [column_eval g hg (by omega),hzg,zero_mul]
  | right j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
    rw [column_eval f hf (by omega),hzf,zero_mul]

theorem common_root_power {m n : ℕ} {f g : ℤ[X]} {z : Fin r → ZMod p}
    (hr : r ≤ m+n) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hz : Function.Injective z) (hzf : ∀ i, aeval (z i) f = 0)
    (hzg : ∀ i, aeval (z i) g = 0) :
    p^r ∣ (resultant f g m n).natAbs := by
  have hd := rows_dvd hr _ (transformed_dvd hr hf hg hzf hzg)
  rw [Matrix.det_mul] at hd
  have hn : ¬ p ∣ (testing (m+n) z).det.natAbs := by
    intro hh
    apply testing_not_dvd hr hz
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hh)
  have hc := ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hn).pow_left r
  apply hc.dvd_of_dvd_mul_left
  have ht := Int.natAbs_dvd_natAbs.mpr hd
  simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,resultant] using ht

theorem many_dvd {k : ℕ} (hk : 0 < k) {w : ZMod p} (hw : IsPrimitiveRoot w k) (f : ℤ[X]) :
    p^((primitiveRoots k (ZMod p)).filter fun z => aeval z f = 0).card ∣ (res k f).natAbs := by
  let S := (primitiveRoots k (ZMod p)).filter fun z => aeval z f = 0
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let z : Fin S.card → ZMod p := fun i => (e i).val
  have hr : S.card ≤ k.totient + f.natDegree :=
    ((card_filter_le _ _).trans_eq hw.card_primitiveRoots).trans (Nat.le_add_right _ _)
  apply common_root_power (z:=z) hr (natDegree_cyclotomic k ℤ).le le_rfl
  · exact fun _ _ h => e.injective (Subtype.ext h)
  · intro i
    have hp := (mem_primitiveRoots hk).mp (mem_filter.mp (e i).property).1
    rw [aeval_def,←eval_map,map_cyclotomic]
    exact hp.isRoot_cyclotomic hk
  · exact fun i => (mem_filter.mp (e i).property).2

end Cyclo.Transfer

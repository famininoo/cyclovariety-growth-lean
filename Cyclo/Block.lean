import Cyclo.BlockHaar
import Cyclo.BlockField
import Mathlib.Logic.Equiv.Fin.Basic

/-!
Split the kth roots into r+1 cosets of the mth roots. In the first r
cosets, a translation on the torus can be applied to one block while
leaving all the others fixed. The power-basis coordinates themselves
need not be separated by residue class.
-/
noncomputable section
namespace Cyclo
open MeasureTheory
namespace Blocks

variable {k r m d : ℕ} {z : ℂ}

def index (hk : k = (r+1)*m) : Fin m × Fin (r+1) ≃ Fin k :=
  finProdFinEquiv.trans (finCongr ((Nat.mul_comm _ _).trans hk.symm))

def row (hk : k = (r+1)*m) (i : Fin (r+1)) (j : Fin m) := vector k (index hk (j,i))

lemma row_circular (hk : k = (r+1)*m) (hm : 0 < m) (i : Fin (r+1)) :
    Circular (row hk i) := by
  obtain ⟨f,hf,hn⟩ := circular (show 0 < k by rw [hk];positivity)
  refine ⟨f,fun j l he => ?_,fun j => hn _⟩
  exact congrArg Prod.fst ((index hk).injective (hf he))

lemma row_nonzero (hk : k = (r+1)*m) (hm : 0 < m) (i : Fin (r+1)) (j : Fin m) :
    row hk i j ≠ 0 := by
  obtain ⟨f,_,hn⟩ := row_circular hk hm i
  intro h
  have e := hn j
  rw [h,map_zero,norm_zero] at e
  exact zero_ne_one e

lemma split_sum (hk : k = (r+1)*m) (x : Torus k.totient) :
    sumAt (vector k) x =
      (∑ i : Fin r, sumAt (row hk i.castSucc) x) + sumAt (row hk (Fin.last r)) x := by
  have h := Equiv.sum_comp (index hk) (fun i => chi (vector k i) x)
  rw [sumAt,←h,Fintype.sum_prod_type,Finset.sum_comm,Fin.sum_univ_castSucc]
  rfl

set_option maxHeartbeats 800000 in
lemma realize (hk : 0 < k) (hz : IsPrimitiveRoot z k) (y : Torus k.totient) :
    ∃ g : ℂ →+ UnitAddCircle, ∀ j : Fin k.totient, g (z^j.val) = y j := by
  have hpre (t : UnitAddCircle) : ∃ a : ℝ, (a:UnitAddCircle) = t := by
    induction t using QuotientAddGroup.induction_on
    rename_i a
    exact ⟨a,rfl⟩
  choose y' hy using fun j => hpre (y j)
  obtain ⟨L,hL⟩ := assign (basic_independent hk hz) y'
  let f : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  refine ⟨f.comp L.toAddMonoidHom,fun j => ?_⟩
  change f (L (z^j.val)) = y j
  rw [hL]
  exact hy j

lemma mask_eq (g : ℂ →+ UnitAddCircle) (v : Vec d) (z : ℂ) :
    g (label d z v) = ∑ i, v i • g (z^i.val) := by
  have eq : label d z v = ∑ i, v i • z^i.val := by simp [label,zsmul_eq_mul]
  rw [eq,map_sum]
  exact Finset.sum_congr rfl (fun i _ => map_zsmul g _ _)

lemma translate (hk : k = (r+1)*m) (hm : 0 < m)
    (hd : r*m.totient ≤ k.totient) (i : Fin r) (y : Torus k.totient) :
    ∃ a : Torus k.totient, ∀ j : Fin r, ∀ x : Torus k.totient,
      sumAt (row hk j.castSucc) (x+a) =
        if j = i then sumAt (row hk j.castSucc) (x+y) else sumAt (row hk j.castSucc) x := by
  have hp : 0 < k := by rw [hk];positivity
  let z := Complex.exp (2 * Real.pi * Complex.I / k)
  have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hp.ne'
  obtain ⟨g,hg⟩ := realize hp hz y
  obtain ⟨F,hF⟩ := select hk hm hd hz i
  let a : Torus k.totient := fun l => g (F (z^l.val))
  have hs (j : Fin r) (l : Fin m) :
      (∑ t, row hk j.castSucc l t • a t) =
        if j = i then ∑ t, row hk j.castSucc l t • y t else 0 := by
    have h₁ := mask_eq (g.comp F) (row hk j.castSucc l) z
    have h₂ := mask_eq g (row hk j.castSucc l) z
    have h₃ : label k.totient z (row hk j.castSucc l) = z^(j.val + (r+1)*l.val) :=
      power hp hz (index hk (l,j.castSucc))
    rw [h₃,AddMonoidHom.comp_apply,hF] at h₁
    rw [h₃] at h₂
    simp_rw [hg] at h₂
    change (∑ t, row hk j.castSucc l t • g (F (z^t.val))) = _
    simp only [AddMonoidHom.comp_apply] at h₁
    rw [←h₁]
    split
    · exact h₂
    · exact map_zero g
  refine ⟨a,fun j x => ?_⟩
  by_cases he : j = i
  · rw [if_pos he]
    unfold sumAt
    apply Finset.sum_congr rfl
    intro l _
    simp only [chi,Pi.add_apply,smul_add,Finset.sum_add_distrib,hs,if_pos he]
  · rw [if_neg he]
    unfold sumAt
    apply Finset.sum_congr rfl
    intro l _
    simp only [chi,Pi.add_apply,smul_add,Finset.sum_add_distrib,hs,if_neg he,add_zero]

end Blocks

open Blocks

theorem decompose {k r m : ℕ} (hk : k = (r+1)*m) (hm : 0 < m)
    (hd : r*m.totient ≤ k.totient) :
    ∃ (v : Fin r → Fin m → Vec k.totient) (w : Fin m → Vec k.totient),
      (∀ i, Circular (v i)) ∧ (∀ i j, v i j ≠ 0) ∧ Circular w ∧
      (∀ x, sumAt (vector k) x = (∑ i, sumAt (v i) x) + sumAt w x) ∧
      ∀ f : Fin r → ℂ → ℂ, (∀ i, Continuous (f i)) →
        (∫ x, ∏ i, f i (sumAt (v i) x)) = ∏ i, ∫ x, f i (sumAt (v i) x) :=
  ⟨fun i => row hk i.castSucc,row hk (Fin.last r),fun _ => row_circular hk hm _,
    fun _ => row_nonzero hk hm _,row_circular hk hm _,split_sum hk,
    factor_averages _ (translate hk hm hd)⟩

end Cyclo

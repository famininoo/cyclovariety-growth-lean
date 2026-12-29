import Cyclo.Wave
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The exponent vectors of the cyclovariety

We use the integral power basis: row i consists of the coefficients of
the remainder of X^i upon division by the kth cyclotomic polynomial.
-/
noncomputable section
namespace Cyclo
open Polynomial

def vector (k : ℕ) (i : Fin k) : Vec (Nat.totient k) :=
  fun j => ((X^(i.val) : ℤ[X]) %ₘ cyclotomic k ℤ).coeff j.val

def label (d : ℕ) (z : ℂ) : Vec d →+ ℂ where
  toFun a := ∑ j, (a j:ℂ)*z^j.val
  map_zero' := by simp
  map_add' := by intro a b;simp [add_mul,Finset.sum_add_distrib]

theorem power {k : ℕ} (hk : 0 < k) {z : ℂ} (h : IsPrimitiveRoot z k) (i : Fin k) :
    label (Nat.totient k) z (vector k i) = z^i.val := by
  let p := (X^i.val : ℤ[X]) %ₘ cyclotomic k ℤ
  have hr : aeval z (cyclotomic k ℤ) = 0 := by
    rw [aeval_def,← eval_map,map_cyclotomic]
    exact h.isRoot_cyclotomic hk
  have hne : cyclotomic k ℤ ≠ 1 := by intro e;rw [e,map_one] at hr;exact one_ne_zero hr
  have hd : p.natDegree < Nat.totient k := by
    rw [← natDegree_cyclotomic k ℤ]
    exact natDegree_modByMonic_lt _ (cyclotomic.monic k ℤ) hne
  have hp : aeval z p = z^i.val := by
    unfold p
    rw [aeval_modByMonic_eq_self_of_root hr,map_pow,aeval_X]
  have e := congrArg (aeval z) (p.as_sum_range_C_mul_X_pow' hd)
  rw [hp,map_sum] at e
  simp only [map_mul,aeval_C,map_pow,aeval_X,algebraMap_int_eq] at e
  change (∑ j : Fin (Nat.totient k), (p.coeff j.val:ℂ) * z^j.val) = _
  exact (Fin.sum_univ_eq_sum_range (fun j => (p.coeff j:ℂ) * z^j) (Nat.totient k)).trans e.symm

theorem labels {k d : ℕ} {v : Fin k → Vec d} (hk : 0 < k)
    {z : ℂ} (h : IsPrimitiveRoot z k) (f : Vec d →+ ℂ)
    (he : ∀ i, f (v i) = z^i.val) : Circular v := by
  refine ⟨f,?_,?_⟩
  · intro i j hij
    change f (v i) = f (v j) at hij
    rw [he,he] at hij
    exact Fin.ext (h.pow_inj i.isLt j.isLt hij)
  · intro i
    have hn : ‖z‖ = 1 := h.norm'_eq_one hk.ne'
    rw [he,norm_pow,hn,one_pow]

theorem circular {k : ℕ} (hk : 0 < k) : Circular (vector k) := by
  have he := Complex.isPrimitiveRoot_exp k hk.ne'
  exact labels hk he _ (power hk he)

def cycloMeasure (k : ℕ) : ℝ := measure (vector k)

end Cyclo

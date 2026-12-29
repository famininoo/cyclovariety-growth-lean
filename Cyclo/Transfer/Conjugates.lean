import Cyclo.Transfer.Fibers
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Data.Nat.Totient

/-!
# The Mahler measure of a Gaussian period, including multiplicities

The complex roots are exactly the unit samples, with each root
represented by k samples. This identifies the finite-field average
with the logarithmic Mahler measure per conjugate.
-/

noncomputable section
namespace Cyclo.Transfer
open Finset Polynomial ZMod
open scoped Classical

variable {p k n : ℕ} [Fact p.Prime] {w : ZMod p}

def minimal (k : ℕ) (w : ZMod p) : Polynomial ℂ :=
  (minpoly ℚ (gaussian k w)).map (algebraMap ℚ ℂ)

def conjugates (k : ℕ) (w : ZMod p) : Finset ℂ :=
  (minimal k w).roots.toFinset

theorem mem_conjugates (k : ℕ) (w : ZMod p) (z : ℂ) :
    z ∈ conjugates k w ↔ ∃ a : (ZMod p)ˣ, unitSum k w a = z := by
  rw [conjugates,Multiset.mem_toFinset]
  exact (isConjRoot_iff_mem_minpoly_aroots (integral_gaussian k w)).symm.trans
    (conjugate_iff k w z)

lemma roots_eq (k : ℕ) (w : ZMod p) : (conjugates k w).val = (minimal k w).roots := by
  have hs : (minpoly ℚ (gaussian k w)).Separable :=
    (minpoly.irreducible (integral_gaussian k w)).separable
  rw [conjugates,Multiset.toFinset_val]
  exact (nodup_roots hs.map).dedup

lemma fiber_card (hw : IsPrimitiveRoot w k) (hk : 0 < k)
    {z : ℂ} (hz : z ∈ conjugates k w) :
    (univ.filter (fun a : (ZMod p)ˣ => unitSum k w a = z)).card = k := by
  obtain ⟨a,rfl⟩ := (mem_conjugates k w z).mp hz
  exact multiplicity hw hk a

lemma lands (k : ℕ) (w : ZMod p) (a : (ZMod p)ˣ) :
    unitSum k w a ∈ conjugates k w :=
  (mem_conjugates k w _).mpr ⟨a,rfl⟩

lemma card_conjugates (k : ℕ) (w : ZMod p) :
    (conjugates k w).card = (minpoly ℚ (gaussian k w)).natDegree := by
  rw [Finset.card_def,roots_eq]
  exact IsAlgClosed.card_aroots_eq_natDegree

theorem degree_times (hw : IsPrimitiveRoot w k) (hk : 0 < k) :
    (minpoly ℚ (gaussian k w)).natDegree * k = p-1 := by
  have he := Finset.card_eq_sum_card_fiberwise (s:=univ) (t:=conjugates k w) (f:=unitSum k w)
    (fun a _ => lands k w a)
  rw [card_univ,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)] at he
  rw [he,← card_conjugates,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ hz => (fiber_card hw hk hz).symm

theorem gaussian_degree (hw : IsPrimitiveRoot w k) (hk : 0 < k)
    (hp : p = k*n+1) : (minpoly ℚ (gaussian k w)).natDegree = n := by
  apply Nat.eq_of_mul_eq_mul_right hk
  rw [degree_times hw hk,hp,Nat.add_sub_cancel,mul_comm]

theorem samples_eq_roots (hw : IsPrimitiveRoot w k) (hk : 0 < k) (f : ℂ → ℝ) :
    (∑ a : (ZMod p)ˣ, f (sumMod k w a)) =
      (k:ℝ) * ((minimal k w).roots.map f).sum := by
  change (∑ a : (ZMod p)ˣ, f (unitSum k w a)) = _
  have hs : ((minimal k w).roots.map f).sum = ∑ z ∈ conjugates k w, f z := by
    rw [← roots_eq]
    rfl
  rw [← Finset.sum_fiberwise_of_maps_to' (s:=univ) (t:=conjugates k w)
      (g:=unitSum k w) (fun a _ => lands k w a) f,hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.sum_const,fiber_card hw hk hz,nsmul_eq_mul]

lemma units_eq_nonzero (f : ZMod p → ℝ) :
    (∑ a : (ZMod p)ˣ, f a) = ∑ a ∈ univ.erase (0:ZMod p), f a := by
  refine Finset.sum_bij (fun a _ => (a:ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a _
    exact mem_erase.mpr ⟨a.ne_zero,mem_univ _⟩
  · intro a _ b _ h
    exact Units.ext h
  · intro b hb
    exact ⟨Units.mk0 b (mem_erase.mp hb).1,mem_univ _,rfl⟩

theorem log_sum_mod (hw : IsPrimitiveRoot w k) (hk : 0 < k) :
    (∑ a ∈ univ.erase (0:ZMod p), Real.log (max 1 ‖sumMod k w a‖)) =
      (k:ℝ) * (minimal k w).logMahlerMeasure := by
  have hm : (minimal k w).Monic := (minpoly.monic (integral_gaussian k w)).map _
  rw [← units_eq_nonzero (fun a => Real.log (max 1 ‖sumMod k w a‖)),
    samples_eq_roots hw hk (fun z => Real.log (max 1 ‖z‖)),
    Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,
    hm.leadingCoeff,norm_one,Real.log_one,zero_add]
  simp only [Real.posLog_eq_log_max_one (norm_nonneg _)]

theorem log_average_mod (hw : IsPrimitiveRoot w k) (hk : 0 < k) (hp : p = k*n+1) :
    (∑ a ∈ univ.erase (0:ZMod p), Real.log (max 1 ‖sumMod k w a‖)) / (p-1:ℝ) =
      (minimal k w).logMahlerMeasure / n := by
  rw [log_sum_mod hw hk,show (p:ℝ)-1 = (k:ℝ)*n by rw [hp];push_cast;ring,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')]

theorem log_all_mod (hw : IsPrimitiveRoot w k) (hk : 0 < k) :
    (∑ a : ZMod p, Real.log (max 1 ‖sumMod k w a‖)) =
      Real.log k + (k:ℝ) * (minimal k w).logMahlerMeasure := by
  rw [← Finset.add_sum_erase _ _ (mem_univ (0:ZMod p)),log_sum_mod hw hk,
      sumMod_zero,Complex.norm_natCast,max_eq_right (by exact_mod_cast hk : (1:ℝ) ≤ k)]

end Cyclo.Transfer

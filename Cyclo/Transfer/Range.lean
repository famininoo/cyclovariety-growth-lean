import Cyclo.Transfer.Exceptional
import Cyclo.Transfer.Integer
import Mathlib.FieldTheory.Finite.Basic

/-!
# The finite Gaussian-period comparison for a range of multipliers

The same exceptional set works for every admissible multiplier, including
the least one. The exceptional count concerns integers n, not a conditional
proportion among n having a small multiplier.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace Cyclo.Transfer

variable {k p n X Y K : ℕ} [Fact p.Prime]

theorem exists_generator (hn : 0 < n) (hp : p = k*n+1) :
    ∃ w : ZMod p, IsPrimitiveRoot w k := by
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : p.Prime),show p - 1 = k*n by omega] at hg
  have h : IsPrimitiveRoot g (k*n) := IsPrimitiveRoot.iff_orderOf.mpr hg
  have ht := h.pow_of_dvd hn.ne' (dvd_mul_left _ _)
  rw [Nat.mul_div_cancel _ hn] at ht
  exact ⟨_,IsPrimitiveRoot.coe_units_iff.mpr ht⟩

def normalizedMeasure (k : ℕ) (w : ZMod p) (n : ℕ) : ℝ :=
  ((minpoly ℤ (gaussian k w)).map (algebraMap ℤ ℂ)).logMahlerMeasure / n

theorem average_eq (hk : 0 < k) (hp : p = k*n+1) {w : ZMod p}
    (hw : IsPrimitiveRoot w k) : average k w = normalizedMeasure k w n := by
  rw [average,meanAway,ZMod.card]
  unfold normalizedMeasure
  convert (integer_average hw hk hp).2.2 using 1
  congr 2
  ext i
  simp

theorem direct (hk : 2 ≤ k) (hp : p = k*n+1) (h0 : 576 ≤ p) (hl : 4^k.totient < p)
    {w : ZMod p} (hw : IsPrimitiveRoot w k) :
    cycloMeasure k / 576 ≤ normalizedMeasure k w n ∧
      normalizedMeasure k w n ≤ 192 * cycloMeasure k := by
  rw [← average_eq (by omega) hp hw]
  exact comparison hk h0 hl hw

theorem estimate (hk : 2 ≤ k) (hp : p = k*n+1) (h0 : 576 ≤ p)
    {w : ZMod p} (hw : IsPrimitiveRoot w k)
    (he : energy (fun i : Fin k => w^i.val) ≤ 4*(k:ℝ)^2) :
    (Real.log k / 576 ≤ normalizedMeasure k w n ∧ normalizedMeasure k w n ≤ Real.log k) ∧
    (cycloMeasure k / 576 ≤ normalizedMeasure k w n ∧ normalizedMeasure k w n ≤
      192 * cycloMeasure k) := by
  rw [← average_eq (by omega) hp hw]
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hh := away (ZMod.card p) h0 (fun a => ‖sumMod k w a‖) (fun _ => norm_nonneg _)
    h2 (norm_ceiling _ _) (second_mod hw)
    ((fourth_mod w).trans_le (mul_le_mul_of_nonneg_left he (by positivity)))
  change Real.log k / 576 ≤ average k w ∧ average k w ≤ Real.log k at hh
  refine ⟨hh,?_⟩
  obtain ⟨h₁,h₂⟩ := cyclovariety_growth k hk
  have hlog := Real.log_le_log (by positivity : 0 < (k:ℝ)+1)
    (show (k:ℝ)+1 ≤ k^2 by nlinarith)
  rw [Real.log_pow,Nat.cast_ofNat] at hlog
  constructor <;> linarith [hh.1,hh.2]

theorem simultaneous_comparison (hx : 576 ≤ X) (hn : n ∈ Ioc X Y)
    (h : n ∉ exceptions X Y K) (hk : 2 ≤ k) (hle : k ≤ K) (hp : p = k*n+1) :
    (∃ w : ZMod p, IsPrimitiveRoot w k) ∧
    ∀ w : ZMod p, IsPrimitiveRoot w k →
      (minpoly ℤ (gaussian k w)).natDegree = n ∧
      (Real.log k / 576 ≤ normalizedMeasure k w n ∧ normalizedMeasure k w n ≤ Real.log k) ∧
      (cycloMeasure k / 576 ≤ normalizedMeasure k w n ∧
        normalizedMeasure k w n ≤ 192 * cycloMeasure k) := by
  have e := (mem_Ioc.mp hn).1
  have h0 : 576 ≤ p := by have := Nat.le_mul_of_pos_left n (show 0 < k by omega);omega
  refine ⟨exists_generator (by omega) hp,fun w hw =>
    ⟨(integer_average hw (by omega) hp).2.1,estimate hk hp h0 hw ?_⟩⟩
  exact outside hn h (by omega) hle hp hw

end Cyclo.Transfer

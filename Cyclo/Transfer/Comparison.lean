import Cyclo.Transfer.Estimate
import Cyclo.Transfer.Moments
import Cyclo.Transfer.Resultant

/-!
# Comparing Gaussian periods and the continuous walk

The estimate is deterministic and uniform for all subgroups of size k
under an explicit conductor condition. There is no primality distribution
assumption.
-/
noncomputable section
open Finset
open scoped Classical
namespace Cyclo.Transfer

variable {k p : ℕ} [Fact p.Prime] {w : ZMod p}

def average (k : ℕ) (w : ZMod p) := meanAway (fun a => ‖sumMod k w a‖)

theorem finite_energy (hk : 0 < k) (hp : 4^k.totient < p) (hw : IsPrimitiveRoot w k) :
    energy (fun i : Fin k => w^i.val) ≤ 3*(k:ℝ)^2 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / k)
  have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk.ne'
  have h : Circular (fun i : Fin k => z^i.val) := by
    refine ⟨AddMonoidHom.id ℂ,fun i j e => Fin.ext (hz.pow_inj i.isLt j.isLt e),?_⟩
    intro i
    change ‖z^i.val‖=1
    rw [norm_pow,hz.norm'_eq_one hk.ne',one_pow]
  exact (energy_le (w:=fun i : Fin k => z^i.val) (chord_lift hk hp hw hz)).trans
    (energy_bound h)

lemma norm_ceiling (k : ℕ) (w a : ZMod p) : ‖sumMod k w a‖ ≤ (k:ℝ) := by
  unfold sumMod
  apply (norm_sum_le _ _).trans
  have e (x : ZMod p) : ‖ZMod.stdAddChar x‖ = 1 := Circle.norm_coe _
  simp [e]

theorem finite_bounds (hk : 2 ≤ k) (h0 : 576 ≤ p) (hp : 4^k.totient < p)
    (hw : IsPrimitiveRoot w k) :
    Real.log k / 576 ≤ average k w ∧ average k w ≤ Real.log k := by
  refine away (ZMod.card p) h0 (fun a => ‖sumMod k w a‖) (fun _ => norm_nonneg _)
    (by exact_mod_cast hk : (2:ℝ) ≤ k) (norm_ceiling _ _) (second_mod hw) ?_
  rw [fourth_mod]
  exact mul_le_mul_of_nonneg_left ((finite_energy (by omega) hp hw).trans (by nlinarith [sq_nonneg (k:ℝ)])) (by positivity)

theorem comparison (hk : 2 ≤ k) (h0 : 576 ≤ p) (hp : 4^k.totient < p)
    (hw : IsPrimitiveRoot w k) :
    cycloMeasure k / 576 ≤ average k w ∧ average k w ≤ 192 * cycloMeasure k := by
  obtain ⟨hl,hu⟩ := finite_bounds hk h0 hp hw
  obtain ⟨h₁,h₂⟩ := cyclovariety_growth k hk
  have ha : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hlog := Real.log_le_log (by positivity : 0 < (k:ℝ)+1)
    (show (k:ℝ)+1 ≤ k^2 by nlinarith)
  rw [Real.log_pow,Nat.cast_ofNat] at hlog
  constructor <;> linarith

end Cyclo.Transfer

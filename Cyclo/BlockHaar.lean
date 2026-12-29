import Cyclo.Wave
import Mathlib.MeasureTheory.Integral.Prod

/-!
Separate the average of a product by translations. Existence of the
translating point for each y suffices. No measurable choice is involved.
-/
noncomputable section
namespace Cyclo
open MeasureTheory MeasureTheory.Measure
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

variable {d r m : ℕ}

lemma factor_by_shift (F G : Torus d → ℂ) (hf : Continuous F) (hg : Continuous G)
    (ht : ∀ y, ∃ a, ∀ x, F (x+a) * G (x+a) = F (x+y) * G x) :
    (∫ x, F x * G x) = (∫ x, F x) * ∫ x, G x := by
  let P (y x : Torus d) := F (x+y) * G x
  have hp : Continuous (Function.uncurry P) :=
    (hf.comp (continuous_snd.add continuous_fst)).mul (hg.comp continuous_snd)
  have hi : Integrable (Function.uncurry P)
      ((volume : Measure (Torus d)).prod (volume : Measure (Torus d))) :=
    hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (y) : (∫ x, P y x) = ∫ x, F x * G x := by
    obtain ⟨a,ha⟩ := ht y
    unfold P
    simp_rw [←ha]
    exact integral_add_right_eq_self (fun x => F x * G x) a
  have he' (x) : (∫ y, P y x) = (∫ y, F y) * G x := by
    unfold P
    rw [integral_mul_const,integral_add_left_eq_self F x]
  have hh := integral_integral_swap (f:=P) hi
  simp_rw [he,he'] at hh
  simpa [integral_const_mul] using hh

lemma factor_averages (v : Fin r → Fin m → Vec d)
    (ht : ∀ i : Fin r, ∀ y : Torus d, ∃ a : Torus d, ∀ j : Fin r, ∀ x : Torus d,
      sumAt (v j) (x+a) = if j = i then sumAt (v j) (x+y) else sumAt (v j) x)
    (f : Fin r → ℂ → ℂ) (hf : ∀ i, Continuous (f i)) :
    (∫ x, ∏ i, f i (sumAt (v i) x)) = ∏ i, ∫ x, f i (sumAt (v i) x) := by
  suffices ∀ s : Finset (Fin r), (∫ x, ∏ i ∈ s, f i (sumAt (v i) x)) =
      ∏ i ∈ s, ∫ x, f i (sumAt (v i) x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    rw [←ih]
    apply factor_by_shift _ _ ((hf i).comp (sumAt_cont _))
    · exact continuous_finsetProd _ (fun j _ => (hf j).comp (sumAt_cont _))
    · intro y
      obtain ⟨a,ha⟩ := ht i y
      refine ⟨a,fun x => ?_⟩
      simp only [Function.comp_apply]
      rw [ha i x,if_pos rfl]
      congr 1
      refine Finset.prod_congr rfl (fun j hj => ?_)
      rw [ha j x,if_neg (show j ≠ i from fun h => hi (h ▸ hj))]

end Cyclo

import Cyclo.Block
import Cyclo.Moments
import Mathlib.Data.Fin.Rev
import Mathlib.Topology.Order.IntermediateValue

/-!
# A real interval in the image of the cyclotomic walk

Use the additive reflection z ↦ ζ^(k-1) conj(z) to reflect the ordered
regular polygon. The differences of reflected frequencies come in
opposite pairs and at most one vanishes. The real walk on this subtorus
has mean at most one, second moment at least k, and maximum k.
-/
noncomputable section
namespace Cyclo.Intersection
open MeasureTheory Finset
open scoped Classical ComplexConjugate
variable {d k : ℕ}

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

def diffs (v : Fin k → Vec d) (i : Fin k) := v i - v i.rev

lemma real_sum (v : Fin k → Vec d) (x : Torus d) :
    ((sumAt (diffs v) x).re : ℂ) = sumAt (diffs v) x := by
  have e : conj (sumAt (diffs v) x) = sumAt (diffs v) x := by
    unfold sumAt
    rw [map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp Fin.revPerm (fun i => chi (diffs v i) x))
    apply sum_congr rfl
    intro i _
    change conj (chi (v i - v i.rev) x) = chi (v i.rev - v i.rev.rev) x
    rw [Fin.rev_rev,chi_sub,chi_sub,map_mul,starRingEnd_self_apply,mul_comm]
  apply Complex.ext
  · simp
  · have h := congrArg Complex.im e
    simp only [Complex.conj_im] at h
    rw [Complex.ofReal_im]
    linarith

lemma first_le (v : Fin k → Vec d) (hv : Function.Injective v) :
    (∫ x, (sumAt (diffs v) x).re) ≤ 1 := by
  have hi : Integrable (sumAt (diffs v)) :=
    (sumAt_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ x, (sumAt (diffs v) x).re) = (∫ x, sumAt (diffs v) x).re := integral_re hi
  rw [e]
  unfold sumAt
  rw [integral_finsetSum]
  · simp_rw [orthogonal]
    rw [Finset.sum_boole,Complex.natCast_re]
    norm_cast
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := hv (sub_eq_zero.mp (mem_filter.mp hi).2)
    have hj' := hv (sub_eq_zero.mp (mem_filter.mp hj).2)
    have he := congrArg Fin.val hi'
    have hf := congrArg Fin.val hj'
    rw [Fin.val_rev] at he hf
    exact Fin.ext (by omega)
  · exact fun i _ => (continuous_chi _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma second_ge (v : Fin k → Vec d) :
    (k:ℝ) ≤ ∫ x, (sumAt (diffs v) x).re ^ 2 := by
  have h (x) : (sumAt (diffs v) x).re ^ 2 = ‖sumAt (diffs v) x‖ ^ 2 := by
    calc
      _ = ‖((sumAt (diffs v) x).re : ℂ)‖^2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      _ = _ := by rw [real_sum]
  simp_rw [h]
  unfold sumAt
  rw [count_norm]
  calc
    (k:ℝ) = ∑ _i : Fin k, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      refine le_trans ?_ (single_le_sum (f:=fun j => if diffs v i = diffs v j then
        (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) (mem_univ i))
      simp

lemma max_at_zero (v : Fin k → Vec d) :
    sumAt v 0 = (k:ℂ) := by simp [sumAt,chi,phase]

lemma interval_real (hk : 2 ≤ k) (v : Fin k → Vec d) (hv : Function.Injective v)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ k) :
    ∃ x, sumAt (diffs v) x = (r:ℂ) := by
  let W (x : Torus d) := (sumAt (diffs v) x).re
  have hc : Continuous W := Complex.continuous_re.comp (sumAt_cont _)
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hmin : W a ≤ 0 := by
    by_contra! he
    have ht (x : Torus d) : W x ≤ (k:ℝ) := by
      refine (Complex.re_le_norm _).trans (le_trans (norm_sum_le _ _) ?_)
      simp
    have hb (x : Torus d) : W x ^ 2 ≤ ((k:ℝ)+W a)*W x - k*W a := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (ha (Set.mem_univ x))) (sub_nonneg.mpr (ht x))]
    have hi : Integrable W := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi' : Integrable (fun x => W x ^ 2) :=
      (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hu := integral_mono hi' ((hi.const_mul ((k:ℝ)+W a)).sub
      (integrable_const ((k:ℝ)*W a))) hb
    simp only [Pi.sub_apply,integral_sub (hi.const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at hu
    have hm : (∫ x, W x) ≤ 1 := first_le v hv
    have hs : (k:ℝ) ≤ ∫ x, W x ^ 2 := second_ge v
    have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (k:ℝ)+W a by linarith)]
  have h0 : r ≤ W 0 := by simpa [W,max_at_zero] using hr'
  obtain ⟨x,hx⟩ := intermediate_value_univ a 0 hc (show r ∈ Set.Icc (W a) (W 0)
    from ⟨hmin.trans hr,h0⟩)
  exact ⟨x,(real_sum v x).symm.trans (congrArg Complex.ofReal hx)⟩

lemma reflection (hk : 0 < k) {z : ℂ} (hz : IsPrimitiveRoot z k) :
    ∃ f : ℂ →+ ℂ, ∀ i : Fin k, f (z^i.val) = z^i.val - z^i.rev.val := by
  let g : ℂ →+ ℂ := {
    toFun := fun a => z^(k-1)*conj a
    map_zero' := by simp
    map_add' := by intro a b; simp [mul_add] }
  refine ⟨AddMonoidHom.id ℂ - g,fun i => ?_⟩
  change z^i.val - z^(k-1)*conj (z^i.val) = _
  have hn : ‖z^i.val‖ = 1 := by rw [norm_pow,hz.norm'_eq_one hk.ne',one_pow]
  have hv : i.rev.val + i.val = k-1 := by rw [Fin.val_rev];omega
  have he : z^(k-1) = z^i.rev.val * z^i.val := by rw [← pow_add,hv]
  rw [he,← Complex.inv_eq_conj hn,mul_assoc,
    mul_inv_cancel₀ (show z^i.val ≠ 0 from pow_ne_zero _ (hz.ne_zero hk.ne')),mul_one]

theorem realize_diffs (hk : 0 < k) (x : Torus k.totient) :
    ∃ y, sumAt (vector k) y = sumAt (diffs (vector k)) x := by
  let z := Complex.exp (2 * Real.pi * Complex.I / k)
  have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk.ne'
  obtain ⟨g,hg⟩ := Blocks.realize hk hz x
  obtain ⟨f,hf⟩ := reflection hk hz
  refine ⟨fun j => g (f (z^j.val)),sum_congr rfl fun i _ => ?_⟩
  have h1 := Blocks.mask_eq (g.comp f) (vector k i) z
  have h2 := Blocks.mask_eq g (diffs (vector k) i) z
  rw [power hk hz,AddMonoidHom.comp_apply,hf,map_sub] at h1
  simp only [AddMonoidHom.comp_apply] at h1
  simp only [diffs,map_sub,power hk hz,hg] at h2
  exact congrArg phase (h1.symm.trans h2)

theorem real_interval (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ k) :
    ∃ y, sumAt (vector k) y = (r:ℂ) := by
  have h := circular (by omega : 0 < k)
  obtain ⟨x,hx⟩ := interval_real hk (vector k) h.inj hr hr'
  obtain ⟨y,hy⟩ := realize_diffs (by omega : 0 < k) x
  exact ⟨y,hy.trans hx⟩

/-- Question 10(iii). The coordinate x₀ can always be taken to be -1. -/
theorem torus_point (hk : 0 < k) :
    ∃ x : Fin k.totient → ℂ, (∀ j, ‖x j‖ = 1) ∧
      (-1:ℂ) + ∑ i : Fin k, ∏ j, x j ^ vector k i j = 0 := by
  obtain ⟨y,hy⟩ : ∃ y, sumAt (vector k) y = 1 := by
    by_cases h : k = 1
    · exact ⟨0,by rw [max_at_zero,h,Nat.cast_one]⟩
    simpa using real_interval (by omega : 2 ≤ k) (r:=1) zero_le_one
      (by exact_mod_cast (show 1 ≤ k by omega))
  refine ⟨fun j => phase (y j),fun _ => Circle.norm_coe _,?_⟩
  simp only [← chi_prod]
  rw [← sumAt,hy,neg_add_cancel]

end Cyclo.Intersection

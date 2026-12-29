import Cyclo.Transfer.Range

/-!
# A common density-zero set of indices

The exceptional set is a subset of the positive integers. It works for
all k at once with k cubed at most n. In particular it is independent
of which generator is used and of any rule used to select a multiplier.
-/
noncomputable section
namespace Cyclo.Transfer
open Finset Filter
open scoped Classical Topology

def obstruction (n : ℕ) : Prop :=
  n ≤ 576 ∨ ∃ k, 2 ≤ k ∧ k^3 ≤ n ∧ (k*n+1).Prime ∧ Bad k (k*n+1)

def exceptionalIndices (X : ℕ) := (range (X+1)).filter obstruction

theorem cube_bound (X : ℕ) :
    ∃ K : ℕ, K^3 ≤ X ∧ ∀ k : ℕ, k^3 ≤ X → k ≤ K := by
  let T := (range (X+1)).filter (fun k => k^3 ≤ X)
  have t : T.Nonempty := ⟨0,by simp [T]⟩
  refine ⟨T.max' t,(mem_filter.mp (T.max'_mem t)).2,fun k hk =>
    le_max' T k (mem_filter.mpr ⟨mem_range.mpr ?_,hk⟩)⟩
  have h : k ≤ k^3 := Nat.le_self_pow (by decide) k
  omega

theorem global_count (X D : ℕ) (hd : 576 ≤ D) :
    ((exceptionalIndices X).card:ℝ) ≤ (D+1:ℝ) + X*(Real.log 4 / Real.log D) := by
  obtain ⟨K,hk,hu⟩ := cube_bound X
  let E := exceptions D X K
  have h : exceptionalIndices X ⊆ range (D+1) ∪ E := by
    intro n hn
    obtain ⟨hx,he⟩ := mem_filter.mp hn
    have hnx := Nat.le_of_lt_succ (mem_range.mp hx)
    by_cases h0 : n ≤ D
    · exact mem_union_left _ (mem_range.mpr (by omega))
    obtain ⟨k,hk',hl,hp,hb⟩ := he.resolve_left (by omega)
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨by omega,hu k (hl.trans hnx)⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hnx⟩,hp,hb⟩⟩)
  have he := (card_le_card h).trans (card_union_le _ _)
  rw [card_range] at he
  have ht : (1:ℝ) < D := by exact_mod_cast (by omega : 1<D)
  have hlog : (E.card:ℝ) * Real.log D ≤ X*Real.log 4 :=
    (exceptional_log D X K (by omega)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (K:ℝ)^3 ≤ X)
        (Real.log_nonneg (by norm_num)))
  calc
    ((exceptionalIndices X).card:ℝ) ≤ (D+1:ℝ) + (E.card:ℝ) := by exact_mod_cast he
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact add_le_add_right ((le_div_iff₀ (Real.log_pos ht)).mpr hlog) _

theorem density_zero :
    Tendsto (fun X : ℕ => ((exceptionalIndices X).card:ℝ) / X) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun X => ha.trans_le (by positivity)
  intro ε hε
  have hhalf : 0 < ε/2 := by positivity
  have hlog : Tendsto (fun D : ℕ => Real.log 4 / Real.log D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨D,hd,h⟩ := ((eventually_ge_atTop 576).and (hlog.eventually (gt_mem_nhds hhalf))).exists
  have hc : Tendsto (fun X : ℕ => ((D:ℝ)+1) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hc.eventually (gt_mem_nhds hhalf)] with X hx hh
  have hp : 0 < (X:ℝ) := by positivity
  refine (div_le_div_of_nonneg_right (global_count X D hd) hp.le).trans_lt ?_
  rw [add_div,mul_div_cancel_left₀ _ hp.ne']
  exact (add_lt_add hh h).trans_eq (add_halves ε)

theorem cube_range {n k p : ℕ} [Fact p.Prime] (hn : ¬obstruction n)
    (hk : 2 ≤ k) (hl : k^3 ≤ n) (hp : p=k*n+1) :
    (∃ w : ZMod p, IsPrimitiveRoot w k) ∧
    ∀ w : ZMod p, IsPrimitiveRoot w k →
      (minpoly ℤ (gaussian k w)).natDegree = n ∧
      (Real.log k / 576 ≤ normalizedMeasure k w n ∧ normalizedMeasure k w n ≤ Real.log k) ∧
      (cycloMeasure k / 576 ≤ normalizedMeasure k w n ∧
        normalizedMeasure k w n ≤ 192 * cycloMeasure k) := by
  have h0 : 576 < n := lt_of_not_ge (fun he => hn (.inl he))
  have hn' : n ∉ exceptions 576 n k := by
    intro e
    obtain ⟨m,hm,hem⟩ := mem_biUnion.mp e
    obtain ⟨hm0,hmk⟩ := mem_Icc.mp hm
    have hb := (mem_filter.mp hem).2
    by_cases h1 : m = 1
    · subst m
      obtain ⟨hpr,w,hw,hh⟩ := hb
      have hE : energy (fun i : Fin 1 => w^i.val) = 1 := by
        simp [energy]
      rw [hE] at hh
      norm_num at hh
    exact hn (.inr ⟨m,by omega,(Nat.pow_le_pow_left hmk 3).trans hl,hb⟩)
  exact simultaneous_comparison le_rfl (mem_Ioc.mpr ⟨h0,le_rfl⟩) hn' hk le_rfl hp

end Cyclo.Transfer

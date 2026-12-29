import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Sqrt

/-!
# A lower bound for every admissible multiplier on a density-one set

A crude bound using only the prime counting function suffices. In particular
the proof does not need a uniform theorem on primes in progressions.
-/
noncomputable section
namespace Cyclo.Transfer

open Filter Finset
open scoped Topology Classical

def failures (P : ℕ → Prop) (X : ℕ) := (range (X+1)).filter fun n => ¬P n

/-- The complement has natural density zero in all integers. -/
def Typical (P : ℕ → Prop) : Prop :=
  Tendsto (fun X : ℕ => ((failures P X).card:ℝ)/X) atTop (𝓝 0)

theorem Typical.mono {P Q : ℕ → Prop} (hp : Typical P) (h : ∀ n, P n → Q n) :
    Typical Q := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hp
  filter_upwards with X
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  exact card_le_card fun n hn => mem_filter.mpr
    ⟨(mem_filter.mp hn).1,fun e => (mem_filter.mp hn).2 (h n e)⟩

theorem Typical.and {P Q : ℕ → Prop} (hp : Typical P) (hq : Typical Q) :
    Typical (fun n => P n ∧ Q n) := by
  unfold Typical at *
  have ht := hp.add hq
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards with X
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  refine le_trans (card_le_card ?_) (card_union_le (failures P X) (failures Q X))
  intro n hn
  simp only [failures,mem_filter,mem_union] at *
  tauto

theorem typical_of_eventually {P : ℕ → Prop} (hp : ∀ᶠ n in atTop, P n) : Typical P := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hp
  have ht : Tendsto (fun X : ℕ => (N:ℝ)/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards with X
  have h : failures P X ⊆ range N :=
    fun n hn => mem_range.mpr (lt_of_not_ge fun e => (mem_filter.mp hn).2 (hN n e))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card h).trans_eq (card_range N)

def noTiny (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → (k*n+1).Prime → Real.log n < (k:ℝ)^3

private def hits (X k : ℕ) := (range (X+1)).filter fun n => (k*n+1).Prime

private theorem hits_count (X K k : ℕ) (hk : k ∈ Icc 1 K) :
    (hits X k).card ≤ Nat.primeCounting (K*X+1) := by
  let f (n : ℕ) := k*n+1
  have hi : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left (mem_Icc.mp hk).1 (Nat.add_right_cancel h)
  rw [← card_image_of_injective _ hi,← Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro p hp
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,hp⟩ := mem_filter.mp hn
  exact Nat.mem_primesLE.mpr ⟨Nat.add_le_add_right
    (Nat.mul_le_mul (mem_Icc.mp hk).2 (Nat.le_of_lt_succ (mem_range.mp hx))) 1,hp⟩

theorem small_count (X K : ℕ) (hK : ∀ k : ℕ, (k:ℝ)^3 ≤ Real.log X → k ≤ K) :
    (failures noTiny X).card ≤ K * Nat.primeCounting (K*X+1) := by
  have h : failures noTiny X ⊆ (Icc 1 K).biUnion (hits X) := by
    intro n hn
    obtain ⟨hx,ht⟩ := mem_filter.mp hn
    unfold noTiny at ht
    push Not at ht
    obtain ⟨k,hk,hp,hl⟩ := ht
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp [Nat.not_prime_one] at hp)
    have hx' := Nat.le_of_lt_succ (mem_range.mp hx)
    exact mem_biUnion.mpr ⟨k,mem_Icc.mpr
      ⟨hk,hK k (hl.trans (Real.log_le_log (by positivity) (by exact_mod_cast hx')))⟩,
      mem_filter.mpr ⟨hx,hp⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _k ∈ Icc 1 K, Nat.primeCounting (K*X+1) := sum_le_sum (hits_count X K)
    _ = _ := by simp [Nat.card_Icc]

private theorem cutoff (X : ℕ) :
    ∃ K : ℕ, (K:ℝ)^3 ≤ Real.log X ∧ ∀ k : ℕ, (k:ℝ)^3 ≤ Real.log X → k ≤ K := by
  let T := (range (⌊Real.log X⌋₊+1)).filter fun k : ℕ => (k:ℝ)^3 ≤ Real.log X
  have h0 : 0 ≤ Real.log X := by
    by_cases he : X = 0
    · simp [he]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he)
  have ht : T.Nonempty := ⟨0,by simp [T,h0]⟩
  refine ⟨T.max' ht,(mem_filter.mp (T.max'_mem ht)).2,fun k hk =>
    le_max' T k (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),hk⟩)⟩
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) k).trans
    (Nat.le_floor (by simpa using hk : ((k^3:ℕ):ℝ) ≤ Real.log X))

theorem no_tiny_typical : Typical noTiny := by
  let C := Real.log 4 + 1
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨D,hD⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le one_pos)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun X => ha.trans_le (by positivity)
  intro ε hε
  have ht : Tendsto (fun M : ℕ => 2*C/M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M,hm,hM⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hε))).exists
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop D), hl.eventually (eventually_ge_atTop ((M:ℝ)^3))] with X hx hd hm'
  obtain ⟨K,hK,hu⟩ := cutoff X
  have hmk : M ≤ K := hu M hm'
  have hk : 0 < K := hm.trans_le hmk
  let Y := K*X+1
  have hy0 : X ≤ Y := (Nat.le_mul_of_pos_left X hk).trans (Nat.le_succ _)
  have hy : (X:ℝ) ≤ Y := by exact_mod_cast hy0
  have hy' : (Y:ℝ) ≤ 2*(K:ℝ)*X := by
    have h : 1 ≤ K*X := Nat.mul_pos hk (by omega)
    exact_mod_cast (show Y ≤ 2*K*X by unfold Y; rw [mul_assoc]; omega)
  have h1 : (1:ℝ) < X := by exact_mod_cast hx
  have h2 := Real.log_pos (h1.trans_le hy)
  have hm1 : (0:ℝ) < M := by positivity
  have hX : (0:ℝ) < X := by positivity
  have hs : ((failures noTiny X).card:ℝ) ≤ (K:ℝ) * (Nat.primeCounting Y:ℝ) :=
    by exact_mod_cast small_count X K hu
  have hpi : (Nat.primeCounting Y:ℝ) ≤ C * Y / Real.log Y := by
    simpa [C] using hD (Y:ℝ) (hd.trans hy)
  have hcube := hK.trans (Real.log_le_log hX hy)
  refine lt_of_le_of_lt ?_ hM
  calc
    _ ≤ ((K:ℝ)*(C * Y / Real.log Y))/X :=
      div_le_div_of_nonneg_right (hs.trans
        (mul_le_mul_of_nonneg_left hpi (by positivity))) hX.le
    _ ≤ 2*C/M := by
      rw [← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) hm1]
      calc
        _ ≤ (K:ℝ) * (C*(2*K*X)) * K := by gcongr
        _ = 2*C*((K:ℝ)^3*X) := by ring
        _ ≤ _ := by gcongr

end Cyclo.Transfer

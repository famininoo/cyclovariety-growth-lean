import Cyclo.Transfer.Primes
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A density-zero exceptional set below the cube-root cutoff

Use one exceptional set of n for all multipliers k up to K. The bound
on its size is independent of any distribution theorem for primes.
-/
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Cyclo.Transfer

def trouble (X Y k : ℕ) :=
  (Ioc X Y).filter fun n => Nat.Prime (k*n+1) ∧ Bad k (k*n+1)

def exceptions (X Y K : ℕ) := (Icc 1 K).biUnion (trouble X Y)

lemma slice (X Y k : ℕ) (hk : 0 < k) :
    X^(trouble X Y k).card ≤ 4^(k^2) := by
  let f := fun n : ℕ => k*n+1
  have hi : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel h)
  let P := (trouble X Y k).image f
  have hp : ∀ p ∈ P, Nat.Prime p ∧ Bad k p := by
    intro p h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hn).2
  have he : P.card = (trouble X Y k).card := card_image_of_injective _ hi
  rw [← he]
  refine le_trans ?_ (bad_product hk P hp)
  rw [← prod_const]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p h
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h
  have e := (mem_Ioc.mp (mem_filter.mp hn).1).1
  exact le_trans e.le (le_trans (Nat.le_mul_of_pos_left n hk) (Nat.le_succ _))

theorem exceptional_bound (X Y K : ℕ) (hx : 1 ≤ X) :
    X^(exceptions X Y K).card ≤ 4^(K^3) := by
  have h : X^(exceptions X Y K).card ≤
      ∏ k ∈ Icc 1 K, X^(trouble X Y k).card := by
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ hx card_biUnion_le
  refine h.trans (le_trans (b:=∏ _i ∈ Icc 1 K, 4^(K^2)) ?_ ?_)
  · apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    exact (slice X Y i h₁).trans (pow_le_pow_right₀ (by decide) (Nat.pow_le_pow_left h₂ _))
  rw [prod_const,Nat.card_Icc,← pow_mul]
  simp only [Nat.add_sub_cancel]
  exact le_of_eq (by ring)

theorem exceptional_log (X Y K : ℕ) (hx : 1 < X) :
    ((exceptions X Y K).card:ℝ) * Real.log X ≤ (K:ℝ)^3 * Real.log 4 := by
  have h0 : (0:ℝ) < X := by positivity
  have he : (X:ℝ)^(exceptions X Y K).card ≤ (4:ℝ)^(K^3) := by
    exact_mod_cast exceptional_bound X Y K hx.le
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_pow,Nat.cast_pow] at hl
  exact hl

theorem relative_density {K : ℕ → ℕ} (hK : ∀ᶠ X in atTop, K X ^ 3 ≤ X) :
    Tendsto (fun X : ℕ => ((exceptions X (2*X) (K X)).card:ℝ)/X) atTop (𝓝 0) := by
  have hh : Tendsto (fun X : ℕ => Real.log 4 / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hh
  filter_upwards [eventually_gt_atTop 1,hK] with X hx hk
  have h1 : (1:ℝ) < X := by exact_mod_cast hx
  have h2 : (K X:ℝ)^3 ≤ X := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (Real.log_pos h1),mul_comm (Real.log 4)]
  exact (exceptional_log X (2*X) (K X) hx).trans
    (mul_le_mul_of_nonneg_right h2 (Real.log_nonneg (by norm_num)))

theorem outside {X Y K n k p : ℕ} [Fact p.Prime] (hn : n ∈ Ioc X Y)
    (h : n ∉ exceptions X Y K) (hk : 1 ≤ k) (hle : k ≤ K) (hp : p = k*n+1)
    {w : ZMod p} (hw : IsPrimitiveRoot w k) :
    energy (fun i : Fin k => w^i.val) ≤ 4*(k:ℝ)^2 := by
  by_contra! he
  have hb : Nat.Prime p ∧ Bad k p := ⟨Fact.out,w,hw,he⟩
  exact h (mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk,hle⟩,mem_filter.mpr ⟨hn,hp ▸ hb⟩⟩)

end Cyclo.Transfer

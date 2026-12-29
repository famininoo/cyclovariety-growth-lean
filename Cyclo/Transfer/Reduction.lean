import Cyclo.Transfer.Density
import Cyclo.Transfer.Typical
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# The joint problem for the least-prime Gaussian period

We work with the actual least multiplier κ and the integral minimal polynomial.
On the odd indices the joint assertion of Conjectures 9.2.2 and G is
equivalent to a polylogarithmic upper bound on κ almost always.
-/
noncomputable section
namespace Cyclo.Transfer

open Filter
open scoped Classical Topology

private theorem has_multiplier {n : ℕ} (hn : 0 < n) : ∃ k : ℕ, (k*n+1).Prime := by
  obtain ⟨p,hp,h1,he⟩ := Nat.exists_prime_gt_modEq_one 1 hn.ne'
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' h1.le).mp he.symm
  refine ⟨k,?_⟩
  rwa [Nat.mul_comm,← hk,Nat.sub_add_cancel h1.le]

def kappa (n : ℕ) : ℕ := if h : 0 < n then Nat.find (has_multiplier h) else 0

theorem least_multiplier {n : ℕ} (hn : 0 < n) :
    (kappa n*n+1).Prime ∧ ∀ k : ℕ, (k*n+1).Prime → kappa n ≤ k := by
  rw [kappa,dif_pos hn]
  exact ⟨Nat.find_spec (has_multiplier hn),fun _ h => Nat.find_min' _ h⟩

theorem kappa_two {n : ℕ} (hn : 1 < n) (ho : Odd n) : 2 ≤ kappa n := by
  have hp := (least_multiplier (by omega : 0<n)).1
  by_contra! ht
  interval_cases h : kappa n
  · simp [Nat.not_prime_one] at hp
  · rw [one_mul] at hp
    obtain ⟨m,hm⟩ := ho
    have := hp.eq_two_or_odd
    omega

/-- A generator of the unique subgroup at the least prime. -/
def generator (n : ℕ) (hn : 0 < n) : ZMod (kappa n*n+1) :=
  let _ : Fact (kappa n*n+1).Prime := ⟨(least_multiplier hn).1⟩
  (exists_generator (k:=kappa n) hn rfl).choose

theorem generator_spec {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (generator n hn) (kappa n) := by
  let _ : Fact (kappa n*n+1).Prime := ⟨(least_multiplier hn).1⟩
  exact (exists_generator (k:=kappa n) hn rfl).choose_spec

def alpha (n : ℕ) : ℂ :=
  if hn : 0 < n then gaussian (kappa n) (generator n hn) else 0

def height (n : ℕ) : ℝ :=
  ((minpoly ℤ (alpha n)).map (algebraMap ℤ ℂ)).logMahlerMeasure / n

def torusHeight (n : ℕ) : ℝ := cycloMeasure (kappa n)

theorem alpha_degree {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    IsIntegral ℤ (alpha n) ∧ (minpoly ℤ (alpha n)).natDegree = n := by
  have hn' : 0<n := by omega
  let _ : Fact (kappa n*n+1).Prime := ⟨(least_multiplier hn').1⟩
  rw [alpha,dif_pos hn']
  have := kappa_two hn ho
  exact ⟨gaussian_integral_int _ _,(integer_average (generator_spec hn') (by omega) rfl).2.1⟩

theorem regular_indices : Typical (fun n => ¬obstruction n ∧ noTiny n) := by
  have hh : Typical (fun n => ¬obstruction n) := by
    simpa [Typical,failures,exceptionalIndices] using density_zero
  exact hh.and no_tiny_typical

theorem range_g {n : ℕ} (ho : Odd n) (hr : ¬obstruction n ∧ noTiny n)
    (hc : kappa n ^ 3 ≤ n) :
    (torusHeight n ≤ 576 * height n ∧ height n ≤ 192 * torusHeight n) ∧
    (Real.log (Real.log n) ≤ 1728 * height n ∧ height n ≤ Real.log (kappa n)) := by
  have hn : 576 < n := lt_of_not_ge fun h => hr.1 (.inl h)
  have hn' : 0 < n := by omega
  have hk := kappa_two (by omega : 1 < n) ho
  have hp := (least_multiplier hn').1
  let _ : Fact (kappa n*n+1).Prime := ⟨hp⟩
  have he : height n = normalizedMeasure (kappa n) (generator n hn') n := by
    rw [height,alpha,dif_pos hn']
    rfl
  have hs := (cube_range hr.1 hk hc rfl).2 _ (generator_spec hn')
  rw [← he] at hs
  obtain ⟨_,⟨h1,h2⟩,⟨h3,h4⟩⟩ := hs
  have hll := Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1<n) :
    (1:ℝ)<n)) (hr.2 _ (by omega) hp).le
  rw [Real.log_pow,Nat.cast_ofNat] at hll
  unfold torusHeight
  exact ⟨⟨by linarith,h4⟩,by linarith,h2⟩

/-- A multiplicative upper estimate for almost all odd integers.
The number of odd exceptions up to X is o(X). -/
def OddBound (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Typical (fun n => Odd n → f n ≤ C * g n)

theorem OddBound.trans {f g h : ℕ → ℝ} (h1 : OddBound f g) (h2 : OddBound g h) :
    OddBound f h := by
  obtain ⟨A,hA,u⟩ := h1
  obtain ⟨B,hB,v⟩ := h2
  refine ⟨A*B,by positivity,(u.and v).mono fun n e ho => ?_⟩
  rw [mul_assoc]
  exact (e.1 ho).trans (mul_le_mul_of_nonneg_left (e.2 ho) hA.le)

def loglog (n : ℕ) : ℝ := Real.log (Real.log n)
def logK (n : ℕ) : ℝ := Real.log (kappa n)

def conjecture922 : Prop := OddBound torusHeight height ∧ OddBound height torusHeight
def conjectureG : Prop := OddBound loglog height ∧ OddBound height loglog

theorem cube_suffices (H : Typical (fun n => Odd n → kappa n^3 ≤ n)) :
    conjecture922 ∧ OddBound loglog height ∧ OddBound height logK := by
  have hh := regular_indices.and H
  have he := fun n (h : (¬obstruction n ∧ noTiny n) ∧ (Odd n → kappa n^3 ≤ n))
    (ho : Odd n) => range_g ho h.1 (h.2 ho)
  exact ⟨⟨⟨576,by norm_num,hh.mono fun n h ho => (he n h ho).1.1⟩,
          ⟨192,by norm_num,hh.mono fun n h ho => (he n h ho).1.2⟩⟩,
         ⟨1728,by norm_num,hh.mono fun n h ho => (he n h ho).2.1⟩,
         ⟨1,one_pos,hh.mono fun n h ho => by rw [one_mul]; exact (he n h ho).2.2⟩⟩

theorem polylog_cube (H : OddBound logK loglog) :
    Typical (fun n => Odd n → kappa n^3 ≤ n) := by
  obtain ⟨C,hC,h⟩ := H
  have he : ∀ᶠ n : ℕ in atTop, 1 < n ∧ 3*C*loglog n ≤ Real.log n := by
    have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have hh := ht.eventually (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < 1/(3*C)))
    filter_upwards [eventually_gt_atTop 1,hh] with n hn h1
    have hl := Real.log_pos (show (1:ℝ)<n by exact_mod_cast hn)
    change ‖loglog n‖ ≤ _ * ‖Real.log n‖ at h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl,one_div,inv_mul_eq_div] at h1
    rw [mul_comm]
    exact ⟨hn,(le_div_iff₀ (by positivity : 0<3*C)).mp ((le_abs_self _).trans h1)⟩
  refine (h.and (typical_of_eventually he)).mono fun n e ho => ?_
  have hk := kappa_two e.2.1 ho
  have hh := e.1 ho
  unfold logK at hh
  have hx := e.2.2
  have hpos : (0:ℝ) < kappa n := by positivity
  have hn : 0 < n := by have := e.2.1; omega
  have hle : ((kappa n:ℝ)^3) ≤ n := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith
  exact_mod_cast hle

theorem joint_iff :
    conjecture922 ∧ conjectureG ↔ OddBound logK loglog := by
  constructor
  · rintro ⟨h,g⟩
    have he : OddBound logK torusHeight :=
      ⟨192,by norm_num,typical_of_eventually (Eventually.of_forall
        (fun n _ => conjecture_9_2_1 kappa n))⟩
    exact (he.trans h.1).trans g.2
  · intro h
    obtain ⟨h1,h2,h3⟩ := cube_suffices (polylog_cube h)
    exact ⟨h1,h2,h3.trans h⟩

/-- The missing input involves a single residue, with no prime-pair counts. -/
def primeWindow : Prop :=
  ∃ d : ℕ, 0 < d ∧ Typical (fun n => Odd n →
    ∃ k : ℕ, (k*n+1).Prime ∧ (k:ℝ) ≤ (Real.log n)^d)

theorem prime_window_iff : primeWindow ↔ OddBound logK loglog := by
  have ht : Typical (fun n => 1<n ∧ 1 ≤ Real.log n) :=
    typical_of_eventually ((eventually_gt_atTop 1).and
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 1)))
  constructor
  · rintro ⟨d,hd,h⟩
    refine ⟨d,by positivity,(ht.and h).mono fun n e ho => ?_⟩
    obtain ⟨k,hp,hk⟩ := e.2 ho
    have hn := e.1.1
    have hk' := (least_multiplier (by omega : 0<n)).2 k hp
    have h1 := kappa_two hn ho
    have hle : (kappa n:ℝ) ≤ (Real.log n)^d := le_trans (by exact_mod_cast hk') hk
    have hl := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hl
    exact hl
  · rintro ⟨C,hC,h⟩
    obtain ⟨d,hd⟩ := exists_nat_gt C
    refine ⟨d,by exact_mod_cast hC.trans hd,(ht.and h).mono fun n e ho => ?_⟩
    have hn := e.1.1
    have hlog : 0 < Real.log n := lt_of_lt_of_le one_pos e.1.2
    have hk := kappa_two hn ho
    refine ⟨kappa n,(least_multiplier (by omega : 0<n)).1,?_⟩
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact (e.2 ho).trans (mul_le_mul_of_nonneg_right hd.le (Real.log_nonneg e.1.2))

/-- Even the lower half of 9.2.2 and the upper half of G force both full assertions. -/
theorem one_sided_iff :
    OddBound torusHeight height ∧ OddBound height loglog ↔
      conjecture922 ∧ conjectureG := by
  constructor
  · rintro ⟨u,v⟩
    have he : OddBound logK torusHeight :=
      ⟨192,by norm_num,typical_of_eventually (Eventually.of_forall
        (fun n _ => conjecture_9_2_1 kappa n))⟩
    exact joint_iff.mpr ((he.trans u).trans v)
  · exact fun h => ⟨h.1.1,h.2.2⟩

theorem joint_prime_window : conjecture922 ∧ conjectureG ↔ primeWindow :=
  joint_iff.trans prime_window_iff.symm

end Cyclo.Transfer

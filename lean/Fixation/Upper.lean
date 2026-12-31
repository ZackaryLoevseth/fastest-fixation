import Fixation.Potential

/-!
Explicit upper bounds for the expected fixation time on `H_N` at equal fitness.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

variable {N : ℕ}

/-- The common part of the two bounds. -/
theorem H_bound (hN : 12 ≤ N) {L : ℝ} (hL : 0 ≤ L) :
    ((49 * N * Nat.log 2 N ^ 2 : ℕ) : ℝ) * ((L + 2) / (stat (H N) (root hN) ^ 2 / 2)) ≤
      98 * N * (Nat.log 2 N : ℝ) ^ 2 * (2 * Nat.log 2 N + 1) ^ 2 * (L + 2) := by
  have h1 := stat_root hN
  set J : ℝ := (Nat.log 2 N : ℝ) with hJ
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  have h2 : (0 : ℝ) < 1 / (2 * J + 1) := by positivity
  have h3 : (1 / (2 * J + 1)) ^ 2 / 2 ≤ stat (H N) (root hN) ^ 2 / 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ h2.le h1 2) (by norm_num)
  have h4 : (L + 2) / (stat (H N) (root hN) ^ 2 / 2) ≤ (L + 2) / ((1 / (2 * J + 1)) ^ 2 / 2) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) h3
  refine (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  push_cast
  rw [← hJ]
  field_simp
  ring

/-- Uniformly random start: `T ≤ 98 N J² (2J+1)² (ln N + 2)` with `J = ⌊log₂ N⌋`. -/
theorem H_uniform_le (hN : 12 ≤ N) :
    fixationTime (H N) 1 (uniformStart (Fin N)) ≤
      ENNReal.ofReal (98 * N * (Nat.log 2 N : ℝ) ^ 2 * (2 * Nat.log 2 N + 1) ^ 2 *
        (Real.log N + 2)) := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  refine ((H_hub hN).fixationTime_uniform_le h1 ?_).trans
    (ENNReal.ofReal_le_ofReal (H_bound hN h1))
  unfold NN
  rw [Fintype.card_fin, Real.exp_neg, Real.exp_log h0, mul_inv_cancel₀ h0.ne']

/-- Each vertex carries at least a `1/N²` share of the weight. -/
theorem stat_ge (hN : 12 ≤ N) (v : Fin N) : 1 / (N : ℝ) ^ 2 ≤ stat (H N) v := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd := H_degree_pos (N := N) (by omega)
  have h1 : 1 / (N : ℝ) ≤ wt (H N) v := by
    have h2 : (H N).degree v ≤ N := by
      have := (H N).degree_lt_card_verts v
      rw [Fintype.card_fin] at this
      omega
    unfold wt
    rw [one_div]
    exact inv_anti₀ (by exact_mod_cast hd v) (by exact_mod_cast h2)
  have h2 : tot (H N) ≤ N := by
    unfold tot
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun u _ => ?_).trans (by simp)
    unfold wt
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hd u)
  have h3 : 0 < tot (H N) := by
    have : Nonempty (Fin N) := ⟨v⟩
    exact tot_pos hd
  unfold stat
  rw [div_le_div_iff₀ (by positivity) h3]
  rw [div_le_iff₀ h0] at h1
  nlinarith

/-- Every starting vertex: `T ≤ 98 N J² (2J+1)² (3 ln N + 2)` with `J = ⌊log₂ N⌋`. -/
theorem H_single_le (hN : 12 ≤ N) (v : Fin N) :
    fixationTime (H N) 1 (Measure.dirac {v}) ≤
      ENNReal.ofReal (98 * N * (Nat.log 2 N : ℝ) ^ 2 * (2 * Nat.log 2 N + 1) ^ 2 *
        (3 * Real.log N + 2)) := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  refine ((H_hub hN).fixationTime_single_le v (L := 3 * Real.log N) (by linarith) ?_).trans
    (ENNReal.ofReal_le_ofReal (H_bound hN (by linarith)))
  refine le_trans (le_of_eq ?_) (stat_ge hN v)
  have h2 : Real.exp (3 * Real.log N) = (N : ℝ) ^ 3 := by
    rw [show (3 : ℝ) * Real.log N = ((3 : ℕ) : ℝ) * Real.log N by norm_num, Real.exp_natCast_mul,
      Real.exp_log h0]
  unfold NN
  rw [Fintype.card_fin, Real.exp_neg, h2]
  field_simp

/-! ### The same in terms of `ln N` -/

theorem log_two_le (hN : 1 ≤ N) : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
  have h1 : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 := Real.log_le_log (by positivity) h1
  rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h2

theorem poly_le (hN : 12 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    98 * N * (Nat.log 2 N : ℝ) ^ 2 * (2 * Nat.log 2 N + 1) ^ 2 * (c * Real.log N + 2) ≤
      2400 * (c + 1) * N * Real.log N ^ 5 := by
  have h2 := log_two_le (N := N) (by omega)
  have h3 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hJ3 : (3 : ℝ) ≤ Nat.log 2 N := by
    exact_mod_cast Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 3 ≤ N)
  set J : ℝ := (Nat.log 2 N : ℝ) with hJ
  set l : ℝ := Real.log N with hl
  have h4 : 0.69 * J ≤ l := by nlinarith
  have h5 : (2 : ℝ) ≤ l := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h6 : 0.69 * (2 * J + 1) ≤ 7 / 3 * l := by linarith
  have h7 : (0.69 * J) ^ 2 * (0.69 * (2 * J + 1)) ^ 2 ≤ l ^ 2 * (7 / 3 * l) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) h4 2) (pow_le_pow_left₀ (by positivity) h6 2)
      (by positivity) (by positivity)
  have h8 : J ^ 2 * (2 * J + 1) ^ 2 ≤ 24.1 * l ^ 4 := by nlinarith [sq_nonneg (l ^ 2)]
  have h9 : c * l + 2 ≤ (c + 1) * l := by linarith
  have h10 : J ^ 2 * (2 * J + 1) ^ 2 * (c * l + 2) ≤ 24.1 * l ^ 4 * ((c + 1) * l) :=
    mul_le_mul h8 h9 (by positivity) (by positivity)
  have h11 : 0 ≤ (c + 1) * l ^ 5 := by positivity
  calc 98 * N * J ^ 2 * (2 * J + 1) ^ 2 * (c * l + 2) =
        98 * N * (J ^ 2 * (2 * J + 1) ^ 2 * (c * l + 2)) := by ring
    _ ≤ 98 * N * (24.1 * l ^ 4 * ((c + 1) * l)) := by gcongr
    _ = 2361.8 * (N * ((c + 1) * l ^ 5)) := by ring
    _ ≤ 2400 * (N * ((c + 1) * l ^ 5)) := by
        have := mul_nonneg hN0 h11
        linarith
    _ = 2400 * (c + 1) * N * l ^ 5 := by ring

/-- **Theorem 1, upper bound, uniformly random start.**  `T ≤ 4800 N (ln N)⁵`. -/
theorem H_uniform_le_log (hN : 12 ≤ N) :
    fixationTime (H N) 1 (uniformStart (Fin N)) ≤ ENNReal.ofReal (4800 * N * Real.log N ^ 5) := by
  refine (H_uniform_le hN).trans (ENNReal.ofReal_le_ofReal ?_)
  have := poly_le hN (c := 1) (by norm_num)
  rw [one_mul] at this
  refine this.trans (le_of_eq ?_)
  ring

/-- **Theorem 1, upper bound, every starting vertex.**  `T ≤ 9600 N (ln N)⁵`. -/
theorem H_single_le_log (hN : 12 ≤ N) (v : Fin N) :
    fixationTime (H N) 1 (Measure.dirac {v}) ≤ ENNReal.ofReal (9600 * N * Real.log N ^ 5) := by
  refine (H_single_le hN v).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (poly_le hN (c := 3) (by norm_num)).trans (le_of_eq ?_)
  ring

/-! ### Comparison with `(N - 1)²` -/

theorem growth {J : ℕ} (hJ : 35 ≤ J) :
    98 * J ^ 2 * (2 * J + 1) ^ 2 * (J + 3) + 2 < 2 ^ J := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ J hJ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJ
    rw [pow_succ]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ih (by norm_num))
    zify
    nlinarith [sq_nonneg (k : ℤ), pow_nonneg (Int.natCast_nonneg k) 3,
      pow_nonneg (Int.natCast_nonneg k) 4, pow_nonneg (Int.natCast_nonneg k) 5,
      Int.natCast_nonneg k]

/-- For `N ≥ 2^35` the upper bound for `H_N` is below `(N - 1)²`. -/
theorem H_lt (hN : 2 ^ 35 ≤ N) :
    98 * N * (Nat.log 2 N : ℝ) ^ 2 * (2 * Nat.log 2 N + 1) ^ 2 * (Real.log N + 2) <
      ((N : ℝ) - 1) ^ 2 := by
  have h12 : 12 ≤ N := le_trans (by norm_num) hN
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hJ : 35 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  have h1 := growth hJ
  have h2 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h3 : ((98 * Nat.log 2 N ^ 2 * (2 * Nat.log 2 N + 1) ^ 2 * (Nat.log 2 N + 3) + 2 : ℕ) :
      ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le h1 h2
  push_cast at h3
  have h4 : Real.log N ≤ (Nat.log 2 N + 1) * Real.log 2 := by
    have h5 : (N : ℝ) ≤ ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) N).le
    have h6 := Real.log_le_log h0 h5
    rw [Nat.cast_pow, Real.log_pow] at h6
    exact_mod_cast h6
  have h5 := Real.log_two_lt_d9
  set J : ℝ := (Nat.log 2 N : ℝ) with hJ'
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have h6 : Real.log N + 2 ≤ J + 3 := by nlinarith
  have h7 : 98 * N * J ^ 2 * (2 * J + 1) ^ 2 * (Real.log N + 2) ≤
      N * (98 * J ^ 2 * (2 * J + 1) ^ 2 * (J + 3)) := by
    have h8 : 0 ≤ 98 * N * J ^ 2 * (2 * J + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h6 h8
    linarith
  nlinarith

theorem growth' {J : ℕ} (hJ : 36 ≤ J) :
    98 * J ^ 2 * (2 * J + 1) ^ 2 * (21 * J + 41) + 20 < 10 * 2 ^ J := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ J hJ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJ
    rw [show 10 * 2 ^ (36 + k + 1) = 10 * 2 ^ (36 + k) * 2 by ring]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ih (by norm_num : 0 < 2))
    zify
    nlinarith [sq_nonneg (k : ℤ), pow_nonneg (Int.natCast_nonneg k) 3,
      pow_nonneg (Int.natCast_nonneg k) 4, pow_nonneg (Int.natCast_nonneg k) 5,
      Int.natCast_nonneg k]

/-- For `N ≥ 2^36` the upper bound for a single starting vertex of `H_N` is below `(N - 1)²`. -/
theorem H_lt' (hN : 2 ^ 36 ≤ N) :
    98 * N * (Nat.log 2 N : ℝ) ^ 2 * (2 * Nat.log 2 N + 1) ^ 2 * (3 * Real.log N + 2) <
      ((N : ℝ) - 1) ^ 2 := by
  have h12 : 12 ≤ N := le_trans (by norm_num) hN
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hJ : 36 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  have h1 := growth' hJ
  have h2 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h3 : ((98 * Nat.log 2 N ^ 2 * (2 * Nat.log 2 N + 1) ^ 2 * (21 * Nat.log 2 N + 41) + 20 : ℕ) :
      ℝ) < 10 * N := by
    exact_mod_cast lt_of_lt_of_le h1 (Nat.mul_le_mul_left 10 h2)
  push_cast at h3
  have h4 : Real.log N ≤ (Nat.log 2 N + 1) * Real.log 2 := by
    have h5 : (N : ℝ) ≤ ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) N).le
    have h6 := Real.log_le_log h0 h5
    rw [Nat.cast_pow, Real.log_pow] at h6
    exact_mod_cast h6
  have h5 := Real.log_two_lt_d9
  set J : ℝ := (Nat.log 2 N : ℝ) with hJ'
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have h6 : 3 * Real.log N + 2 ≤ (21 * J + 41) / 10 := by nlinarith
  have h7 : 98 * N * J ^ 2 * (2 * J + 1) ^ 2 * (3 * Real.log N + 2) ≤
      N * (98 * J ^ 2 * (2 * J + 1) ^ 2 * (21 * J + 41)) / 10 := by
    have h8 : 0 ≤ 98 * N * J ^ 2 * (2 * J + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h6 h8
    linarith
  nlinarith

end Fixation

import Fixation.Graph

/-!
On the graph `H_N` a lineage reaches the vertex in block 0 quickly, and that vertex carries a
`1 / (2 log₂ N + 1)` share of the weight.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

variable {N : ℕ}

/-- The weight of block `j`. -/
noncomputable def mass (N j : ℕ) : ℝ := ∑ u ∈ block N j, wt (H N) u

/-- The weight of the blocks from `j` on. -/
noncomputable def tail (N j : ℕ) : ℝ := ∑ u : Fin N with j ≤ blk u, wt (H N) u

theorem mass_nonneg (j : ℕ) : 0 ≤ mass N j := Finset.sum_nonneg fun u _ => wt_nonneg _ u

theorem tail_nonneg (j : ℕ) : 0 ≤ tail N j := Finset.sum_nonneg fun u _ => wt_nonneg _ u

theorem tail_eq (j : ℕ) : tail N j = mass N j + tail N (j + 1) := by
  unfold tail mass block
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  · rw [Finset.disjoint_filter]
    intro u _ h
    omega

theorem tail_zero : tail N 0 = tot (H N) := by
  unfold tail tot
  simp

theorem tail_big {j : ℕ} (hj : Nat.log 2 N < j) : tail N j = 0 := by
  unfold tail
  rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ => wt_nonneg _ u]
  intro u hu
  have := (Finset.mem_filter.1 hu).2
  have := blk_le u
  omega

theorem mass_le_one (hN : 2 ≤ N) (j : ℕ) : mass N j ≤ 1 := by
  unfold mass
  have h1 : ∀ u ∈ block N j, wt (H N) u ≤ (#(block N j) : ℝ)⁻¹ := by
    intro u hu
    have h2 := card_block_le_degree hN u
    rw [mem_block.1 hu] at h2
    have h3 : 0 < #(block N j) := Finset.card_pos.2 ⟨u, hu⟩
    exact inv_anti₀ (by exact_mod_cast h3) (by exact_mod_cast h2)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_le_one

theorem le_mass (hN : 2 ≤ N) {j : ℕ} (hj : j < Nat.log 2 N) : 2 / 7 ≤ mass N j := by
  unfold mass
  have h1 : ∀ u ∈ block N j, 2 / (7 * 2 ^ j) ≤ wt (H N) u := by
    intro u hu
    have h2 := two_mul_degree_le u
    rw [mem_block.1 hu] at h2
    have h3 : (2 : ℝ) * (H N).degree u ≤ 7 * 2 ^ j := by exact_mod_cast h2
    have h4 : (0 : ℝ) < (H N).degree u := by exact_mod_cast H_degree_pos hN u
    unfold wt
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h4]
    exact h3
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_const, card_block hj, nsmul_eq_mul]
  push_cast
  apply le_of_eq
  field_simp

theorem mass_pos (hN : 2 ≤ N) (x : Fin N) : 0 < mass N (blk x) :=
  Finset.sum_pos (fun u _ => inv_pos.2 (by exact_mod_cast H_degree_pos hN u)) ⟨x, mem_block.2 rfl⟩

theorem tail_le (hN : 2 ≤ N) (j : ℕ) : tail N (j + 1) ≤ Nat.log 2 N := by
  have h : ∀ k j, Nat.log 2 N ≤ j + k → tail N (j + 1) ≤ k := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [tail_big (by omega)]
      simp
    | succ k ih =>
      intro j hj
      rw [tail_eq]
      have h1 := ih (j + 1) (by omega)
      have h2 := mass_le_one hN (j + 1)
      push_cast
      linarith
  exact h _ j (by omega)

/-- The mean time (in units of `N` steps) to get from block `j + 1` down to block `j`. -/
noncomputable def cross (N j : ℕ) : ℝ := tail N (j + 1) / (mass N j * mass N (j + 1))

theorem cross_nonneg (j : ℕ) : 0 ≤ cross N j :=
  div_nonneg (tail_nonneg _) (mul_nonneg (mass_nonneg _) (mass_nonneg _))

theorem cross_le (hN : 2 ≤ N) {j : ℕ} (hj : j < Nat.log 2 N) :
    cross N j ≤ 49 / 4 * Nat.log 2 N := by
  have h1 := le_mass hN hj
  have hJ : (1 : ℝ) ≤ Nat.log 2 N := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 N)
  rcases Nat.lt_or_ge (j + 1) (Nat.log 2 N) with h | h
  · have h2 := le_mass hN h
    have h3 : (4 : ℝ) / 49 ≤ mass N j * mass N (j + 1) := by nlinarith
    unfold cross
    rw [div_le_iff₀ (by linarith)]
    have h4 := tail_le hN j
    nlinarith
  · have h2 : tail N (j + 1) = mass N (j + 1) := by
      rw [tail_eq, tail_big (by omega), add_zero]
    unfold cross
    rw [h2]
    rcases eq_or_ne (mass N (j + 1)) 0 with h3 | h3
    · rw [h3]
      simp
    · rw [mul_comm, div_mul_eq_div_div, div_self h3, div_le_iff₀ (by linarith)]
      nlinarith

/-- An upper bound for the mean time (in units of `N` steps) to reach block 0 from block `b`. -/
noncomputable def climb (N b : ℕ) : ℝ := ∑ i ∈ range b, cross N i

theorem climb_nonneg (b : ℕ) : 0 ≤ climb N b := Finset.sum_nonneg fun i _ => cross_nonneg i

theorem climb_le (hN : 2 ≤ N) {b : ℕ} (hb : b ≤ Nat.log 2 N) :
    climb N b ≤ 49 / 4 * (Nat.log 2 N : ℝ) ^ 2 := by
  have h1 : climb N b ≤ ∑ _i ∈ range b, 49 / 4 * (Nat.log 2 N : ℝ) :=
    Finset.sum_le_sum fun i hi => cross_le hN (by have := Finset.mem_range.1 hi; omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 : (b : ℝ) ≤ Nat.log 2 N := by exact_mod_cast hb
  have h3 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
  nlinarith

theorem sum_block_wt (j : ℕ) (c : ℝ) :
    ∑ u : Fin N, (if blk u = j then wt (H N) u * c else 0) = mass N j * c := by
  unfold mass block
  rw [Finset.sum_mul, Finset.sum_filter]

/-- The drift of the potential: outside block 0 it goes down by at least 1 per unit of time. -/
theorem climb_drift (hN : 2 ≤ N) {x : Fin N} (hx : blk x ≠ 0) :
    ∑ u, rate (H N) x u * (climb N (blk u) - climb N (blk x)) ≤ -1 := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hx
  rw [Nat.succ_eq_add_one] at hj
  have h1 : ∀ u, rate (H N) x u * (climb N (blk u) - climb N (blk x)) =
      (if blk u = j then wt (H N) u * -cross N j else 0) +
        if blk u = j + 2 then wt (H N) u * cross N (j + 1) else 0 := by
    intro u
    have hd : climb N (j + 1) = climb N j + cross N j := Finset.sum_range_succ _ _
    have hu : climb N (j + 2) = climb N (j + 1) + cross N (j + 1) := Finset.sum_range_succ _ _
    rw [hj]
    unfold rate wt
    by_cases h : (H N).Adj u x
    · rw [ite_eq_left h]
      obtain ⟨-, h2, h3⟩ := H_adj.1 h
      rcases (by omega : blk u = j ∨ blk u = j + 1 ∨ blk u = j + 2) with h4 | h4 | h4
      · rw [ite_eq_left h4, ite_eq_right (by omega), h4, hd]
        ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), h4]
        ring
      · rw [ite_eq_right (by omega), ite_eq_left h4, h4, hu]
        ring
    · rw [ite_eq_right h, zero_mul]
      have h2 : ¬ (u ≠ x ∧ blk u ≤ blk x + 1 ∧ blk x ≤ blk u + 1) := h
      have h3 : blk u ≠ j := fun h3 => h2 ⟨by rintro rfl; omega, by omega, by omega⟩
      have h4 : blk u ≠ j + 2 := fun h3 => h2 ⟨by rintro rfl; omega, by omega, by omega⟩
      rw [ite_eq_right h3, ite_eq_right h4, add_zero]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, sum_block_wt, sum_block_wt]
  have hJ := blk_le x
  have h2 : 0 < mass N j := by linarith [le_mass hN (j := j) (by omega)]
  have h3 : 0 < mass N (j + 1) := by
    rw [← hj]
    exact mass_pos hN x
  have h4 : mass N j * -cross N j = -(tail N (j + 1) / mass N (j + 1)) := by
    unfold cross
    field_simp
  have h5 : mass N (j + 2) * cross N (j + 1) ≤ tail N (j + 2) / mass N (j + 1) := by
    unfold cross
    rcases eq_or_ne (mass N (j + 2)) 0 with h | h
    · rw [h, zero_mul]
      exact div_nonneg (tail_nonneg _) h3.le
    · apply le_of_eq
      field_simp
  have h6 : tail N (j + 1) / mass N (j + 1) = 1 + tail N (j + 2) / mass N (j + 1) := by
    rw [tail_eq (j + 1), add_div, div_self h3.ne']
  rw [h4, h6]
  linarith

theorem sum_rate_le (hN : 2 ≤ N) (x : Fin N) : ∑ u, rate (H N) x u ≤ 3 := by
  have h1 : ∀ u, rate (H N) x u ≤ (if blk u = blk x - 1 then wt (H N) u * 1 else 0) +
      (if blk u = blk x then wt (H N) u * 1 else 0) +
      if blk u = blk x + 1 then wt (H N) u * 1 else 0 := by
    intro u
    have h0 := wt_nonneg (H N) u
    unfold rate
    by_cases h : (H N).Adj u x
    · rw [ite_eq_left h]
      obtain ⟨-, h2, h3⟩ := H_adj.1 h
      change wt (H N) u ≤ _
      rcases (by omega : blk u = blk x - 1 ∨ blk u = blk x ∨ blk u = blk x + 1) with h4 | h4 | h4
      · rw [ite_eq_left h4]
        split_ifs <;> linarith
      · rw [ite_eq_left h4]
        split_ifs <;> linarith
      · rw [ite_eq_left h4]
        split_ifs <;> linarith
    · rw [ite_eq_right h]
      split_ifs <;> linarith
  refine (Finset.sum_le_sum fun u _ => h1 u).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_block_wt, sum_block_wt, sum_block_wt]
  linarith [mass_le_one hN (blk x - 1), mass_le_one hN (blk x), mass_le_one hN (blk x + 1)]

/-- The vertex in block 0. -/
def root (hN : 12 ≤ N) : Fin N := ⟨0, by omega⟩

theorem blk_root (hN : 12 ≤ N) : blk (root hN) = 0 := blk_eq_iff.2 (by simp [root])

theorem eq_root {hN : 12 ≤ N} {x : Fin N} (hx : blk x = 0) : x = root hN := by
  have := (blk_eq_iff.1 hx).2
  exact Fin.ext (by simp only [root]; omega)

/-- `H_N` satisfies the assumptions of the general upper bound. -/
theorem H_hub (hN : 12 ≤ N) : Hub (H N) (root hN) (49 * N * Nat.log 2 N ^ 2) where
  deg_pos := H_degree_pos (by omega)
  slow x := by
    have h1 := sum_rate_le (by omega) x
    have h2 : (12 : ℝ) ≤ NN (Fin N) := by
      unfold NN
      rw [Fintype.card_fin]
      exact_mod_cast hN
    linarith
  time_pos := by
    have : 0 < Nat.log 2 N := Nat.log_pos (by norm_num) (by omega)
    positivity
  reach := by
    refine ⟨fun x => climb N (blk x), 49 / 4 * (Nat.log 2 N : ℝ) ^ 2, fun x => climb_nonneg _,
      fun x => climb_le (by omega) (blk_le x),
      fun x hx => climb_drift (by omega) fun h => hx (eq_root h),
      ?_⟩
    unfold NN
    rw [Fintype.card_fin]
    push_cast
    apply le_of_eq
    ring

theorem stat_root (hN : 12 ≤ N) : 1 / (2 * Nat.log 2 N + 1 : ℝ) ≤ stat (H N) (root hN) := by
  have h1 : (1 : ℝ) / 2 ≤ wt (H N) (root hN) := by
    have h2 : ((H N).degree (root hN) : ℝ) ≤ 2 := by exact_mod_cast degree_zero_le (blk_root hN)
    have h3 : (0 : ℝ) < (H N).degree (root hN) := by exact_mod_cast H_degree_pos (by omega) _
    unfold wt
    rw [one_div]
    exact inv_anti₀ h3 h2
  have h2 : tot (H N) ≤ wt (H N) (root hN) + Nat.log 2 N := by
    rw [← tail_zero, tail_eq]
    have h3 : mass N 0 = wt (H N) (root hN) := by
      unfold mass
      have : block N 0 = {root hN} := by
        ext u
        rw [mem_block, Finset.mem_singleton]
        exact ⟨eq_root, fun h => h ▸ blk_root hN⟩
      rw [this, Finset.sum_singleton]
    rw [h3]
    linarith [tail_le (N := N) (by omega) 0]
  have h3 : 0 < tot (H N) := by
    have : Nonempty (Fin N) := ⟨root hN⟩
    exact tot_pos (H_degree_pos (by omega))
  have h4 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
  unfold stat
  rw [div_le_div_iff₀ (by linarith) h3]
  nlinarith

end Fixation

import Fixation.Equal

/-!
An upper bound for the fixation time at equal fitness on any graph with a vertex `z` that lineages
reach quickly.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The assumptions on the graph: every lineage reaches `z` in mean time at most `h₀`
(`h` is an upper bound for the mean time in units of `N` steps), and `4 N h₀ ≤ t₀`. -/
structure Hub (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (t₀ : ℕ) : Prop where
  deg_pos : ∀ u, 0 < G.degree u
  slow : ∀ x, 4 * ∑ u, rate G x u ≤ NN V
  time_pos : 0 < t₀
  reach : ∃ (h : V → ℝ) (h₀ : ℝ), (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≤ h₀) ∧
    (∀ x, x ≠ z → ∑ u, rate G x u * (h u - h x) ≤ -1) ∧ 4 * NN V * h₀ ≤ t₀

variable {z : V} {t₀ : ℕ}

/-- `(1 - b)^k ≤ e^{-L}` for `k ≥ L / b`. -/
theorem one_sub_pow_le {b L : ℝ} {k : ℕ} (h1 : 0 < b) (h2 : b ≤ 1) (hk : L / b ≤ k) :
    (1 - b) ^ k ≤ Real.exp (-L) := by
  have h3 := Real.add_one_le_exp (-b)
  calc (1 - b) ^ k ≤ Real.exp (-b) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    _ = Real.exp (k * -b) := (Real.exp_natCast_mul k _).symm
    _ ≤ Real.exp (-L) := by
        apply Real.exp_le_exp.2
        rw [div_le_iff₀ h1] at hk
        linarith

namespace Hub

theorem stat_le_one (H : Hub G z t₀) : stat G z ≤ 1 := by
  have : Nonempty V := ⟨z⟩
  rw [← sum_stat H.deg_pos]
  exact Finset.single_le_sum (f := fun v => stat G v) (fun v _ => (stat_pos H.deg_pos v).le)
    (mem_univ z)

theorem b_pos (H : Hub G z t₀) : 0 < stat G z ^ 2 / 2 := by
  have : Nonempty V := ⟨z⟩
  have := stat_pos H.deg_pos z
  positivity

theorem b_le (H : Hub G z t₀) : stat G z ^ 2 / 2 ≤ 1 := by
  have : Nonempty V := ⟨z⟩
  have h1 := stat_pos H.deg_pos z
  have h2 := H.stat_le_one
  nlinarith

theorem pair (H : Hub G z t₀) (x y : V) :
    unmerged (evP G) move t₀ {x, y} ≤ 1 - stat G z ^ 2 / 2 := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨h, h₀, h1, h2, h3, h4⟩ := H.reach
  exact pair_bound H.deg_pos H.slow h1 h2 h3 h4 x y

theorem pow_le (H : Hub G z t₀) {L : ℝ} {k : ℕ} (hk : L / (stat G z ^ 2 / 2) ≤ k) :
    (1 - stat G z ^ 2 / 2) ^ k ≤ Real.exp (-L) :=
  one_sub_pow_le H.b_pos H.b_le hk

theorem partial_sum_le (H : Hub G z t₀) {L : ℝ} (hL0 : 0 ≤ L) (hL : NN V * Real.exp (-L) ≤ 1)
    (n : ℕ) : ∑ t ∈ range n, unmerged (evP G) move t univ ≤
      t₀ * ((L + 2) / (stat G z ^ 2 / 2)) := by
  have : Nonempty V := ⟨z⟩
  have h1 := H.b_pos
  have h2 := H.b_le
  set b := stat G z ^ 2 / 2 with hb
  have h3 := sum_unmerged_le (fun e => evP_nonneg e) (sum_evP H.deg_pos) h1 h2 H.pair H.time_pos
    ⌈L / b⌉₊ n
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h4 : (⌈L / b⌉₊ : ℝ) ≤ L / b + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h5 : (Fintype.card V : ℝ) * (1 - b) ^ ⌈L / b⌉₊ / b ≤ 1 / b := by
    refine div_le_div_of_nonneg_right ?_ h1.le
    refine le_trans ?_ hL
    exact mul_le_mul_of_nonneg_left (H.pow_le (Nat.le_ceil _)) (Nat.cast_nonneg _)
  have h6 : 1 ≤ 1 / b := by rwa [le_div_iff₀ h1, one_mul]
  have h7 : (L + 2) / b = L / b + 1 / b + 1 / b := by ring
  rw [h7]
  linarith

theorem tendsto_unmerged (H : Hub G z t₀) :
    Tendsto (fun t => unmerged (evP G) move t univ) atTop (𝓝 0) := by
  have : Nonempty V := ⟨z⟩
  have hN : 1 ≤ NN V := by exact_mod_cast Fintype.card_pos (α := V)
  have h1 : NN V * Real.exp (-Real.log (NN V)) ≤ 1 := by
    rw [Real.exp_neg, Real.exp_log (by linarith), mul_inv_cancel₀ (by linarith)]
  exact (summable_of_sum_range_le (fun t => unmerged_nonneg (fun e => evP_nonneg e) t _)
    (H.partial_sum_le (Real.log_nonneg hN) h1)).tendsto_atTop_zero

/-- **Upper bound, uniformly random start.** -/
theorem fixationTime_uniform_le (H : Hub G z t₀) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : NN V * Real.exp (-L) ≤ 1) :
    fixationTime G 1 (uniformStart V) ≤
      ENNReal.ofReal (t₀ * ((L + 2) / (stat G z ^ 2 / 2))) := by
  have : Nonempty V := ⟨z⟩
  rw [fixationTime_uniform H.deg_pos H.tendsto_unmerged]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => unmerged_nonneg (fun e => evP_nonneg e) t _]
  exact ENNReal.ofReal_le_ofReal (H.partial_sum_le hL0 hL n)

/-- **Upper bound for every starting vertex.** -/
theorem fixationTime_single_le (H : Hub G z t₀) (v : V) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : NN V * Real.exp (-L) ≤ stat G v) :
    fixationTime G 1 (Measure.dirac {v}) ≤
      ENNReal.ofReal (t₀ * ((L + 2) / (stat G z ^ 2 / 2))) := by
  have : Nonempty V := ⟨z⟩
  have h1 := H.b_pos
  have h2 := H.b_le
  have hv := stat_pos H.deg_pos v
  have h0 : ∀ t, 0 ≤ (stat G v - taken G 1 t {v}) / stat G v := fun t =>
    div_nonneg (sub_nonneg.2 (taken_le H.deg_pos t v)) hv.le
  rw [fixationTime_single H.deg_pos H.tendsto_unmerged]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => h0 t]
  apply ENNReal.ofReal_le_ofReal
  have h3 := sum_tail_le (fun e => evP_nonneg e) (sum_evP H.deg_pos) h1 h2 H.pair H.time_pos
    ⌈L / (stat G z ^ 2 / 2)⌉₊ n
  have hpow := H.pow_le (L := L) (Nat.le_ceil _)
  set b := stat G z ^ 2 / 2 with hb
  set k := ⌈L / b⌉₊ with hk
  have h4 : (k : ℝ) ≤ L / b + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h5 : ∑ t ∈ range n, (stat G v - taken G 1 t {v}) / stat G v ≤
      ∑ t ∈ range (k * t₀ + n), (stat G v - taken G 1 t {v}) / stat G v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      fun t _ _ => h0 t
  have h6 : ∑ t ∈ range (k * t₀), (stat G v - taken G 1 t {v}) / stat G v ≤ t₀ * k := by
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun t _ => ?_).trans (by simp [mul_comm])
    rw [div_le_one hv]
    linarith [taken_nonneg (G := G) one_pos t {v}]
  have h7 : ∑ t ∈ range n, (stat G v - taken G 1 (k * t₀ + t) {v}) / stat G v ≤ t₀ * (1 / b) := by
    rw [← Finset.sum_div, div_le_iff₀ hv]
    refine (Finset.sum_le_sum fun t _ => stat_sub_taken_le H.deg_pos (k * t₀ + t) v).trans ?_
    refine h3.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [div_mul_eq_mul_div, one_mul]
    refine div_le_div_of_nonneg_right ?_ h1.le
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans hL
  refine h5.trans ?_
  rw [Finset.sum_range_add]
  have h8 : 1 ≤ 1 / b := by rwa [le_div_iff₀ h1, one_mul]
  have h9 : (L + 2) / b = L / b + 1 / b + 1 / b := by ring
  have h10 : (t₀ : ℝ) * k ≤ t₀ * (L / b + 1 / b) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [h9, mul_add]
  linarith

end Hub

end Fixation

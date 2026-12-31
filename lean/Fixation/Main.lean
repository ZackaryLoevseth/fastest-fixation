import Fixation.Upper
import Fixation.Complete
import Fixation.Finite

/-!
Main statements.

The process (`bdStep`), the expected conditional fixation time (`fixationTime`) and the initial
distribution (`uniformStart`) are defined in `BD.lean`; the graph `H N` is defined in `Graph.lean`;
`⊤` is the complete graph.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

variable {N : ℕ}

/-! ### Theorem 1: equal fitness -/

/-- **Theorem 1, first half.**  At equal fitness there is an absolute constant `C` such that the
expected fixation time on `H_N` is at most `C N (ln N)⁵`, for every `N ≥ 3`, both for a uniformly
random starting vertex and for every single starting vertex. -/
theorem theorem_one : ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N →
    fixationTime (H N) 1 (uniformStart (Fin N)) ≤ ENNReal.ofReal (C * N * Real.log N ^ 5) ∧
    ∀ v, fixationTime (H N) 1 (Measure.dirac {v}) ≤ ENNReal.ofReal (C * N * Real.log N ^ 5) := by
  have h1 : ∀ N : ℕ, ∃ c : ℝ, 0 ≤ c ∧ (3 ≤ N →
      fixationTime (H N) 1 (uniformStart (Fin N)) ≤ ENNReal.ofReal (c * N * Real.log N ^ 5) ∧
      ∀ v, fixationTime (H N) 1 (Measure.dirac {v}) ≤ ENNReal.ofReal (c * N * Real.log N ^ 5)) := by
    intro N
    by_cases hN : 3 ≤ N
    swap
    · exact ⟨0, le_rfl, fun h => absurd h hN⟩
    have hne : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hG := H_connected (N := N) (by omega)
    have hV : 2 ≤ Fintype.card (Fin N) := by
      rw [Fintype.card_fin]
      omega
    have h0 : (0 : ℝ) < N * Real.log N ^ 5 := by
      have h2 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      have := Real.log_pos h2
      positivity
    set a : ℝ := (fixationTime (H N) 1 (uniformStart (Fin N))).toReal +
      ∑ v, (fixationTime (H N) 1 (Measure.dirac {v})).toReal with ha
    have hs : ∀ v ∈ (univ : Finset (Fin N)),
        0 ≤ (fixationTime (H N) 1 (Measure.dirac {v})).toReal := fun v _ => ENNReal.toReal_nonneg
    refine ⟨a / (N * Real.log N ^ 5), div_nonneg (add_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg hs)) h0.le, fun _ => ?_⟩
    rw [mul_assoc, div_mul_cancel₀ a h0.ne']
    refine ⟨?_, fun v => ?_⟩
    · rw [← ENNReal.ofReal_toReal (fixationTime_lt_top hG hV one_pos (uniformStart (Fin N))).ne]
      apply ENNReal.ofReal_le_ofReal
      linarith [Finset.sum_nonneg hs]
    · rw [← ENNReal.ofReal_toReal (fixationTime_lt_top hG hV one_pos (Measure.dirac {v})).ne]
      apply ENNReal.ofReal_le_ofReal
      have := Finset.single_le_sum hs (mem_univ v)
      linarith [ENNReal.toReal_nonneg (a := fixationTime (H N) 1 (uniformStart (Fin N)))]
  choose c hc0 hc using h1
  refine ⟨9600 + ∑ n ∈ range 12, c n, fun N hN => ?_⟩
  have hS : 0 ≤ ∑ n ∈ range 12, c n := Finset.sum_nonneg fun n _ => hc0 n
  have hl : 0 ≤ (N : ℝ) * Real.log N ^ 5 := by
    have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    positivity
  have key : ∀ {T : ℝ≥0∞} {b : ℝ}, T ≤ ENNReal.ofReal (b * N * Real.log N ^ 5) →
      b ≤ 9600 + ∑ n ∈ range 12, c n →
      T ≤ ENNReal.ofReal ((9600 + ∑ n ∈ range 12, c n) * N * Real.log N ^ 5) := by
    intro T b h h2
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 hl
  rcases Nat.lt_or_ge N 12 with h | h
  · have h2 : c N ≤ 9600 + ∑ n ∈ range 12, c n := by
      have := Finset.single_le_sum (fun n _ => hc0 n) (Finset.mem_range.2 h)
      linarith
    exact ⟨key (hc N hN).1 h2, fun v => key ((hc N hN).2 v) h2⟩
  · exact ⟨key (H_uniform_le_log h) (by linarith), fun v => key (H_single_le_log h v) (by linarith)⟩

/-- **Theorem 1, second half.**  At equal fitness the expected fixation time on the complete graph
is exactly `(N - 1)²`, for a uniformly random start and for every single starting vertex. -/
theorem theorem_one_complete (hN : 2 ≤ N) :
    fixationTime (⊤ : SimpleGraph (Fin N)) 1 (uniformStart (Fin N)) =
      ENNReal.ofReal (((N : ℝ) - 1) ^ 2) ∧
    ∀ v, fixationTime (⊤ : SimpleGraph (Fin N)) 1 (Measure.dirac {v}) =
      ENNReal.ofReal (((N : ℝ) - 1) ^ 2) := by
  have hV : 2 ≤ Fintype.card (Fin N) := by rwa [Fintype.card_fin]
  have h1 := top_uniform (V := Fin N) hV
  have h2 := top_single (V := Fin N) hV
  unfold NN at h1 h2
  rw [Fintype.card_fin] at h1 h2
  exact ⟨h1, h2⟩

/-- At equal fitness the expected fixation time on `H_N`, divided by that on the complete graph,
tends to 0. -/
theorem ratio_tendsto_zero :
    Tendsto (fun N : ℕ => fixationTime (H N) 1 (uniformStart (Fin N)) /
      fixationTime (⊤ : SimpleGraph (Fin N)) 1 (uniformStart (Fin N))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 19200 * (Real.log x ^ 5 / x)) atTop (𝓝 0) := by
    have h2 := (Real.isLittleO_pow_log_id_atTop (n := 5)).tendsto_div_nhds_zero
    simpa using h2.const_mul 19200
  have h2 := ENNReal.tendsto_ofReal (h1.comp tendsto_natCast_atTop_atTop)
  rw [ENNReal.ofReal_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 12] with N hN
  have hN' : (12 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : (0 : ℝ) < ((N : ℝ) - 1) ^ 2 := by
    have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    positivity
  rw [(theorem_one_complete (by omega)).1]
  refine (ENNReal.div_le_div_right (H_uniform_le_log hN) _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos h3]
  apply ENNReal.ofReal_le_ofReal
  have h4 : 0 ≤ Real.log N ^ 5 := pow_nonneg (Real.log_natCast_nonneg N) 5
  have hN0 : (0 : ℝ) < N := by linarith
  have h5 : 0 ≤ 4 * ((N : ℝ) - 1) ^ 2 - (N : ℝ) ^ 2 := by nlinarith
  have h6 : 19200 * (Real.log N ^ 5 / N) * ((N : ℝ) - 1) ^ 2 - 4800 * N * Real.log N ^ 5 =
      4800 * (Real.log N ^ 5 / N) * (4 * ((N : ℝ) - 1) ^ 2 - (N : ℝ) ^ 2) := by
    field_simp
    ring
  have h7 : 0 ≤ 4800 * (Real.log N ^ 5 / N) * (4 * ((N : ℝ) - 1) ^ 2 - (N : ℝ) ^ 2) :=
    mul_nonneg (by positivity) h5
  rw [Function.comp_apply, div_le_iff₀ h3]
  linarith

/-! ### The complete graph is not the fastest -/

/-- **The complete graph is not the fastest at equal fitness**: for every `N ≥ 2^35` the connected
graph `H_N` has a strictly smaller expected fixation time. -/
theorem complete_graph_not_fastest_neutral (hN : 2 ^ 35 ≤ N) :
    (H N).Connected ∧
    fixationTime (H N) 1 (uniformStart (Fin N)) <
      fixationTime (⊤ : SimpleGraph (Fin N)) 1 (uniformStart (Fin N)) := by
  have h12 : 12 ≤ N := le_trans (by norm_num) hN
  refine ⟨H_connected (by omega), ?_⟩
  rw [(theorem_one_complete (by omega)).1]
  refine (H_uniform_le h12).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ?_).2 (H_lt hN))
  have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  positivity

theorem top_connected (hN : 1 ≤ N) : (⊤ : SimpleGraph (Fin N)).Connected := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.connected_top

/-- An interval of fitness values from a property that holds near `r = 1`. -/
theorem exists_interval {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 (1 : ℝ), P r) :
    ∃ r₀ > (1 : ℝ), ∀ r ∈ Set.Ico 1 r₀, P r := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨1 + ε, by linarith, fun r hr => h1 ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hr.1, hr.2]

/-- **The complete graph is not the fastest for advantageous mutants**: for every `N ≥ 2^35` there
is an interval `[1, r₀)`, `r₀ > 1`, of fitness values for which the connected graph `H_N` has a
strictly smaller expected fixation time than the complete graph. -/
theorem complete_graph_not_fastest (hN : 2 ^ 35 ≤ N) :
    (H N).Connected ∧ ∃ r₀ > (1 : ℝ), ∀ r ∈ Set.Ico 1 r₀,
      fixationTime (H N) r (uniformStart (Fin N)) <
        fixationTime (⊤ : SimpleGraph (Fin N)) r (uniformStart (Fin N)) := by
  have h12 : 12 ≤ N := le_trans (by norm_num) hN
  obtain ⟨hc, h1⟩ := complete_graph_not_fastest_neutral hN
  refine ⟨hc, exists_interval ?_⟩
  have hne : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hV : 2 ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    omega
  have hH := H_hub h12
  have h2 := tendsto_fixationTime hH.deg_pos (uniformStart (Fin N)) hH.tendsto_unmerged
    (pos_uniform hH.deg_pos hH.tendsto_unmerged)
  have h3 := tendsto_fixationTime (top_degree_pos hV) (uniformStart (Fin N))
    (tendsto_unmerged_top hV) (pos_uniform (top_degree_pos hV) (tendsto_unmerged_top hV))
  exact h2.eventually_lt h3 h1

/-- The same for every pair of starting vertices, for `N ≥ 2^36`.  So the conclusion does not depend
on how the times from different starting vertices are averaged. -/
theorem complete_graph_not_fastest_every_start (hN : 2 ^ 36 ≤ N) :
    (H N).Connected ∧ ∃ r₀ > (1 : ℝ), ∀ r ∈ Set.Ico 1 r₀, ∀ v w : Fin N,
      fixationTime (H N) r (Measure.dirac {v}) <
        fixationTime (⊤ : SimpleGraph (Fin N)) r (Measure.dirac {w}) := by
  have h12 : 12 ≤ N := le_trans (by norm_num) hN
  refine ⟨H_connected (by omega), exists_interval ?_⟩
  have hV : 2 ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    omega
  have hH := H_hub h12
  refine eventually_all.2 fun v => eventually_all.2 fun w => ?_
  have hne : Nonempty (Fin N) := ⟨v⟩
  have h2 := tendsto_fixationTime hH.deg_pos (Measure.dirac {v}) hH.tendsto_unmerged
    (pos_single hH.deg_pos hH.tendsto_unmerged v)
  have h3 := tendsto_fixationTime (top_degree_pos hV) (Measure.dirac {w})
    (tendsto_unmerged_top hV) (pos_single (top_degree_pos hV) (tendsto_unmerged_top hV) w)
  refine h2.eventually_lt h3 ?_
  rw [(theorem_one_complete (by omega)).2 w]
  refine (H_single_le h12 v).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ?_).2 (H_lt' hN))
  have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  positivity

/-- The conjecture in its literal form: for every number `N ≥ 2` of vertices and every fitness
`r > 1`, no connected graph has a smaller expected fixation time than the complete graph. -/
def CompleteGraphFastest : Prop :=
  ∀ (N : ℕ) (r : ℝ), 2 ≤ N → 1 < r → ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
    G.Connected → fixationTime (⊤ : SimpleGraph (Fin N)) r (uniformStart (Fin N)) ≤
      fixationTime G r (uniformStart (Fin N))

theorem not_completeGraphFastest : ¬ CompleteGraphFastest := by
  intro h
  obtain ⟨hc, r₀, hr, h1⟩ := complete_graph_not_fastest (N := 2 ^ 35) le_rfl
  have h2 := h1 ((1 + r₀) / 2) ⟨by linarith, by linarith⟩
  exact absurd (h (2 ^ 35) ((1 + r₀) / 2) (by norm_num) (by linarith) (H (2 ^ 35)) hc) (not_le.2 h2)

end Fixation

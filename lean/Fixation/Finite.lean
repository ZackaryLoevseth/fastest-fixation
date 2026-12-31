import Fixation.Limit

/-!
On every connected graph and for every fitness `r > 0` the expected fixation time is finite, and
fixation has positive probability from every nonempty set of mutants.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem degree_pos_of_connected (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (u : V) :
    0 < G.degree u := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 hV
  exact hG.preconnected.degree_pos_of_nontrivial u

/-- From every nonempty set of mutants there is a positive probability of taking over within `k`
steps, as soon as `k` is at least the number of residents. -/
theorem taken_pos (hG : G.Connected) (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (k : ℕ)
    {X : Finset V} (hX : X.Nonempty) (hk : Fintype.card V ≤ #X + k) : 0 < taken G r k X := by
  have hne : Nonempty V := hG.nonempty
  induction k generalizing X with
  | zero =>
    have h1 : X = univ := by
      rw [← Finset.card_eq_iff_eq_univ]
      exact le_antisymm (Finset.card_le_univ X) (by omega)
    rw [h1, taken_univ hd hr]
    exact one_pos
  | succ k ih =>
    by_cases h1 : X = univ
    · rw [h1, taken_univ hd hr]
      exact one_pos
    obtain ⟨a, ha⟩ := hX
    obtain ⟨b, hb⟩ : ∃ b, b ∉ X := by
      by_contra h
      push Not at h
      exact h1 (Finset.eq_univ_iff_forall.2 h)
    obtain ⟨p⟩ := hG.preconnected a b
    obtain ⟨d, -, hu, hv⟩ := p.exists_boundary_dart (X : Set V) (by simpa using ha)
      (by simpa using hb)
    rw [Finset.mem_coe] at hu hv
    have h2 : taken G r (k + 1) X = bdOp G r (taken G r k) X := by
      unfold taken
      rw [Function.iterate_succ_apply']
    have h3 : ∀ u v, 0 ≤ fitR r X u / (∑ w, fitR r X w) * (G.degree u : ℝ)⁻¹ *
        taken G r k (replace X u v) := fun u v =>
      mul_nonneg (coef_nonneg hr X u) (taken_nonneg hr k _)
    rw [h2]
    refine Finset.sum_pos' (fun u _ => Finset.sum_nonneg fun v _ => h3 u v) ⟨d.fst, mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun v _ => h3 _ v) ⟨d.snd, ?_, ?_⟩
    · rw [SimpleGraph.mem_neighborFinset]
      exact d.adj
    · refine mul_pos (mul_pos (div_pos (fitR_pos hr X _)
        (Finset.sum_pos (fun w _ => fitR_pos hr X w) univ_nonempty))
        (inv_pos.2 (by exact_mod_cast hd _))) ?_
      have h4 : replace X d.fst d.snd = insert d.snd X := ite_eq_left hu
      rw [h4]
      refine ih (Finset.insert_nonempty _ _) ?_
      rw [Finset.card_insert_of_notMem hv]
      omega

theorem alive_add_taken_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (t : ℕ)
    (X : Finset V) : alive G r t X + taken G r t X ≤ 1 := by
  unfold alive taken
  rw [← Pi.add_apply ((bdOp G r)^[t] _) _ X, ← iter_add]
  refine (iter_mono hr t (g := fun _ => 1) (fun Y => ?_) X).trans (iter_const hd hr t 1 X).le
  rw [Pi.add_apply]
  by_cases h : Y = univ
  · rw [ite_eq_left (Or.inr h), ite_eq_left h]
    norm_num
  · rw [ite_eq_right h, add_zero]
    split_ifs <;> norm_num

/-- On a connected graph the process is absorbed with probability at least 1/2 within some fixed
number of steps, whatever the present state. -/
theorem exists_small_of_connected (hG : G.Connected) (hd : ∀ u, 0 < G.degree u) {r : ℝ}
    (hr : 0 < r) : ∃ t₁, 0 < t₁ ∧ ∀ X, alive G r t₁ X ≤ 1 / 2 := by
  have hne : Nonempty V := hG.nonempty
  have h1 : ∀ X, alive G r (Fintype.card V) X < 1 := by
    intro X
    rcases X.eq_empty_or_nonempty with rfl | hX
    · unfold alive
      rw [iter_empty hd hr, ite_eq_left (Or.inl rfl)]
      exact one_pos
    · have h2 := taken_pos hG hd hr (Fintype.card V) hX (by omega)
      linarith [alive_add_taken_le hd hr (Fintype.card V) X]
  obtain ⟨X₀, -, h2⟩ := Finset.exists_max_image univ (fun X => alive G r (Fintype.card V) X)
    ⟨∅, mem_univ _⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (h1 X₀)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · norm_num at hm
    · exact h
  refine ⟨m * Fintype.card V, Nat.mul_pos hm0 Fintype.card_pos, fun X => ?_⟩
  have h3 := alive_le_pow hd hr (alive_nonneg hr _ X₀) (fun X => h2 X (mem_univ X)) m 0 X
  exact h3.trans hm.le

/-- **On a connected graph the expected fixation time is finite**, for every fitness `r > 0` and
every initial distribution. -/
theorem fixationTime_lt_top (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r)
    (μ₀ : Measure (Finset V)) [IsProbabilityMeasure μ₀] : fixationTime G r μ₀ < ⊤ := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  obtain ⟨t₁, ht, h⟩ := exists_small_of_connected hG hd hr
  have h0 : 0 ≤ rho G μ₀ r :=
    (mean_nonneg fun X => taken_nonneg hr 0 X).trans (phi_le_rho hd μ₀ hr 0)
  rcases h0.eq_or_lt with h1 | h1
  · have h2 : chain (bdStep G r) μ₀ (reach univ) = 0 := by
      rw [measure_reach (bdStep_isProbabilityMeasure hd hr) (bdStep_absorbing hd hr univ (by simp))]
      refine le_antisymm (iSup_le fun t => ?_) bot_le
      rw [chain_at_univ hd hr, lintegral_eq_mean fun X => taken_nonneg hr t X]
      rw [ENNReal.ofReal_eq_zero.2 (h1 ▸ phi_le_rho hd μ₀ hr t)]
    unfold fixationTime
    rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h2, lintegral_zero_measure]
    exact ENNReal.zero_lt_top
  · rw [fixationTime_eq_tsum hd μ₀ hr ht h h1]
    exact ENNReal.ofReal_lt_top

/-- At equal fitness a mutant at `v` takes over with probability proportional to `1 / deg v`.
(Known; recorded as a check of the definitions.) -/
theorem fixation_probability [Nonempty V] (hd : ∀ u, 0 < G.degree u)
    (hlim : Tendsto (fun t => unmerged (evP G) move t univ) atTop (𝓝 0)) (v : V) :
    chain (bdStep G 1) (Measure.dirac {v}) (reach univ) = ENNReal.ofReal (stat G v) := by
  rw [measure_reach (bdStep_isProbabilityMeasure hd one_pos)
    (bdStep_absorbing hd one_pos univ (by simp))]
  simp_rw [chain_at_univ hd one_pos, lintegral_dirac]
  have h1 : Tendsto (fun t => taken G 1 t {v}) atTop (𝓝 (stat G v)) := by
    have h2 : Tendsto (fun t => stat G v - unmerged (evP G) move t univ) atTop (𝓝 (stat G v)) := by
      simpa using (tendsto_const_nhds (x := stat G v)).sub hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds
      (fun t => by have := stat_sub_taken_le hd t v; dsimp only; linarith) fun t => taken_le hd t v
  apply le_antisymm
  · exact iSup_le fun t => ENNReal.ofReal_le_ofReal (taken_le hd t v)
  · exact le_of_tendsto' (ENNReal.tendsto_ofReal h1)
      fun t => le_iSup (fun t => ENNReal.ofReal (taken G 1 t {v})) t

end Fixation

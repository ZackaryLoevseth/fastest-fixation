import Fixation.TopLower
import Fixation.OrderN
import Fixation.Rook

/-!
Fitness a little above 1.  For every `ε > 0` there is `r₁ > 1` such that for each fitness
`1 < r < r₁` and every large `N` some connected graph on `N` vertices has, from every starting
vertex, a mean time given fixation of at most `ε` times the value of the complete graph
(`complete_loses_near_one`).  `complete_loses_rate` is the same with a rate: the ratio is at most a
constant times `log log (1 / (r - 1)) / log (1 / (r - 1))`.

* `exists_gap`: the function of the number of mutants in the root.
* `fixationTime_iso`: the time does not depend on the names of the vertices.
* `fixationTime_uniform_le`: the start at a uniformly random vertex is a weighted mean of the starts
  at the single vertices.
* `Rook.exists_good`: sizes of the graph of `Fixation.Rook` for every large number of vertices.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

set_option linter.unusedSectionVars false

/-! ### The function of the number of mutants in the root -/

/-- For every small `a` there are steps `Δ` that pay for the growth of the number of mutants in the
root at fitness `1 + a`.  Their sum is `48 / a * log n` up to a constant. -/
theorem exists_gap {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : ∃ (C : ℝ) (n₀ : ℕ) (Δ : ℕ → ℝ), 0 ≤ C ∧
    (∀ k, 0 ≤ Δ k) ∧ (∀ k, Δ k ≤ (1 + a) * Δ (k + 1)) ∧
    (∀ δ, 0 ≤ δ → δ ≤ a / 192 → ∀ k : ℕ,
      2 ≤ ((k : ℝ) + 1) * (1 / 6 * ((1 + a) * Δ (k + 1) - Δ k) - δ * Δ k)) ∧
    (∀ δ, 0 ≤ δ → δ ≤ a / 192 → ∀ k : ℕ, n₀ ≤ k → δ * ((k : ℝ) + 1) * Δ k ≤ 1 / 2) ∧
    ∀ n : ℕ, 1 ≤ n → ∑ j ∈ range n, Δ j ≤ 48 / a * Real.log n + C := by
  obtain ⟨K, hK⟩ := exists_nat_ge (4 / a)
  have hKa : 4 ≤ a * K := by
    rw [div_le_iff₀ ha] at hK
    linarith
  have hK4 : (4 : ℝ) ≤ K := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
  set ϱ : ℝ := 1 - a / 4 with hϱ
  have hϱ0 : 0 < ϱ := by linarith
  have hϱ1 : ϱ < 1 := by linarith
  have hgain : 1 + a / 2 ≤ (1 + a) * ϱ := by
    rw [hϱ]
    nlinarith
  set B : ℝ := 30 / (a * ϱ ^ K) with hB
  have hB0 : 0 < B := by positivity
  -- the part with the powers is small for large `k`
  have hlim : Tendsto (fun k : ℕ => B * (((k : ℝ) + 1) * ϱ ^ k)) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one hϱ0.le hϱ1
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hϱ0.le hϱ1
    have h3 := (h1.add h2).const_mul B
    rw [add_zero, mul_zero] at h3
    refine h3.congr fun k => ?_
    ring
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually_le_const (show (0 : ℝ) < 48 by norm_num))
  have hpos : ∀ k : ℕ, (0 : ℝ) < k + K := fun k => by positivity
  refine ⟨48 / a + B * (4 / a), n₀, fun k => 48 / a / (k + K) + B * ϱ ^ k, by positivity,
    fun k => ?_, fun k => ?_, fun δ hδ hδ1 k => ?_, fun δ hδ hδ1 k hk => ?_, fun n hn => ?_⟩
  · have := hpos k
    positivity
  · have h1 := hpos k
    have h2 : 48 / a / (k + K) ≤ (1 + a) * (48 / a / (((k + 1 : ℕ) : ℝ) + K)) := by
      push_cast
      rw [← mul_div_assoc, div_le_div_iff₀ h1 (by linarith)]
      have h3 : (k : ℝ) + 1 + K ≤ (1 + a) * (k + K) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 48 / a)
      linarith
    have h3 : B * ϱ ^ k ≤ (1 + a) * (B * ϱ ^ (k + 1)) := by
      rw [pow_succ]
      have h4 := mul_le_mul_of_nonneg_left hgain (by positivity : 0 ≤ B * ϱ ^ k)
      have h5 : 0 ≤ B * ϱ ^ k * (a / 2) := by positivity
      linarith
    linarith
  · have h1 := hpos k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    set m : ℝ := (k : ℝ) + 1 + K with hm
    have hm1 : (k : ℝ) + K = m - 1 := by rw [hm]; ring
    have hm0 : 0 < m := by linarith
    have hmK : 4 ≤ a * (m - 1) := by
      rw [← hm1]
      nlinarith
    -- the harmonic part
    have p1 : 11 / 2 / m ≤ 1 / 6 * ((1 + a) * (48 / a / m) - 48 / a / (m - 1)) -
        δ * (48 / a / (m - 1)) := by
      have h2 : 0 < m - 1 := by linarith
      have h3 : δ * (48 / a / (m - 1)) ≤ 1 / 2 / m := by
        have h4 : δ * (48 / a / (m - 1)) ≤ a / 192 * (48 / a / (m - 1)) := by gcongr
        have h5 : a / 192 * (48 / a / (m - 1)) = 1 / 4 / (m - 1) := by
          field_simp
          norm_num
        have h6 : 1 / 4 / (m - 1) ≤ 1 / 2 / m := by
          rw [div_le_div_iff₀ h2 hm0]
          linarith
        linarith
      have h4 : (1 + a) * (48 / a / m) - 48 / a / (m - 1) = 36 / m +
          (12 * (a * (m - 1)) - 48) / (a * m * (m - 1)) := by
        field_simp
        ring
      have h5 : 0 ≤ (12 * (a * (m - 1)) - 48) / (a * m * (m - 1)) :=
        div_nonneg (by linarith) (by positivity)
      rw [h4]
      have h6 : 1 / 6 * (36 / m) = 6 / m := by ring
      have h7 : 11 / 2 / m = 6 / m - 1 / 2 / m := by ring
      linarith
    -- the part with the powers
    have p2 : 15 / 192 * (a * (B * ϱ ^ k)) ≤ 1 / 6 * ((1 + a) * (B * ϱ ^ (k + 1)) - B * ϱ ^ k) -
        δ * (B * ϱ ^ k) := by
      rw [pow_succ]
      have h2 : 0 ≤ B * ϱ ^ k := by positivity
      have h3 := mul_le_mul_of_nonneg_left hgain h2
      have h4 := mul_le_mul_of_nonneg_right hδ1 h2
      linarith
    have q1 : 0 ≤ 11 / 2 / m := by positivity
    have q2 : 0 ≤ 15 / 192 * (a * (B * ϱ ^ k)) := by positivity
    have h2 : 2 ≤ ((k : ℝ) + 1) * (11 / 2 / m + 15 / 192 * (a * (B * ϱ ^ k))) := by
      rcases le_or_gt K (k + 1) with h3 | h3
      · have h4 : (K : ℝ) ≤ k + 1 := by exact_mod_cast h3
        have h5 : 2 ≤ ((k : ℝ) + 1) * (11 / 2 / m) := by
          rw [← mul_div_assoc, le_div_iff₀ hm0]
          linarith
        have h6 : 0 ≤ ((k : ℝ) + 1) * (15 / 192 * (a * (B * ϱ ^ k))) := by positivity
        linarith
      · have h4 : ϱ ^ K ≤ ϱ ^ k := pow_le_pow_of_le_one hϱ0.le hϱ1.le (by omega)
        have h5 : 30 ≤ a * (B * ϱ ^ k) := by
          have h6 : a * (B * ϱ ^ K) = 30 := by
            rw [hB]
            field_simp
          rw [← h6]
          gcongr
        have h6 : 2 ≤ 11 / 2 / m + 15 / 192 * (a * (B * ϱ ^ k)) := by linarith
        nlinarith
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have e1 : ((k + 1 : ℕ) : ℝ) + K = m := by push_cast; ring
    beta_reduce
    rw [e1, hm1]
    linarith
  · have h1 := hpos k
    have h2 := hn₀ k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h3 : δ * ((k : ℝ) + 1) * (48 / a / (k + K)) ≤ 1 / 4 := by
      have h4 : δ * ((k : ℝ) + 1) * (48 / a / (k + K)) ≤
          a / 192 * ((k : ℝ) + 1) * (48 / a / (k + K)) := by gcongr
      have h5 : a / 192 * ((k : ℝ) + 1) * (48 / a / (k + K)) = 1 / 4 * ((k + 1) / (k + K)) := by
        field_simp
        norm_num
      have h6 : ((k : ℝ) + 1) / (k + K) ≤ 1 := (div_le_one h1).2 (by linarith)
      linarith
    have h4 : δ * ((k : ℝ) + 1) * (B * ϱ ^ k) ≤ 1 / 4 := by
      have h5 : 0 ≤ B * (((k : ℝ) + 1) * ϱ ^ k) := by positivity
      have h6 : δ ≤ 1 / 192 := by linarith
      have h7 := mul_le_mul_of_nonneg_right h6 h5
      linarith
    linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ j ∈ range n, 48 / a / ((j : ℝ) + K) ≤ 48 / a * (1 + Real.log n) := by
      have h2 : ∑ j ∈ range n, 48 / a / ((j : ℝ) + K) ≤
          48 / a * ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [div_eq_mul_inv]
        gcongr
        linarith
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h3 : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ := by
        unfold harmonic
        push_cast
        rfl
      rw [← h3]
      exact harmonic_le_one_add_log n
    have h2 : ∑ j ∈ range n, ϱ ^ j ≤ 4 / a := by
      have h3 : ∀ k : ℕ, ∑ j ∈ range k, ϱ ^ j ≤ 4 / a - 4 / a * ϱ ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have h4 : 4 / a * (ϱ ^ k * ϱ) = 4 / a * ϱ ^ k - ϱ ^ k := by
            have h5 : 4 / a * ϱ = 4 / a - 1 := by
              rw [hϱ]
              field_simp
            linear_combination ϱ ^ k * h5
          linarith
      have h4 : 0 ≤ 4 / a * ϱ ^ n := by positivity
      linarith [h3 n]
    have h3 := mul_le_mul_of_nonneg_left h2 hB0.le
    linarith

/-! ### Relabelling the vertices, and the start at a random vertex -/

section relabel

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {K : SimpleGraph W} [DecidableRel K.Adj]

theorem iter_bdOp_iso (σ : V ≃ W) (hσ : ∀ u v, K.Adj (σ u) (σ v) ↔ G.Adj u v) (r : ℝ) (t : ℕ)
    {f : Finset W → ℝ} {g : Finset V → ℝ} (h : ∀ Y, f (Y.map σ.toEmbedding) = g Y)
    (X : Finset V) : (bdOp K r)^[t] f (X.map σ.toEmbedding) = (bdOp G r)^[t] g X := by
  induction t generalizing f g with
  | zero => exact h X
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ih fun Y => ?_
    rw [bdOp_iso σ hσ]
    congr 1
    exact funext h

theorem fix_iso (σ : V ≃ W) (hσ : ∀ u v, K.Adj (σ u) (σ v) ↔ G.Adj u v) (r : ℝ)
    (X : Finset V) : fix K r (X.map σ.toEmbedding) = fix G r X := by
  unfold fix
  refine iSup_congr fun t => ?_
  unfold taken
  refine iter_bdOp_iso σ hσ r t (fun Y => ?_) X
  have h2 : Y.map σ.toEmbedding = univ ↔ Y = univ := by
    rw [← Finset.map_univ_equiv σ, Finset.map_inj]
  simp only [h2]

/-- **The time given fixation does not depend on the names of the vertices.** -/
theorem fixationTime_iso (σ : V ≃ W) (hσ : ∀ u v, K.Adj (σ u) (σ v) ↔ G.Adj u v)
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r) {v : V}
    (h : 0 < fix G r {v}) : fixationTime K r (Measure.dirac {σ v}) =
      fixationTime G r (Measure.dirac {v}) := by
  have hK : K.Connected := by
    let e : G ≃g K := ⟨σ, hσ _ _⟩
    exact e.connected_iff.1 hG
  have hV' : 2 ≤ Fintype.card W := by rwa [← Fintype.card_congr σ]
  have h1 : ({σ v} : Finset W) = ({v} : Finset V).map σ.toEmbedding := by
    rw [Finset.map_singleton]
    rfl
  have h2 : 0 < fix K r {σ v} := by
    rw [h1, fix_iso σ hσ]
    exact h
  rw [(fixationTime_eq_sum hK hV' hr (μ₀ := Measure.dirac {σ v}) (by rwa [mean_dirac])).2,
    (fixationTime_eq_sum hG hV hr (μ₀ := Measure.dirac {v}) (by rwa [mean_dirac])).2]
  simp only [mean_dirac]
  rw [h1, fix_iso σ hσ]
  congr 2
  refine tsum_congr fun t => iter_bdOp_iso σ hσ r t (fun Y => ?_) _
  have h3 : Y.map σ.toEmbedding = ∅ ↔ Y = ∅ := Finset.map_eq_empty
  have h4 : Y.map σ.toEmbedding = univ ↔ Y = univ := by
    rw [← Finset.map_univ_equiv σ, Finset.map_inj]
  unfold inside
  simp only [h3, h4, fix_iso σ hσ]

/-- The mean over all runs that take over, from a uniformly random vertex, is a weighted mean of
the times for the single vertices. -/
theorem fixationTime_uniform_le (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r)
    (hf : ∀ v, 0 < fix G r {v}) {c : ℝ≥0∞}
    (h : ∀ v, fixationTime G r (Measure.dirac {v}) ≤ c) :
    fixationTime G r (uniformStart V) ≤ c := by
  have hne : Nonempty V := hG.nonempty
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact le_top
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h0 : 0 < mean (uniformStart V) (fix G r) := by
    rw [mean_uniform (V := V)]
    exact mul_pos (inv_pos.2 hN) (Finset.sum_pos (fun v _ => hf v) univ_nonempty)
  have h1 : ∀ v, Summable (fun t => (bdOp G r)^[t] (inside (fix G r)) {v}) ∧
      ∑' t, (bdOp G r)^[t] (inside (fix G r)) {v} ≤ c.toReal * fix G r {v} := by
    intro v
    have h2 := fixationTime_eq_sum hG hV hr (μ₀ := Measure.dirac {v})
      (by rw [mean_dirac]; exact hf v)
    simp only [mean_dirac] at h2
    refine ⟨h2.1, ?_⟩
    have h3 := h v
    rw [h2.2, ENNReal.ofReal_le_iff_le_toReal hc, div_le_iff₀ (hf v)] at h3
    exact h3
  rw [(fixationTime_eq_sum hG hV hr (μ₀ := uniformStart V) h0).2,
    ENNReal.ofReal_le_iff_le_toReal hc, div_le_iff₀ h0]
  simp only [mean_uniform]
  have h2 : ∑' t, ∑ v, (bdOp G r)^[t] (inside (fix G r)) {v} =
      ∑ v, ∑' t, (bdOp G r)^[t] (inside (fix G r)) {v} :=
    Summable.tsum_finsetSum fun v _ => (h1 v).1
  rw [tsum_mul_left, h2, mul_left_comm, Finset.mul_sum _ _ c.toReal]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => (h1 v).2) (by positivity)

end relabel

/-! ### The sizes for a given number of vertices -/

namespace Rook

open Tower (Vert lev card_vert)

/-- The number of vertices with the smallest sink that is allowed. -/
def size (A q₀ t l : ℕ) : ℕ := side A q₀ t l * side A q₀ t l * ∑ j ∈ range (l + 2), A ^ j +
  (A * q₀) ^ 2 * (A ^ l * block q₀ t l l)

theorem le_side {A q₀ t l : ℕ} (hA : 1 ≤ A) (hq : 1 ≤ q₀) : t ≤ side A q₀ t l := by
  unfold side unit
  have h1 : 0 < (q₀ ^ 2) ^ l := by positivity
  calc t = 1 * t * 1 := by ring
    _ ≤ (q₀ ^ 2) ^ l * t * A := Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) hA

theorem le_size {A q₀ t l : ℕ} (hA : 1 ≤ A) (hq : 1 ≤ q₀) (ht : 1 ≤ t) : t ≤ size A q₀ t l := by
  have h1 := le_side (t := t) (l := l) hA hq
  have h2 : 1 ≤ ∑ j ∈ range (l + 2), A ^ j := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => A ^ j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega : 0 < l + 2)))
    simp
  have h3 : 1 ≤ side A q₀ t l := ht.trans h1
  unfold size
  refine le_trans ?_ (Nat.le_add_right _ _)
  calc t = t * 1 * 1 := by ring
    _ ≤ side A q₀ t l * side A q₀ t l * ∑ j ∈ range (l + 2), A ^ j :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h3) h2

theorem lt_size {A q₀ t l : ℕ} (hA : 2 ≤ A) (hq : 1 ≤ q₀) (ht : 1 ≤ t) : l < size A q₀ t l := by
  have h1 := le_side (t := t) (l := l) (by omega : 1 ≤ A) hq
  have h2 : l < ∑ j ∈ range (l + 2), A ^ j := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => A ^ j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega : l < l + 2)))
    exact Nat.lt_pow_self (by omega)
  have h3 : 1 ≤ side A q₀ t l := ht.trans h1
  unfold size
  refine lt_of_lt_of_le h2 (le_trans ?_ (Nat.le_add_right _ _))
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos h3 h3)

/-- **Sizes for every large number of vertices.**  The number of levels is chosen first, then the
length of the blocks, and the rest goes to the sink. -/
theorem exists_good {A q₀ m₀ t₀ N : ℕ} (hA : 2 ≤ A) (hq : 24 ≤ q₀)
    (ht₀ : t₀ = 18 * (A * q₀) + 6 * q₀ ^ 3 + 3 * q₀ + m₀) (hN : size A q₀ t₀ 1 ≤ N) :
    ∃ t l s, Good A q₀ t l s ∧
      Fintype.card (Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s) = N ∧
      m₀ ≤ side A q₀ t l * side A q₀ t l ∧
      side A q₀ t l * side A q₀ t l ≤
        q₀ ^ (4 * (l + 1)) * (2 * t₀ ^ 2 * A ^ 3 + (A * q₀) ^ 2 * t₀) ∧ A ^ (l + 1) ≤ N := by
  have ht1 : 1 ≤ t₀ := by omega
  have hq1 : 1 ≤ q₀ := by omega
  have hA1 : 1 ≤ A := by omega
  -- the number of levels
  set l := Nat.findGreatest (fun l => size A q₀ t₀ l ≤ N) N with hl
  have hN1 : 1 ≤ N := (lt_size hA hq1 ht1).le.trans hN
  have hl1 : 1 ≤ l := Nat.le_findGreatest hN1 hN
  have hl2 : size A q₀ t₀ l ≤ N :=
    Nat.findGreatest_spec (P := fun l => size A q₀ t₀ l ≤ N) hN1 hN
  have hl3 : N < size A q₀ t₀ (l + 1) := by
    by_contra h
    have h1 : size A q₀ t₀ (l + 1) ≤ N := not_lt.1 h
    exact Nat.findGreatest_is_greatest (P := fun l => size A q₀ t₀ l ≤ N) (Nat.lt_succ_self l)
      ((lt_size hA hq1 ht1).le.trans h1) h1
  -- the length of the blocks
  set t := Nat.findGreatest (fun t => size A q₀ t l ≤ N) N with ht
  have hN2 : t₀ ≤ N := (le_size hA1 hq1 ht1).trans hl2
  have ht2 : t₀ ≤ t := Nat.le_findGreatest hN2 hl2
  have ht3 : size A q₀ t l ≤ N :=
    Nat.findGreatest_spec (P := fun t => size A q₀ t l ≤ N) hN2 hl2
  have ht4 : N < size A q₀ (t + 1) l := by
    by_contra h
    have h1 : size A q₀ (t + 1) l ≤ N := not_lt.1 h
    exact Nat.findGreatest_is_greatest (P := fun t => size A q₀ t l ≤ N) (Nat.lt_succ_self t)
      ((le_size hA1 hq1 (by omega)).trans h1) h1
  have ht5 : 1 ≤ t := ht1.trans ht2
  clear_value l t
  set n := side A q₀ t l * side A q₀ t l with hn
  set σ := ∑ j ∈ range (l + 2), A ^ j with hσ
  have hside : t ≤ side A q₀ t l := le_side hA1 hq1
  have hn1 : t ≤ n := by
    rw [hn]
    calc t = t * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul hside (ht5.trans hside)
  have hσ1 : A ^ (l + 1) ≤ σ := Finset.single_le_sum (f := fun j => A ^ j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : l + 1 < l + 2))
  have hσ2 : ∀ k, ∑ j ∈ range (k + 1), A ^ j ≤ 2 * A ^ k := by
    intro k
    have := (Tower.sum_pow_le (a := (A : ℝ)) (by exact_mod_cast hA) k).1
    exact_mod_cast this
  have hs : n * σ + (A * q₀) ^ 2 * (A ^ l * block q₀ t l l) ≤ N := ht3
  refine ⟨t, l, N - n * σ, ⟨hA1, hq, ht5, hl1, by omega, ?_⟩, ?_, by omega, ?_, ?_⟩
  · obtain ⟨s, hs1⟩ : ∃ s, N = n * σ + s := ⟨N - n * σ, by omega⟩
    have h1 : N - n * σ = s := by omega
    rw [h1, ← hn]
    have h2 : s ≤ (q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ l *
        (2 * A ^ 3 * (2 * t + 1) + (A * q₀) ^ 2 * (t + 1)) := by
      have h3 : n * σ + s < size A q₀ (t + 1) l := by rwa [← hs1]
      have h4 : size A q₀ (t + 1) l = n * σ +
          ((q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ 2 * (2 * t + 1) * σ +
            (q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ l * ((A * q₀) ^ 2 * (t + 1))) := by
        rw [hn]
        unfold size side block unit
        rw [← hσ]
        ring
      have h5 : (q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ 2 * (2 * t + 1) * σ ≤
          (q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ 2 * (2 * t + 1) * (2 * A ^ (l + 1)) :=
        Nat.mul_le_mul_left _ (hσ2 (l + 1))
      have h6 : (q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ 2 * (2 * t + 1) * (2 * A ^ (l + 1)) =
          (q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ l * (2 * A ^ 3 * (2 * t + 1)) := by ring
      rw [Nat.mul_add]
      omega
    have h7 : 3 * (A * q₀) * (2 * A ^ 3 * (2 * t + 1) + (A * q₀) ^ 2 * (t + 1) + t) ≤
        t * t * A ^ 3 := by
      have h8 : 2 * A ^ 3 * (2 * t + 1) ≤ 2 * A ^ 3 * (3 * t) := Nat.mul_le_mul_left _ (by omega)
      have h9 : (A * q₀) ^ 2 * (t + 1) ≤ (A * q₀) ^ 2 * (2 * t) := Nat.mul_le_mul_left _ (by omega)
      have h10 : 3 * (A * q₀) * (6 * A ^ 3 + 2 * (A * q₀) ^ 2 + 1) ≤ t * A ^ 3 := by
        have h11 : t₀ * A ^ 3 ≤ t * A ^ 3 := Nat.mul_le_mul_right _ ht2
        have h12 : (18 * (A * q₀) + 6 * q₀ ^ 3 + 3 * q₀) * A ^ 3 ≤ t₀ * A ^ 3 :=
          Nat.mul_le_mul_right _ (by omega)
        have h13 : 3 * q₀ * A ≤ 3 * q₀ * A ^ 3 :=
          Nat.mul_le_mul_left _ (by
            calc A = A ^ 1 := (pow_one A).symm
              _ ≤ A ^ 3 := Nat.pow_le_pow_right hA1 (by norm_num))
        calc 3 * (A * q₀) * (6 * A ^ 3 + 2 * (A * q₀) ^ 2 + 1)
            = 18 * (A * q₀) * A ^ 3 + 6 * q₀ ^ 3 * A ^ 3 + 3 * q₀ * A := by ring
          _ ≤ 18 * (A * q₀) * A ^ 3 + 6 * q₀ ^ 3 * A ^ 3 + 3 * q₀ * A ^ 3 := by omega
          _ = (18 * (A * q₀) + 6 * q₀ ^ 3 + 3 * q₀) * A ^ 3 := by ring
          _ ≤ _ := h12.trans h11
      calc 3 * (A * q₀) * (2 * A ^ 3 * (2 * t + 1) + (A * q₀) ^ 2 * (t + 1) + t)
          ≤ 3 * (A * q₀) * (2 * A ^ 3 * (3 * t) + (A * q₀) ^ 2 * (2 * t) + t) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = t * (3 * (A * q₀) * (6 * A ^ 3 + 2 * (A * q₀) ^ 2 + 1)) := by ring
        _ ≤ t * (t * A ^ 3) := Nat.mul_le_mul_left _ h10
        _ = _ := by ring
    have h8 : A ^ l * block q₀ t l l = (q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ l * t := by
      unfold block unit
      ring
    have h9 : n * A ^ (l + 1) = (q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ l * (t * t * A ^ 3) := by
      rw [hn]
      unfold side unit
      ring
    rw [h8, h9]
    calc 3 * (A * q₀) * (s + (q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ l * t)
        ≤ 3 * (A * q₀) * ((q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ l *
            (2 * A ^ 3 * (2 * t + 1) + (A * q₀) ^ 2 * (t + 1)) +
              (q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ l * t) := Nat.mul_le_mul_left _ (by omega)
      _ = (q₀ ^ 2) ^ l * (q₀ ^ 2) ^ l * A ^ l *
            (3 * (A * q₀) * (2 * A ^ 3 * (2 * t + 1) + (A * q₀) ^ 2 * (t + 1) + t)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h7
  · rw [card_vert, ← hn, ← hσ]
    omega
  · have h1 : n * A ^ (l + 1) ≤ n * σ := Nat.mul_le_mul_left _ hσ1
    have h2 : size A q₀ t₀ (l + 1) ≤
        q₀ ^ (4 * (l + 1)) * (2 * t₀ ^ 2 * A ^ 3 + (A * q₀) ^ 2 * t₀) * A ^ (l + 1) := by
      have h3 : side A q₀ t₀ (l + 1) * side A q₀ t₀ (l + 1) * ∑ j ∈ range (l + 1 + 2), A ^ j ≤
          side A q₀ t₀ (l + 1) * side A q₀ t₀ (l + 1) * (2 * A ^ (l + 1 + 1)) :=
        Nat.mul_le_mul_left _ (hσ2 (l + 1 + 1))
      have h4 : side A q₀ t₀ (l + 1) * side A q₀ t₀ (l + 1) * (2 * A ^ (l + 1 + 1)) +
          (A * q₀) ^ 2 * (A ^ (l + 1) * block q₀ t₀ (l + 1) (l + 1)) =
          q₀ ^ (4 * (l + 1)) * (2 * t₀ ^ 2 * A ^ 3 + (A * q₀) ^ 2 * t₀) * A ^ (l + 1) := by
        have h5 : q₀ ^ (4 * (l + 1)) = (q₀ ^ 2) ^ (l + 1) * (q₀ ^ 2) ^ (l + 1) := by
          rw [← pow_add, ← pow_mul]
          congr 1
          ring
        rw [h5]
        unfold side block unit
        ring
      unfold size
      omega
    have h3 : n * A ^ (l + 1) ≤
        q₀ ^ (4 * (l + 1)) * (2 * t₀ ^ 2 * A ^ 3 + (A * q₀) ^ 2 * t₀) * A ^ (l + 1) := by omega
    exact Nat.le_of_mul_le_mul_right h3 (by positivity)
  · calc A ^ (l + 1) ≤ σ := hσ1
      _ = 1 * σ := (one_mul _).symm
      _ ≤ n * σ := Nat.mul_le_mul_right _ (by omega)
      _ ≤ N := by omega

end Rook

/-! ### The bound for one member of the family -/

namespace Rook

open Tower (Vert lev)

/-- The logarithms that occur, in terms of the logarithm of the number of vertices. -/
theorem log_bounds {A q₀ l n c N : ℕ} {γ : ℝ} (hA : 2 ≤ A) (hq : 24 ≤ q₀) (hn : 1 ≤ n) (hc : 1 ≤ c)
    (hγ : 4 * Real.log q₀ ≤ γ * Real.log A) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (h1 : n ≤ q₀ ^ (4 * (l + 1)) * c) (h2 : A ^ (l + 1) ≤ N) :
    Real.log n ≤ γ * Real.log N + Real.log c ∧
      Real.log (((A : ℝ) * q₀) ^ (l + 2)) ≤ 2 * Real.log N + 2 * Real.log A := by
  have hA0 : (0 : ℝ) < A := by positivity
  have hq0 : (0 : ℝ) < q₀ := by positivity
  have hc0 : (0 : ℝ) < c := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hlA : 0 ≤ Real.log A := Real.log_natCast_nonneg A
  have hlq : 0 ≤ Real.log q₀ := Real.log_natCast_nonneg q₀
  have h3 : ((l : ℝ) + 1) * Real.log A ≤ Real.log N := by
    have h4 : Real.log ((A : ℝ) ^ (l + 1)) ≤ Real.log N :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2)
    rw [Real.log_pow] at h4
    push_cast at h4
    exact h4
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  constructor
  · have h4 : Real.log n ≤ Real.log ((q₀ : ℝ) ^ (4 * (l + 1)) * c) :=
      Real.log_le_log hn0 (by exact_mod_cast h1)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h4
    push_cast at h4
    have h5 := mul_le_mul_of_nonneg_left hγ (by linarith : 0 ≤ (l : ℝ) + 1)
    have h6 := mul_le_mul_of_nonneg_left h3 hγ0
    linarith
  · rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)]
    push_cast
    have h4 : Real.log q₀ ≤ Real.log A := by
      have := mul_le_mul_of_nonneg_right hγ1 hlA
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ (l : ℝ) + 2)
    linarith

/-- **The time given fixation on one member of the family**, from every starting vertex. -/
theorem Good.fixationTime_le {A q₀ t l s : ℕ} (H : Good A q₀ t l s) {a C : ℝ} {n₀ : ℕ} {Δ : ℕ → ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (h48 : 48 ≤ a * (A * q₀)) (h72 : 72 * (a * A) ≤ 1)
    (hΔ : ∀ k, 0 ≤ Δ k) (g1 : ∀ k, Δ k ≤ (1 + a) * Δ (k + 1))
    (g2 : ∀ δ, 0 ≤ δ → δ ≤ a / 192 → ∀ k : ℕ,
      2 ≤ ((k : ℝ) + 1) * (1 / 6 * ((1 + a) * Δ (k + 1) - Δ k) - δ * Δ k))
    (g3 : ∀ δ, 0 ≤ δ → δ ≤ a / 192 → ∀ k : ℕ, n₀ ≤ k → δ * ((k : ℝ) + 1) * Δ k ≤ 1 / 2)
    (g4 : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ range n, Δ j ≤ 48 / a * Real.log n + C)
    {n N : ℕ} (hn : side A q₀ t l * side A q₀ t l = n) (hn₀ : 2 * n₀ + 2 ≤ n)
    (hN : Fintype.card (Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s) = N)
    {γ c : ℝ} (hγ : 0 ≤ γ) (hl1 : Real.log n ≤ γ * Real.log N + c)
    (hl2 : Real.log (((A : ℝ) * q₀) ^ (l + 2)) ≤ 2 * Real.log N + 2 * Real.log A)
    (v : Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s) :
    fixationTime (G A q₀ t l s) (1 + a) (Measure.dirac {v}) ≤ ENNReal.ofReal
      (2 * N * ((72 * γ / a + 24 * A * (3 + γ)) * Real.log N +
        (72 * c / a + 48 / a + 24 * A * (2 + c + 2 * Real.log A) + C))) := by
  have hA := H.A_pos
  have hq := H.q_ge
  have hw := H.w_ge
  have hw0 := H.w_pos
  have hn1 : 1 ≤ n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hV : 2 ≤ Fintype.card (Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s) := by
    rw [Tower.card_vert, hn]
    have h1 : 1 ≤ ∑ j ∈ range (l + 2), A ^ j := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => A ^ j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega : 0 < l + 2)))
      simp
    have h2 := Nat.mul_le_mul_left n h1
    omega
  have hN1 : 1 ≤ N := by omega
  -- the inflow into the root
  have hδ0 : (0 : ℝ) ≤ ((A : ℝ) * q₀ ^ 2)⁻¹ := by positivity
  have hδ1 : ((A : ℝ) * q₀ ^ 2)⁻¹ ≤ a / 192 := by
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ ha]
    nlinarith
  have hκ : 12 * a ≤ (6 * (A : ℝ))⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (by positivity), ← one_div, le_div_iff₀ (by positivity)]
    linarith
  have h1 := (H.core h48).fixationTime_le H.connected hV ha ha1 (by norm_num) (by norm_num) hκ hΔ g1
    (fun k _ => g2 _ hδ0 hδ1 k) (fun k hk _ => g3 _ hδ0 hδ1 k (by
      rw [card_root, hn] at hk
      omega)) v
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [card_root, hN]
  -- the logarithms
  have hW := H.weight_le
  set W := ∑ v : Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s,
    ((A : ℝ) * q₀) ^ (l + 2 - lev v) with hWdef
  set P := ((A : ℝ) * q₀) ^ (l + 2) with hP
  rw [hn] at hW ⊢
  have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    linarith
  have k1 : Real.log (1 + W / P) ≤ 2 + Real.log n := by
    have h2 : 1 + W / P ≤ 4 * n := by
      have h3 : W / P ≤ 3 * n := by
        rw [div_le_iff₀ (by linarith)]
        exact hW
      linarith
    have h3 : 0 ≤ W / P := by positivity
    have h4 := Real.log_le_log (by linarith) h2
    rw [Real.log_mul (by norm_num) (by linarith)] at h4
    linarith
  have k2 : Real.log (1 + W) ≤ 2 + Real.log n + (2 * Real.log N + 2 * Real.log A) := by
    have h2 : 1 + W ≤ 4 * n * P := by
      have h3 : 1 ≤ (n : ℝ) * P := by nlinarith
      linarith
    have h4 := Real.log_le_log (by linarith) h2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by linarith)]
      at h4
    linarith
  have k3 := g4 n hn1
  have e1 : 4 / (1 / 6 * a) = 24 / a := by
    field_simp
    norm_num
  have e2 : 4 / (6 * (A : ℝ))⁻¹ = 24 * A := by
    rw [div_inv_eq_mul]
    ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h24 : 0 ≤ 24 / a := by positivity
  have h2 := mul_le_mul_of_nonneg_left (k1.trans (add_le_add_right hl1 2)) h24
  have h3 := mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ 48 / a)
  have h4 : Real.log (1 + W) ≤ 2 + (γ * Real.log N + c) + (2 * Real.log N + 2 * Real.log A) := by
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 24 * (A : ℝ))
  have e3 : (72 * γ / a + 24 * A * (3 + γ)) * Real.log N +
      (72 * c / a + 48 / a + 24 * A * (2 + c + 2 * Real.log A) + C) =
      24 / a * (2 + (γ * Real.log N + c)) +
        24 * A * (2 + (γ * Real.log N + c) + (2 * Real.log N + 2 * Real.log A)) +
        (48 / a * (γ * Real.log N + c) + C) + 24 * A * Real.log N := by ring
  rw [e3]
  linarith

end Rook

/-! ### The theorem -/

/-- **The comparison for one fitness `1 + a`.**  The numbers `A`, `q₀` and `γ` are at our choice,
and the ratio of the times is at most `ε` for every large number of vertices. -/
theorem exists_faster {a ε γ : ℝ} {A q₀ : ℕ} (ha : 0 < a) (ha1 : a ≤ 1) (hA : 2 ≤ A) (hq : 24 ≤ q₀)
    (h48 : 48 ≤ a * (A * q₀)) (h72 : 72 * (a * A) ≤ 1) (hγ : 4 * Real.log q₀ ≤ γ * Real.log A)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hP1 : 576 * γ + 192 * (a * A) * (3 + γ) ≤ ε / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj), G.Connected ∧
        (∀ v, fixationTime G (1 + a) (Measure.dirac {v}) ≤
          ENNReal.ofReal ε * fixationTime (⊤ : SimpleGraph (Fin N)) (1 + a)
            (uniformStart (Fin N))) ∧
        fixationTime G (1 + a) (uniformStart (Fin N)) ≤
          ENNReal.ofReal ε * fixationTime (⊤ : SimpleGraph (Fin N)) (1 + a)
            (uniformStart (Fin N)) := by
  have hA0 : (0 : ℝ) < A := by positivity
  -- the constants that depend on the fitness
  obtain ⟨C, n₀, Δ, -, hΔ, g1, g2, g3, g4⟩ := exists_gap ha ha1
  set t₀ := 18 * (A * q₀) + 6 * q₀ ^ 3 + 3 * q₀ + (2 * n₀ + 2) with ht₀
  set c : ℕ := 2 * t₀ ^ 2 * A ^ 3 + (A * q₀) ^ 2 * t₀ with hc
  have hc1 : 1 ≤ c := by
    have : 0 < t₀ := by omega
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / a)
  have hM1 : 1 ≤ a * M := by
    rw [div_le_iff₀ ha] at hM
    linarith
  set P : ℝ := 72 * γ / a + 24 * A * (3 + γ) with hP
  set D : ℝ := 72 * Real.log c / a + 48 / a + 24 * A * (2 + Real.log c + 2 * Real.log A) + C with hD
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (Real.exp (16 * a * D / ε + 2 * Real.log (M + 1)))
  refine ⟨max (Rook.size A q₀ t₀ 1) (max (M + 1) N₁), fun N hN => ?_⟩
  have hN1 : Rook.size A q₀ t₀ 1 ≤ N := (le_max_left _ _).trans hN
  have hN2 : M + 1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN3 : N₁ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hM0 : (0 : ℝ) < M := by
    by_contra h
    nlinarith
  have hM0' : 0 < M := by exact_mod_cast hM0
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hlN : 16 * a * D / ε + 2 * Real.log (M + 1) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    exact hN₁.trans (by exact_mod_cast hN3)
  -- the graph
  obtain ⟨t, l, s, H, hcard, hn₀, hnle, hAN⟩ := Rook.exists_good hA hq ht₀ hN1
  obtain ⟨hl1, hl2⟩ := Rook.log_bounds hA hq (Nat.mul_pos H.side_pos H.side_pos) hc1 hγ hγ0 hγ1
    hnle hAN
  have hT := H.fixationTime_le ha ha1 h48 h72 hΔ g1 g2 g3 g4 rfl hn₀ hcard hγ0 hl1 hl2
  rw [← hP, ← hD] at hT
  -- the comparison
  have hP2 : 8 * a * P ≤ ε / 2 := by
    refine le_trans (le_of_eq ?_) hP1
    rw [hP]
    field_simp
    ring
  have hfin : 2 * N * (P * Real.log N + D) ≤ ε * (N / (4 * a) * Real.log (N / (M + 1))) := by
    rw [Real.log_div hN0.ne' (by positivity)]
    have hlN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have h1 : 16 * a * D ≤ ε * (Real.log N - 2 * Real.log (M + 1)) := by
      have h2 : 16 * a * D / ε ≤ Real.log N - 2 * Real.log (M + 1) := by linarith
      rw [div_le_iff₀ hε] at h2
      linarith
    have h2 := mul_le_mul_of_nonneg_right hP2 hlN0
    have h3 : 8 * a * (P * Real.log N + D) ≤ ε * (Real.log N - Real.log (M + 1)) := by linarith
    have h4 : 2 * N * (P * Real.log N + D) = N / (4 * a) * (8 * a * (P * Real.log N + D)) := by
      field_simp
      ring
    rw [h4]
    calc _ ≤ N / (4 * a) * (ε * (Real.log N - Real.log (M + 1))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hV : 2 ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    omega
  have hne' : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have htop := le_fixationTime_top (V := Fin N) (M := M) (μ₀ := uniformStart (Fin N)) ha hV (by
      rw [Fintype.card_fin]
      have h1 : (M : ℝ) + 1 ≤ N := by exact_mod_cast hN2
      have h2 := mul_le_mul_of_nonneg_left h1 ha.le
      linarith) (by linarith) (by rwa [Fintype.card_fin]) singleMutant_uniform
  rw [Fintype.card_fin] at htop
  have hcomp : ENNReal.ofReal (2 * N * (P * Real.log N + D)) ≤ ENNReal.ofReal ε *
      fixationTime (⊤ : SimpleGraph (Fin N)) (1 + a) (uniformStart (Fin N)) := by
    refine (ENNReal.ofReal_le_ofReal hfin).trans ?_
    rw [ENNReal.ofReal_mul hε.le]
    exact mul_le_mul_right htop _
  -- the same graph on the vertices `0, …, N - 1`
  have hσ : Fintype.card (Tower.Vert A (Rook.side A q₀ t l * Rook.side A q₀ t l) (l + 2) s) =
      Fintype.card (Fin N) := by
    rw [hcard, Fintype.card_fin]
  let σ := Fintype.equivOfCardEq hσ
  let K : SimpleGraph (Fin N) := (Rook.G A q₀ t l s).comap σ.symm
  have hσ' : ∀ u v, K.Adj (σ u) (σ v) ↔ (Rook.G A q₀ t l s).Adj u v := by
    intro u v
    change (Rook.G A q₀ t l s).Adj (σ.symm (σ u)) (σ.symm (σ v)) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hK : K.Connected := by
    let e : K ≃g Rook.G A q₀ t l s := ⟨σ.symm, Iff.rfl⟩
    exact e.connected_iff.2 H.connected
  have hstart : ∀ v, fixationTime K (1 + a) (Measure.dirac {v}) ≤ ENNReal.ofReal ε *
      fixationTime (⊤ : SimpleGraph (Fin N)) (1 + a) (uniformStart (Fin N)) := by
    intro v
    have h1 := fixationTime_iso σ hσ' H.connected (by rw [hσ]; exact hV) (r := 1 + a) (by linarith)
      (v := σ.symm v) (fix_pos H.connected (by rw [hσ]; exact hV) (by linarith)
        (Finset.singleton_nonempty _))
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    exact (hT _).trans hcomp
  exact ⟨K, inferInstance, hK, hstart, fixationTime_uniform_le hK hV (by linarith)
    (fun v => fix_pos hK hV (by linarith) (Finset.singleton_nonempty _)) hstart⟩

/-- **Fitness a little above 1.**  For every `ε > 0` there is `r₁ > 1` such that for each fitness
`1 < r < r₁` and every large `N` some connected graph on `N` vertices needs, from every starting
vertex, at most `ε` times the mean time of the complete graph, given fixation.  The same holds for
the mean over all runs that take over from a uniformly random vertex. -/
theorem complete_loses_near_one {ε : ℝ} (hε : 0 < ε) : ∃ r₁ : ℝ, 1 < r₁ ∧
    ∀ r : ℝ, 1 < r → r < r₁ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj), G.Connected ∧
        (∀ v, fixationTime G r (Measure.dirac {v}) ≤
          ENNReal.ofReal ε * fixationTime (⊤ : SimpleGraph (Fin N)) r (uniformStart (Fin N))) ∧
        fixationTime G r (uniformStart (Fin N)) ≤
          ENNReal.ofReal ε * fixationTime (⊤ : SimpleGraph (Fin N)) r (uniformStart (Fin N)) := by
  -- the constants that depend on `ε` only
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1 (2304 / ε))
  have hk1 : (1 : ℝ) ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2304 ≤ ε * k := by
    have := (le_max_right _ _).trans hk
    rw [div_le_iff₀ hε] at this
    linarith
  set η : ℝ := min (1 / 72) (ε / 3072) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 72 := min_le_left _ _
  have hη2 : η ≤ ε / 3072 := min_le_right _ _
  obtain ⟨q₀, hq₀⟩ := exists_nat_ge (max 24 (96 / η))
  have hq24' : (24 : ℝ) ≤ q₀ := (le_max_left _ _).trans hq₀
  have hq24 : 24 ≤ q₀ := by exact_mod_cast hq24'
  have hqη : 96 ≤ η * q₀ := by
    have := (le_max_right _ _).trans hq₀
    rw [div_le_iff₀ hη0] at this
    linarith
  set Z : ℝ := (q₀ : ℝ) ^ (4 * k) + 1 with hZ
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hk1
  have hZ1 : 25 ≤ Z := by
    have h1 : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ (4 * k) := le_self_pow₀ (by linarith) (by omega)
    linarith
  refine ⟨1 + η / Z, by linarith [div_pos hη0 (by linarith : 0 < Z)], fun r hr hr1 => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, r = 1 + a := ⟨r - 1, by ring⟩
  have ha : 0 < a := by linarith
  have haZ : a * Z < η := by
    rw [← lt_div_iff₀ (by linarith)]
    linarith
  have ha2 : 2 * a ≤ η := by nlinarith
  have ha1 : a ≤ 1 := by linarith
  -- the number of vertices that one vertex of the next level feeds
  set A : ℕ := ⌊η / a⌋₊ with hA
  have hA1 : a * A ≤ η := by
    have := Nat.floor_le (by positivity : 0 ≤ η / a)
    rw [le_div_iff₀ ha] at this
    linarith
  have hA2 : η < a * A + a := by
    have := Nat.lt_floor_add_one (η / a)
    rw [div_lt_iff₀ ha] at this
    linarith
  have hA3 : (q₀ : ℝ) ^ (4 * k) ≤ A := by
    have h1 : a * (q₀ : ℝ) ^ (4 * k) < a * A := by
      rw [hZ] at haZ
      linarith
    exact (lt_of_mul_lt_mul_left h1 ha.le).le
  have hA4 : 2 ≤ A := by
    have : (2 : ℝ) ≤ A := by linarith
    exact_mod_cast this
  have hA0 : (0 : ℝ) < A := by positivity
  clear_value A
  have h48 : 48 ≤ a * (A * q₀) := by
    have h1 : η / 2 * q₀ ≤ a * A * q₀ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h72 : 72 * (a * A) ≤ 1 := by linarith
  have hγ : 4 * Real.log q₀ ≤ 1 / k * Real.log A := by
    have h1 := Real.log_le_log (by positivity) hA3
    rw [Real.log_pow] at h1
    push_cast at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have hγ0 : (0 : ℝ) ≤ 1 / k := by positivity
  have hγ1 : (1 : ℝ) / k ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hk1
  refine exists_faster ha ha1 hA4 hq24 h48 h72 hγ hγ0 hγ1 hε ?_
  have h2 : 576 * (1 / k : ℝ) ≤ ε / 4 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith
  have h3 : 192 * (a * A) * (3 + 1 / k) ≤ 192 * η * 4 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  linarith

/-- **The same with a rate.**  For fitness `1 + a` with small `a > 0` the ratio of the times is at
most a constant times `log log (1 / a) / log (1 / a)`, for every large `N`. -/
theorem complete_loses_rate {a : ℝ} (ha : 0 < a) (ha1 : a ≤ Real.exp (-100)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj), G.Connected ∧
        (∀ v, fixationTime G (1 + a) (Measure.dirac {v}) ≤
          ENNReal.ofReal (20000 * Real.log (Real.log (1 / a)) / Real.log (1 / a)) *
            fixationTime (⊤ : SimpleGraph (Fin N)) (1 + a) (uniformStart (Fin N))) ∧
        fixationTime G (1 + a) (uniformStart (Fin N)) ≤
          ENNReal.ofReal (20000 * Real.log (Real.log (1 / a)) / Real.log (1 / a)) *
            fixationTime (⊤ : SimpleGraph (Fin N)) (1 + a) (uniformStart (Fin N)) := by
  set ℓ : ℝ := Real.log (1 / a) with hℓ
  have hℓa : Real.exp ℓ = 1 / a := Real.exp_log (by positivity)
  have hℓ1 : 100 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ ha]
    calc Real.exp 100 * a ≤ Real.exp 100 * Real.exp (-100) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hℓ0 : 0 < ℓ := by linarith
  -- logarithms of `ℓ`
  have hlog2 := Real.log_two_lt_d9
  have hL1 : 1 ≤ Real.log ℓ := by
    rw [Real.le_log_iff_exp_le hℓ0]
    linarith [Real.exp_one_lt_d9]
  have hL2 : Real.log ℓ ≤ ℓ / 100 + 4 := by
    have h1 : Real.log (ℓ / 128) ≤ ℓ / 128 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log 128 = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
      norm_num
    rw [Real.log_div hℓ0.ne' (by norm_num), h2] at h1
    linarith
  have hexp : 2 * ℓ ≤ Real.exp (ℓ / 2) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by norm_num) hℓ0.ne']
    linarith
  have hexp2 : Real.exp (ℓ / 2) * Real.exp (ℓ / 2) = 1 / a := by
    rw [← Real.exp_add, add_halves, hℓa]
  have haℓ : 2 * ℓ * a * Real.exp (ℓ / 2) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ a * Real.exp (ℓ / 2))
    have h2 : Real.exp (ℓ / 2) * (a * Real.exp (ℓ / 2)) = 1 := by
      rw [mul_left_comm, hexp2]
      field_simp
    linarith
  have hexp1 : 200 ≤ Real.exp (ℓ / 2) := by linarith
  have ha2 : 2 * ℓ * a ≤ 1 / 200 := by
    have h1 : 0 ≤ 2 * ℓ * a := by positivity
    have h2 := mul_le_mul_of_nonneg_left hexp1 h1
    linarith
  have ha3 : a ≤ 1 := by nlinarith
  -- the choice of the numbers
  set A : ℕ := ⌊1 / (a * ℓ)⌋₊ with hA
  have hA1 : a * A * ℓ ≤ 1 := by
    have := Nat.floor_le (by positivity : 0 ≤ 1 / (a * ℓ))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hA2 : 1 < a * A * ℓ + a * ℓ := by
    have := Nat.lt_floor_add_one (1 / (a * ℓ))
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  clear_value A
  have hA3 : Real.exp (ℓ / 2) ≤ A := by
    have h1 : a * ℓ * Real.exp (ℓ / 2) ≤ a * ℓ * A := by linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hA4 : 2 ≤ A := by
    have : (2 : ℝ) ≤ A := by linarith
    exact_mod_cast this
  set q₀ : ℕ := ⌈96 * ℓ⌉₊ with hq
  have hq1 : 96 * ℓ ≤ q₀ := Nat.le_ceil _
  have hq2 : (q₀ : ℝ) < 96 * ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  clear_value q₀
  have hq24 : 24 ≤ q₀ := by
    have : (24 : ℝ) ≤ q₀ := by linarith
    exact_mod_cast this
  have hq0 : (0 : ℝ) < q₀ := by linarith
  have h1 : Real.log q₀ ≤ 2 * Real.log ℓ := by
    have h2 : (q₀ : ℝ) ≤ ℓ ^ 2 := by nlinarith
    have h3 := Real.log_le_log hq0 h2
    rw [Real.log_pow] at h3
    push_cast at h3
    exact h3
  have h2 : ℓ / 2 ≤ Real.log A := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hA3
  have hγ0 : 0 ≤ 16 * Real.log ℓ / ℓ := by positivity
  refine exists_faster (γ := 16 * Real.log ℓ / ℓ) ha ha3 hA4 hq24 ?_ ?_ ?_ hγ0 ?_
    (by positivity) ?_
  · have h3 : a * A * (96 * ℓ) ≤ a * A * q₀ := by gcongr
    linarith
  · have h3 : a * A * 72 ≤ a * A * ℓ := by gcongr; linarith
    linarith
  · have h3 : 16 * Real.log ℓ / ℓ * (ℓ / 2) = 8 * Real.log ℓ := by
      field_simp
      norm_num
    have h4 := mul_le_mul_of_nonneg_left h2 hγ0
    linarith
  · rw [div_le_one hℓ0]
    linarith
  · have h3 : 16 * Real.log ℓ / ℓ ≤ 1 := by
      rw [div_le_one hℓ0]
      linarith
    have h4 : a * A ≤ 1 / ℓ := by
      rw [le_div_iff₀ hℓ0]
      exact hA1
    have h5 : 192 * (a * A) * (3 + 16 * Real.log ℓ / ℓ) ≤ 192 * (1 / ℓ) * 4 :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h6 : 1 / ℓ ≤ Real.log ℓ / ℓ := by gcongr
    have h7 : 576 * (16 * Real.log ℓ / ℓ) = 9216 * (Real.log ℓ / ℓ) := by ring
    have h8 : 20000 * Real.log ℓ / ℓ / 2 = 10000 * (Real.log ℓ / ℓ) := by ring
    have h9 : 0 ≤ Real.log ℓ / ℓ := by positivity
    rw [h7, h8]
    linarith

end Fixation

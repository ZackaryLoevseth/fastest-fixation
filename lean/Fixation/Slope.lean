import Fixation.Root

/-!
The slope of the fixation probability at equal fitness is a lower bound for the fixation time.

Let `ρ(r)` be the probability that one mutant of fitness `r` at a uniformly random vertex of a
connected graph with `N` vertices takes over.  Then `ρ` has a derivative at `r = 1`, which is a
weighted sum of mean meeting times of two lineages, and `N² ρ'(1)` is at most the mean conditional
fixation time at `r = 1`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The sum of the reproductive values, for every fitness -/

variable (G) in
/-- The edges between `X` and its complement, an edge `uv` counted `1 / (deg u * deg v)` times. -/
noncomputable def cut (X : Finset V) : ℝ := flow G (fun v => (G.degree v : ℝ)⁻¹) X Xᶜ

variable (G) in
/-- What the value gains on average in one step, divided by `r - 1`; at `r = 1` the limit of this
quotient. -/
noncomputable def gain (r : ℝ) (X : Finset V) : ℝ := cut G X / ∑ w, fitR r X w

theorem cut_nonneg (X : Finset V) : 0 ≤ cut G X :=
  flow_nonneg (fun v => by positivity) X Xᶜ

theorem cut_absorbed {X : Finset V} (h : X = ∅ ∨ X = univ) : cut G X = 0 := by
  unfold cut flow
  rcases h with rfl | rfl <;> simp

theorem sum_fitR_pos [Nonempty V] {r : ℝ} (hr : 0 < r) (X : Finset V) : 0 < ∑ w, fitR r X w :=
  Finset.sum_pos (fun w _ => fitR_pos hr X w) univ_nonempty

/-- On average the value changes by `(r - 1) * gain`. -/
theorem bdOp_value [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) :
    bdOp G r (value G) = value G + (r - 1) • gain G r := by
  funext X
  have hS := sum_fitR_pos hr X
  have h := sub_bdOp hd hr (value G) X
  have h1 : ∀ v ∈ Xᶜ, r * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      (value G X - value G (insert v X)) =
      -r * ((∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) * (G.degree v : ℝ)⁻¹) := by
    intro v hv
    unfold value
    rw [Finset.sum_insert (Finset.mem_compl.1 hv)]
    ring
  have h2 : ∀ v ∈ X, (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      (value G X - value G (X.erase v)) =
      (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) * (G.degree v : ℝ)⁻¹ := by
    intro v hv
    have h3 : value G X = (G.degree v : ℝ)⁻¹ + value G (X.erase v) :=
      (Finset.add_sum_erase X (fun v => (G.degree v : ℝ)⁻¹) hv).symm
    rw [h3]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum] at h
  have h3 := flow_value_comm (G := G) X Xᶜ
  unfold flow at h3
  rw [← h3] at h
  have h4 : (∑ w, fitR r X w) * (value G X - bdOp G r (value G) X) = -(r - 1) * cut G X := by
    rw [h]
    unfold cut flow
    ring
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold gain
  generalize (∑ w, fitR r X w) = S at hS h4 ⊢
  generalize bdOp G r (value G) X = b at h4 ⊢
  field_simp
  linarith

theorem iter_value [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (X : Finset V) : (bdOp G r)^[n] (value G) X =
      value G X + (r - 1) * ∑ t ∈ range n, (bdOp G r)^[t] (gain G r) X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, bdOp_value hd hr, iter_add, iter_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ih, Finset.sum_range_succ]
    ring

/-- For `r > 1/2` the gain is at most this constant, and it is `0` on the absorbing states. -/
theorem gain_le (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 1 / 2 < r) (X : Finset V) :
    gain G r X ≤ (∑ Y, cut G Y) * inside (fun _ => 1) X := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hS := sum_fitR_pos (V := V) (by linarith : 0 < r) X
  unfold inside gain
  split_ifs with h
  · rw [cut_absorbed h, zero_div, mul_zero]
  · rw [mul_one, div_le_iff₀ hS]
    have h1 : cut G X ≤ ∑ Y, cut G Y :=
      Finset.single_le_sum (f := cut G) (fun Y _ => cut_nonneg Y) (mem_univ X)
    have h2 : (1 : ℝ) ≤ ∑ w, fitR r X w := by
      have h3 : ∑ _w : V, (1 / 2 : ℝ) ≤ ∑ w, fitR r X w := by
        refine Finset.sum_le_sum fun w _ => ?_
        unfold fitR
        split_ifs <;> linarith
      have h4 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
      linarith
    nlinarith [cut_nonneg (G := G) X]

theorem gain_nonneg [Nonempty V] {r : ℝ} (hr : 0 < r) (X : Finset V) : 0 ≤ gain G r X :=
  div_nonneg (cut_nonneg X) (sum_fitR_pos hr X).le

theorem iter_gain_nonneg [Nonempty V] {r : ℝ} (hr : 0 < r) (t : ℕ) (X : Finset V) :
    0 ≤ (bdOp G r)^[t] (gain G r) X := by
  induction t generalizing X with
  | zero => exact gain_nonneg hr X
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact bdOp_nonneg hr ih X

theorem iter_gain_le (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 1 / 2 < r) (t : ℕ) (X : Finset V) :
    (bdOp G r)^[t] (gain G r) X ≤ (∑ Y, cut G Y) * alive G r t X := by
  rw [alive_eq, ← smul_eq_mul, ← Pi.smul_apply, ← iter_smul]
  exact iter_mono (by linarith) t (fun Y => gain_le hV hr Y) X

theorem alive_le_half_pow [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) {t₁ : ℕ}
    (h : ∀ X, alive G r t₁ X ≤ 1 / 2) (t : ℕ) (X : Finset V) :
    alive G r t X ≤ (1 / 2) ^ (t / t₁) := by
  have h1 := alive_le_pow hd hr (by norm_num) h (t / t₁) (t % t₁) X
  rwa [mul_comm, Nat.div_add_mod] at h1

/-- **The fixation probability of a state**, as its value plus all later gains. -/
theorem fix_mul_value (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 1 / 2 < r)
    (X : Finset V) :
    fix G r X * value G univ = value G X + (r - 1) * ∑' t, (bdOp G r)^[t] (gain G r) X := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have hr0 : 0 < r := by linarith
  obtain ⟨t₁, ht, h⟩ := exists_small_of_connected hG hd hr0
  have h1 : Summable fun t => (bdOp G r)^[t] (gain G r) X := by
    refine Summable.of_nonneg_of_le (fun t => iter_gain_nonneg hr0 t X) (fun t => ?_)
      ((summable_block ht).mul_left (∑ Y, cut G Y))
    exact (iter_gain_le hV hr t X).trans (mul_le_mul_of_nonneg_left
      (alive_le_half_pow hd hr0 h t X) (Finset.sum_nonneg fun Y _ => cut_nonneg Y))
  have h2 : Tendsto (fun n => (bdOp G r)^[n] (value G) X) atTop
      (𝓝 (value G X + (r - 1) * ∑' t, (bdOp G r)^[t] (gain G r) X)) := by
    simp_rw [iter_value hd hr0]
    exact (h1.hasSum.tendsto_sum_nat.const_mul _).const_add _
  have h3 : Tendsto (fun n => (bdOp G r)^[n] (value G) X) atTop
      (𝓝 (fix G r X * value G univ)) := by
    have h4 : ∀ n, taken G r n X * value G univ ≤ (bdOp G r)^[n] (value G) X := by
      intro n
      unfold taken
      rw [mul_comm, ← smul_eq_mul, ← Pi.smul_apply, ← iter_smul]
      refine iter_mono hr0 n (fun Y => ?_) X
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hY : Y = univ
      · rw [ite_eq_left hY, hY, mul_one]
      · rw [ite_eq_right hY, mul_zero]
        exact value_nonneg Y
    have h5 : ∀ n, (bdOp G r)^[n] (value G) X ≤
        taken G r n X * value G univ + value G univ * alive G r n X := by
      intro n
      have h6 : taken G r n X * value G univ + value G univ * alive G r n X =
          (bdOp G r)^[n] ((value G univ) • (fun X => if X = univ then (1 : ℝ) else 0) +
            (value G univ) • inside fun _ => 1) X := by
        rw [iter_add, iter_smul, iter_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_comm (taken G r n X)]
        rfl
      rw [h6]
      refine iter_mono hr0 n (fun Y => ?_) X
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      unfold inside
      by_cases hY : Y = univ
      · rw [ite_eq_left hY, ite_eq_left (Or.inr hY), hY, mul_one, mul_zero, add_zero]
      · by_cases hY' : Y = ∅
        · rw [ite_eq_right hY, ite_eq_left (Or.inl hY'), hY', mul_zero, add_zero]
          simp [value]
        · rw [ite_eq_right hY, ite_eq_right (by tauto), mul_zero, mul_one, zero_add]
          exact value_le Y
    have h6 := (tendsto_taken hd hr0 X).mul_const (value G univ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h6 ?_ h4 h5
    simpa using h6.add ((tendsto_alive hG hV hr0 X).const_mul (value G univ))
  exact tendsto_nhds_unique h3 h2

/-! ### Equal fitness on a connected graph -/

theorem fix_one (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (X : Finset V) :
    fix G 1 X * value G univ = value G X := by
  rw [fix_mul_value hG hV (by norm_num) X, sub_self, zero_mul, add_zero]

theorem value_univ_pos [Nonempty V] (hd : ∀ u, 0 < G.degree u) : 0 < value G univ :=
  Finset.sum_pos (fun u _ => inv_pos.2 (by exact_mod_cast hd u)) univ_nonempty

theorem sum_fix_one (hG : G.Connected) (hV : 2 ≤ Fintype.card V) : ∑ v, fix G 1 {v} = 1 := by
  have hne : Nonempty V := hG.nonempty
  have hM := value_univ_pos (degree_pos_of_connected hG hV)
  have h : (∑ v, fix G 1 {v}) * value G univ = 1 * value G univ := by
    rw [Finset.sum_mul, one_mul]
    simp_rw [fix_one hG hV]
    simp [value]
  exact mul_right_cancel₀ hM.ne' h

/-- The probability that the lineages of all vertices have not merged by time `t`, on a connected
graph.  For one mutant at a uniformly random vertex it is the probability, given fixation, that
fixation takes more than `t` steps, because the numbers `fix {v}` add up to `1`. -/
theorem unmerged_eq (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (t : ℕ) :
    unmerged (evP G) move t univ = ∑ v, (fix G 1 {v} - taken G 1 t {v}) := by
  have hne : Nonempty V := hG.nonempty
  rw [Finset.sum_sub_distrib, sum_fix_one hG hV, sum_taken (degree_pos_of_connected hG hV)]
  ring

/-- **All lineages merge**, on every connected graph. -/
theorem tendsto_unmerged (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    Tendsto (fun t => unmerged (evP G) move t univ) atTop (𝓝 0) := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  simp_rw [unmerged_eq hG hV]
  have h : Tendsto (fun t => ∑ v, (fix G 1 {v} - taken G 1 t {v})) atTop
      (𝓝 (∑ v : V, (fix G 1 {v} - fix G 1 {v}))) :=
    tendsto_finsetSum _ fun v _ => (tendsto_taken hd one_pos {v}).const_sub _
  simpa using h

theorem unmerged_mono {E : Type*} [Fintype E] {p : E → ℝ} {m : E → V → V} (hp : ∀ e, 0 ≤ p e)
    (t : ℕ) {A B : Finset V} (h : A ⊆ B) : unmerged p m t A ≤ unmerged p m t B := by
  induction t generalizing A B with
  | zero =>
    simp only [unmerged, pow_zero, one_apply_eq_self]
    unfold many
    have h1 := Finset.card_le_card h
    split_ifs <;> first | omega | norm_num
  | succ t ih =>
    rw [unmerged_succ, unmerged_succ]
    exact Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (ih (Finset.image_subset_image h)) (hp e)

theorem summable_unmerged (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (A : Finset V) :
    Summable fun t => unmerged (evP G) move t A := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  obtain ⟨t₁, ht, h⟩ := exists_small_of_connected hG hd one_pos
  refine Summable.of_nonneg_of_le (fun t => unmerged_nonneg evP_nonneg t A) (fun t => ?_)
    ((summable_block ht).mul_left (Fintype.card V : ℝ))
  refine (unmerged_mono evP_nonneg t (Finset.subset_univ A)).trans ?_
  rw [unmerged_eq hG hV]
  have h1 : ∀ v ∈ (univ : Finset V), fix G 1 {v} - taken G 1 t {v} ≤ (1 / 2) ^ (t / t₁) := by
    intro v _
    refine le_trans ?_ (alive_le_half_pow hd one_pos h t {v})
    have h2 := tendsto_taken hd one_pos (G := G) {v}
    have h3 : fix G 1 {v} ≤ taken G 1 t {v} + alive G 1 t {v} := by
      refine le_of_tendsto ((tendsto_add_atTop_iff_nat t).2 h2) (Eventually.of_forall fun s => ?_)
      rw [add_comm s t]
      exact taken_add_le hd one_pos t s {v}
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The mean number of steps until the lineages that start at the points of `A` have merged, at
equal fitness. -/
noncomputable def mergeMean (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℝ :=
  ∑' t, unmerged (evP G) move t A

/-! ### The derivative of the fixation probability -/

theorem hasDerivAt_fix (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (X : Finset V) :
    HasDerivAt (fun r => fix G r X) ((∑' t, (bdOp G 1)^[t] (gain G 1) X) / value G univ) 1 := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have hM := value_univ_pos hd
  obtain ⟨t₁, ht, h⟩ := exists_small (tendsto_unmerged hG hV)
  have h1 : Tendsto (fun r => ∑' t, (bdOp G r)^[t] (gain G r) X) (𝓝 1)
      (𝓝 (∑' t, (bdOp G 1)^[t] (gain G 1) X)) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_block ht).mul_left (∑ Y, cut G Y)) (fun t => ?_) ?_
    · have h2 : ∀ t X, ContinuousAt (fun r => (bdOp G r)^[t] (gain G r) X) 1 := by
        intro t
        induction t with
        | zero =>
          intro X
          have h3 : ∑ w, fitR 1 X w ≠ 0 := (sum_fitR_pos one_pos X).ne'
          have h4 : ContinuousAt (fun r => ∑ w, fitR r X w) 1 := by
            simp_rw [sum_fitR]
            fun_prop
          exact continuousAt_const.div h4 h3
        | succ t ih =>
          intro X
          simp_rw [Function.iterate_succ_apply']
          exact continuousAt_bdOp one_pos ih X
      exact h2 t X
    · filter_upwards [h, lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with r h2 h3 t
      rw [Real.norm_of_nonneg (iter_gain_nonneg h2.1 t X)]
      exact (iter_gain_le hV h3 t X).trans (mul_le_mul_of_nonneg_left
        (alive_le_half_pow hd h2.1 h2.2 t X) (Finset.sum_nonneg fun Y _ => cut_nonneg Y))
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((h1.div_const (value G univ)).mono_left nhdsWithin_le_nhds).congr' ?_
  have h4 : ∀ᶠ r in 𝓝[≠] (1 : ℝ), 1 / 2 < r :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [h4, self_mem_nhdsWithin] with r h5 h6
  have h7 : r - 1 ≠ 0 := sub_ne_zero.2 h6
  have h8 := fix_mul_value hG hV h5 X
  have h9 := fix_one hG hV X
  rw [slope_def_field]
  field_simp
  linarith

/-! ### The derivative in terms of meeting times -/

/-- Summed over the place of the one mutant: the probability that the lineages from `A` have all
ended up at the same place. -/
theorem sum_push_subset [Nonempty V] (hd : ∀ u, 0 < G.degree u) (t : ℕ) {A : Finset V}
    (hA : A.Nonempty) : ∑ v, (push (evP G) move ^ t) (fun B => if B ⊆ {v} then 1 else 0) A =
      1 - unmerged (evP G) move t A := by
  have h1 : ∑ v, (push (evP G) move ^ t) (fun B => if B ⊆ {v} then 1 else 0) A =
      (push (evP G) move ^ t)
        (∑ v : V, fun B : Finset V => if B ⊆ {v} then (1 : ℝ) else 0) A := by
    rw [map_sum, Finset.sum_apply]
  have h2 : (push (evP G) move ^ t) ((fun _ => 1) - many) A = 1 - unmerged (evP G) move t A := by
    rw [map_sub, Pi.sub_apply, push_pow_const (sum_evP hd)]
    rfl
  rw [h1, ← h2]
  refine push_pow_congr (fun e => evP_nonneg e) t (fun B hB => ?_) hA
  rw [Finset.sum_apply, Pi.sub_apply]
  unfold many
  by_cases h : 2 ≤ #B
  · rw [ite_eq_left h, sub_self]
    refine Finset.sum_eq_zero fun v _ => ite_eq_right fun h3 => ?_
    have := Finset.card_le_card h3
    simp at this
    omega
  · have h3 : #B = 1 := by
      have := hB.card_pos
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h3
    simp

/-- The cut as a sum over ordered pairs of neighbours. -/
theorem cut_eq : cut G = ∑ x, ∑ y ∈ G.neighborFinset x,
    ((G.degree x : ℝ)⁻¹ * (G.degree y : ℝ)⁻¹) •
      ((fun X : Finset V => if {x} ⊆ X then (1 : ℝ) else 0) -
        fun X : Finset V => if {x, y} ⊆ X then 1 else 0) := by
  funext X
  unfold cut flow
  simp_rw [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_apply, ← Finset.sum_subset (Finset.subset_univ X)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_apply, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter,
      ← Finset.sum_subset (Finset.subset_univ Xᶜ)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_compl] at hy
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.singleton_subset_iff, hx,
        Finset.insert_subset_iff, hy]
      split_ifs <;> simp_all
    · intro y _ hy
      rw [Finset.mem_compl, not_not] at hy
      simp [Finset.insert_subset_iff, hx, hy]
  · intro x _ hx
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [Finset.insert_subset_iff, hx]

theorem sum_iter_cut [Nonempty V] (hd : ∀ u, 0 < G.degree u) (t : ℕ) :
    ∑ v, (bdOp G 1)^[t] (cut G) {v} = ∑ x, ∑ y ∈ G.neighborFinset x,
      (G.degree x : ℝ)⁻¹ * (G.degree y : ℝ)⁻¹ * unmerged (evP G) move t {x, y} := by
  simp_rw [bdOp_one_iterate, cut_eq, map_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pull_pow]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_push_subset hd t (Finset.singleton_nonempty x),
    sum_push_subset hd t (Finset.insert_nonempty x {y}), unmerged_singleton]
  ring

/-- The fixation probability as a mean over the initial state. -/
theorem chain_reach_univ [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r)
    (μ₀ : Measure (Finset V)) [IsProbabilityMeasure μ₀] :
    (chain (bdStep G r) μ₀).real (reach univ) = mean μ₀ (fix G r) := by
  rw [← rho_eq hd hr μ₀]
  have h : chain (bdStep G r) μ₀ (reach univ) = ENNReal.ofReal (rho G μ₀ r) := by
    rw [measure_reach (bdStep_isProbabilityMeasure hd hr) (bdStep_absorbing hd hr univ (by simp))]
    have h1 : ∀ t, chain (bdStep G r) μ₀ {ω | ω t ∈ ({univ} : Set (Finset V))} =
        ENNReal.ofReal (phi G μ₀ r t) := fun t => by
      rw [chain_at_univ hd hr, lintegral_eq_mean fun X => taken_nonneg hr t X]
      rfl
    simp_rw [h1]
    apply le_antisymm
    · exact iSup_le fun t => ENNReal.ofReal_le_ofReal (phi_le_rho hd μ₀ hr t)
    · exact le_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_phi hd μ₀ hr)) fun t =>
        le_iSup (fun t => ENNReal.ofReal (phi G μ₀ r t)) t
  unfold Measure.real
  rw [h, ENNReal.toReal_ofReal]
  exact (mean_nonneg fun X => taken_nonneg hr 0 X).trans (phi_le_rho hd μ₀ hr 0)

variable (G) in
/-- The probability that one mutant of fitness `r` at a uniformly random vertex takes over. -/
noncomputable def fixationProbability (r : ℝ) : ℝ :=
  (chain (bdStep G r) (uniformStart V)).real (reach univ)

variable (G) in
/-- The slope: a sum over ordered pairs of neighbours of the mean number of steps until the two
lineages have met. -/
noncomputable def slopeOne : ℝ :=
  (∑ x, ∑ y ∈ G.neighborFinset x, (G.degree x : ℝ)⁻¹ * (G.degree y : ℝ)⁻¹ * mergeMean G {x, y}) /
    ((Fintype.card V : ℝ) ^ 2 * ∑ x, (G.degree x : ℝ)⁻¹)

/-- **The slope of the fixation probability at equal fitness**, on every connected graph.  (A
special case of a formula of Allen et al.) -/
theorem hasDerivAt_fixationProbability (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    HasDerivAt (fixationProbability G) (slopeOne G) 1 := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have hM := value_univ_pos hd
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 : HasDerivAt (fun r => (Fintype.card V : ℝ)⁻¹ * ∑ v, fix G r {v})
      ((Fintype.card V : ℝ)⁻¹ *
        ∑ v, (∑' t, (bdOp G 1)^[t] (gain G 1) {v}) / value G univ) 1 :=
    (HasDerivAt.fun_sum fun v _ => hasDerivAt_fix hG hV {v}).const_mul _
  have h2 : ∀ t X, (bdOp G 1)^[t] (gain G 1) X =
      (Fintype.card V : ℝ)⁻¹ * (bdOp G 1)^[t] (cut G) X := by
    intro t X
    have h3 : gain G 1 = (Fintype.card V : ℝ)⁻¹ • cut G := by
      funext Y
      unfold gain
      rw [sum_fitR, sub_self, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [h3, iter_smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨t₁, ht, h⟩ := exists_small_of_connected hG hd one_pos
  have h4 : ∀ v ∈ (univ : Finset V), Summable fun t => (bdOp G 1)^[t] (gain G 1) {v} := by
    intro v _
    refine Summable.of_nonneg_of_le (fun t => iter_gain_nonneg one_pos t {v}) (fun t => ?_)
      ((summable_block ht).mul_left (∑ Y, cut G Y))
    exact (iter_gain_le hV (by norm_num) t {v}).trans (mul_le_mul_of_nonneg_left
      (alive_le_half_pow hd one_pos h t {v}) (Finset.sum_nonneg fun Y _ => cut_nonneg Y))
  have h5 : ∑ v, ∑' t, (bdOp G 1)^[t] (gain G 1) {v} = (Fintype.card V : ℝ)⁻¹ *
      ∑ x, ∑ y ∈ G.neighborFinset x,
        (G.degree x : ℝ)⁻¹ * (G.degree y : ℝ)⁻¹ * mergeMean G {x, y} := by
    rw [← Summable.tsum_finsetSum h4]
    simp_rw [h2, ← Finset.mul_sum, sum_iter_cut hd]
    rw [tsum_mul_left, Summable.tsum_finsetSum fun x _ => summable_sum fun y _ =>
      (summable_unmerged hG hV {x, y}).mul_left _]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Summable.tsum_finsetSum fun y _ => (summable_unmerged hG hV {x, y}).mul_left _]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [tsum_mul_left]
    rfl
  have h6 : (Fintype.card V : ℝ)⁻¹ *
      ∑ v, (∑' t, (bdOp G 1)^[t] (gain G 1) {v}) / value G univ = slopeOne G := by
    rw [← Finset.sum_div, h5]
    unfold slopeOne
    change _ = _ / (_ * value G univ)
    field_simp
  rw [h6] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds one_pos] with r hr
  unfold fixationProbability
  rw [chain_reach_univ hd hr, mean_uniform]

/-! ### The slope bounds the fixation time -/

theorem sum_inv_mul_inv_le (hd : ∀ u, 0 < G.degree u) : ∑ x, ∑ y ∈ G.neighborFinset x,
    (G.degree x : ℝ)⁻¹ * (G.degree y : ℝ)⁻¹ ≤ ∑ x, (G.degree x : ℝ)⁻¹ := by
  have h1 : ∑ x, ∑ y ∈ G.neighborFinset x, (G.degree x : ℝ)⁻¹ ^ 2 = ∑ x, (G.degree x : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have h : (0 : ℝ) < G.degree x := by exact_mod_cast hd x
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    field_simp
  have h2 : ∑ x, ∑ y ∈ G.neighborFinset x, (G.degree y : ℝ)⁻¹ ^ 2 =
      ∑ x, ∑ y ∈ G.neighborFinset x, (G.degree x : ℝ)⁻¹ ^ 2 := by
    refine Finset.sum_comm' fun x y => ?_
    simp [G.adj_comm]
  have h3 : ∑ x, ∑ y ∈ G.neighborFinset x, (G.degree x : ℝ)⁻¹ * (G.degree y : ℝ)⁻¹ ≤
      ∑ x, ∑ y ∈ G.neighborFinset x,
        ((G.degree x : ℝ)⁻¹ ^ 2 / 2 + (G.degree y : ℝ)⁻¹ ^ 2 / 2) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
      nlinarith [sq_nonneg ((G.degree x : ℝ)⁻¹ - (G.degree y : ℝ)⁻¹)]
  refine h3.trans (le_of_eq ?_)
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [h2, h1]
  ring

theorem mergeMean_nonneg (A : Finset V) : 0 ≤ mergeMean G A :=
  tsum_nonneg fun t => unmerged_nonneg evP_nonneg t A

theorem mergeMean_mono (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {A B : Finset V} (h : A ⊆ B) :
    mergeMean G A ≤ mergeMean G B :=
  (summable_unmerged hG hV A).tsum_le_tsum (fun t => unmerged_mono evP_nonneg t h)
    (summable_unmerged hG hV B)

/-- At equal fitness the mean conditional fixation time, for a uniformly random start, is the mean
time until all lineages have merged. -/
theorem fixationTime_eq_mergeMean (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    fixationTime G 1 (uniformStart V) = ENNReal.ofReal (mergeMean G univ) := by
  have hne : Nonempty V := hG.nonempty
  rw [fixationTime_uniform (degree_pos_of_connected hG hV) (tendsto_unmerged hG hV)]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun t => unmerged_nonneg evP_nonneg t univ)
    (summable_unmerged hG hV univ)).symm

theorem sq_mul_slopeOne_le (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) ^ 2 * slopeOne G ≤ mergeMean G univ := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have hM : 0 < ∑ x, (G.degree x : ℝ)⁻¹ := value_univ_pos hd
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ x, ∑ y ∈ G.neighborFinset x, (G.degree x : ℝ)⁻¹ * (G.degree y : ℝ)⁻¹ *
      mergeMean G {x, y} ≤ (∑ x, (G.degree x : ℝ)⁻¹) * mergeMean G univ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_inv_mul_inv_le hd) (mergeMean_nonneg univ))
    simp_rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (mergeMean_mono hG hV (Finset.subset_univ _)) (by positivity)
  have h2 : (Fintype.card V : ℝ) ^ 2 * slopeOne G = (∑ x, ∑ y ∈ G.neighborFinset x,
      (G.degree x : ℝ)⁻¹ * (G.degree y : ℝ)⁻¹ * mergeMean G {x, y}) /
        ∑ x, (G.degree x : ℝ)⁻¹ := by
    unfold slopeOne
    field_simp
  rw [h2, div_le_iff₀ hM]
  exact h1.trans (mul_comm _ _).le

/-- **Fast fixation at equal fitness makes the fixation probability flat.**  On every connected
graph with `N ≥ 2` vertices the fixation probability of one mutant at a uniformly random vertex is
differentiable at `r = 1`, and `N²` times its derivative is at most the mean conditional fixation
time at `r = 1`. -/
theorem sq_mul_deriv_le_fixationTime (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    DifferentiableAt ℝ (fixationProbability G) 1 ∧
      ENNReal.ofReal ((Fintype.card V : ℝ) ^ 2 * deriv (fixationProbability G) 1) ≤
        fixationTime G 1 (uniformStart V) := by
  have h := hasDerivAt_fixationProbability hG hV
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.deriv, fixationTime_eq_mergeMean hG hV]
  exact ENNReal.ofReal_le_ofReal (sq_mul_slopeOne_le hG hV)

end Fixation

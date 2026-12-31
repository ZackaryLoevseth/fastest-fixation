import Fixation.Continuity

/-!
The expected fixation time is continuous in the fitness at `r = 1`, for every initial distribution
that gives a positive fixation probability.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The mean of `f` under `μ₀`. -/
noncomputable def mean (μ₀ : Measure (Finset V)) (f : Finset V → ℝ) : ℝ :=
  ∑ X, μ₀.real {X} * f X

theorem mean_mono {μ₀ : Measure (Finset V)} {f g : Finset V → ℝ} (h : ∀ X, f X ≤ g X) :
    mean μ₀ f ≤ mean μ₀ g :=
  Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X) measureReal_nonneg

theorem mean_nonneg {μ₀ : Measure (Finset V)} {f : Finset V → ℝ} (h : ∀ X, 0 ≤ f X) :
    0 ≤ mean μ₀ f :=
  Finset.sum_nonneg fun X _ => mul_nonneg measureReal_nonneg (h X)

theorem mean_const {μ₀ : Measure (Finset V)} [IsProbabilityMeasure μ₀] (c : ℝ) :
    mean μ₀ (fun _ => c) = c := by
  unfold mean
  rw [← Finset.sum_mul]
  have h : ∑ X, μ₀.real {X} = 1 := by
    rw [sum_measureReal_singleton]
    simp
  rw [h, one_mul]

theorem mean_add_const {μ₀ : Measure (Finset V)} [IsProbabilityMeasure μ₀] (f : Finset V → ℝ)
    (c : ℝ) : mean μ₀ (fun X => f X + c) = mean μ₀ f + c := by
  conv_rhs => rw [← mean_const (μ₀ := μ₀) c]
  unfold mean
  simp only [mul_add, Finset.sum_add_distrib]

theorem lintegral_eq_mean {μ₀ : Measure (Finset V)} [IsProbabilityMeasure μ₀] {f : Finset V → ℝ}
    (h : ∀ X, 0 ≤ f X) : ∫⁻ X, ENNReal.ofReal (f X) ∂μ₀ = ENNReal.ofReal (mean μ₀ f) := by
  unfold mean
  rw [lintegral_fintype,
    ENNReal.ofReal_sum_of_nonneg fun X _ => mul_nonneg measureReal_nonneg (h X)]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [ENNReal.ofReal_mul measureReal_nonneg, mul_comm, ofReal_measureReal]

/-- A geometric bound in blocks of length `t₁` is summable. -/
theorem summable_block {t₁ : ℕ} (ht : 0 < t₁) : Summable fun t : ℕ => (1 / 2 : ℝ) ^ (t / t₁) := by
  refine summable_of_sum_range_le (c := t₁ * 2) (fun t => by positivity) fun n => ?_
  have h1 : ∑ t ∈ range n, (1 / 2 : ℝ) ^ (t / t₁) ≤ ∑ t ∈ range (n * t₁), (1 / 2 : ℝ) ^ (t / t₁) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (Nat.le_mul_of_pos_right n ht)) fun t _ _ => by positivity
  refine h1.trans ((sum_block (v := fun k => (1 / 2 : ℝ) ^ k) (fun k s hs => ?_) n).trans ?_)
  · rw [mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt hs, add_zero]
  · exact mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (Nat.cast_nonneg _)

section

variable [Nonempty V] (hd : ∀ u, 0 < G.degree u) (μ₀ : Measure (Finset V)) [IsProbabilityMeasure μ₀]

variable (G) in
/-- The probability of having taken over by time `t`. -/
noncomputable def phi (r : ℝ) (t : ℕ) : ℝ := mean μ₀ (taken G r t)

variable (G) in
/-- The fixation probability. -/
noncomputable def rho (r : ℝ) : ℝ := ⨆ t, phi G μ₀ r t

include hd

omit [IsProbabilityMeasure μ₀] in
theorem phi_monotone {r : ℝ} (hr : 0 < r) : Monotone (phi G μ₀ r) := by
  intro t s h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact mean_mono fun X => taken_mono_add hd hr t k X

theorem phi_bdd {r : ℝ} (hr : 0 < r) : BddAbove (Set.range (phi G μ₀ r)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [← mean_const (μ₀ := μ₀) 1]
  exact mean_mono fun X => taken_le_one hd hr t X

theorem phi_le_rho {r : ℝ} (hr : 0 < r) (t : ℕ) : phi G μ₀ r t ≤ rho G μ₀ r :=
  le_ciSup (phi_bdd hd μ₀ hr) t

theorem tendsto_phi {r : ℝ} (hr : 0 < r) : Tendsto (phi G μ₀ r) atTop (𝓝 (rho G μ₀ r)) :=
  tendsto_atTop_ciSup (phi_monotone hd μ₀ hr) (phi_bdd hd μ₀ hr)

theorem rho_le {r : ℝ} (hr : 0 < r) {t₁ : ℕ} (h : ∀ X, alive G r t₁ X ≤ 1 / 2) (t : ℕ) :
    rho G μ₀ r ≤ phi G μ₀ r t + (1 / 2) ^ (t / t₁) := by
  refine ciSup_le fun s => ?_
  refine (phi_monotone hd μ₀ hr (Nat.le_add_left s t)).trans ?_
  unfold phi
  rw [← mean_add_const]
  refine mean_mono fun X => (taken_add_le hd hr t s X).trans ?_
  have h1 := alive_le_pow hd hr (by norm_num) h (t / t₁) (t % t₁) X
  rw [mul_comm, Nat.div_add_mod] at h1
  linarith

/-- The value of `fixationTime` as a real number. -/
theorem fixationTime_eq_tsum {r : ℝ} (hr : 0 < r) {t₁ : ℕ} (ht : 0 < t₁)
    (h : ∀ X, alive G r t₁ X ≤ 1 / 2) (hρ : 0 < rho G μ₀ r) :
    fixationTime G r μ₀ =
      ENNReal.ofReal (∑' t, (rho G μ₀ r - phi G μ₀ r t) / rho G μ₀ r) := by
  have h0 : ∀ t, 0 ≤ (rho G μ₀ r - phi G μ₀ r t) / rho G μ₀ r := fun t =>
    div_nonneg (sub_nonneg.2 (phi_le_rho hd μ₀ hr t)) hρ.le
  rw [fixationTime_eq (φ := phi G μ₀ r) (ρ := rho G μ₀ r) hd hr
    (fun t => lintegral_eq_mean fun X => taken_nonneg hr t X)
    (fun t => mean_nonneg fun X => taken_nonneg hr t X) (phi_le_rho hd μ₀ hr)
    (tendsto_phi hd μ₀ hr) hρ, ENNReal.ofReal_tsum_of_nonneg h0]
  refine Summable.of_nonneg_of_le h0 (fun t => ?_) ((summable_block ht).div_const (rho G μ₀ r))
  exact div_le_div_of_nonneg_right (by linarith [rho_le hd μ₀ hr h t]) hρ.le

omit hd [IsProbabilityMeasure μ₀] in
theorem continuousAt_phi (t : ℕ) : ContinuousAt (fun r => phi G μ₀ r t) 1 := by
  unfold phi mean
  exact tendsto_finsetSum _ fun X _ => continuousAt_const.mul (continuousAt_iter one_pos _ t X)

/-- The fixation probability is continuous at `r = 1`. -/
theorem continuousAt_rho {t₁ : ℕ} (ht : 0 < t₁)
    (h : ∀ᶠ r in 𝓝 (1 : ℝ), 0 < r ∧ ∀ X, alive G r t₁ X ≤ 1 / 2) :
    ContinuousAt (fun r => rho G μ₀ r) 1 := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h1 : Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ (t / t₁)) atTop (𝓝 0) :=
    (summable_block ht).tendsto_atTop_zero
  obtain ⟨t, h2⟩ := (h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  have h3 := h.self_of_nhds
  have h4 := (Metric.continuousAt_iff'.1 (continuousAt_phi (G := G) μ₀ t)) (ε / 3) (by positivity)
  filter_upwards [h, h4] with r h5 h6
  have h7 := rho_le hd μ₀ h5.1 h5.2 t
  have h8 := phi_le_rho hd μ₀ h5.1 t
  have h9 := rho_le hd μ₀ h3.1 h3.2 t
  have h10 := phi_le_rho hd μ₀ h3.1 t
  rw [Real.dist_eq, abs_lt] at h6 ⊢
  constructor <;> linarith [h6.1, h6.2]

/-- **The expected fixation time is continuous in the fitness at `r = 1`.** -/
theorem tendsto_fixationTime
    (hlim : Tendsto (fun t => unmerged (evP G) move t univ) atTop (𝓝 0))
    (hpos : ∃ t, ∫⁻ X, ENNReal.ofReal (taken G 1 t X) ∂μ₀ ≠ 0) :
    Tendsto (fun r => fixationTime G r μ₀) (𝓝 1) (𝓝 (fixationTime G 1 μ₀)) := by
  obtain ⟨t₁, ht, h⟩ := exists_small hlim
  have h1 := h.self_of_nhds
  have hρ : 0 < rho G μ₀ 1 := by
    obtain ⟨t, h2⟩ := hpos
    rw [lintegral_eq_mean fun X => taken_nonneg one_pos t X, ne_eq, ENNReal.ofReal_eq_zero,
      not_le] at h2
    exact h2.trans_le (phi_le_rho hd μ₀ one_pos t)
  have hc := continuousAt_rho hd μ₀ ht h
  have h3 : ∀ᶠ r in 𝓝 (1 : ℝ), rho G μ₀ 1 / 2 < rho G μ₀ r :=
    hc.eventually (lt_mem_nhds (by linarith))
  rw [fixationTime_eq_tsum hd μ₀ one_pos ht h1.2 hρ]
  have h4 : ∀ᶠ r in 𝓝 (1 : ℝ), ENNReal.ofReal (∑' t, (rho G μ₀ r - phi G μ₀ r t) / rho G μ₀ r) =
      fixationTime G r μ₀ := by
    filter_upwards [h, h3] with r h5 h6
    exact (fixationTime_eq_tsum hd μ₀ h5.1 ht h5.2 (by linarith)).symm
  refine Tendsto.congr' h4 (ENNReal.tendsto_ofReal ?_)
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun t => (1 / 2 : ℝ) ^ (t / t₁) / (rho G μ₀ 1 / 2))
    ((summable_block ht).div_const _) (fun t => ?_) ?_
  · exact (hc.sub (continuousAt_phi μ₀ t)).div hc hρ.ne'
  · filter_upwards [h, h3] with r h5 h6 t
    have h7 := rho_le hd μ₀ h5.1 h5.2 t
    have h8 := phi_le_rho hd μ₀ h5.1 t
    have h9 : 0 < rho G μ₀ r := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) h9.le)]
    exact div_le_div₀ (by positivity) (by linarith) (by linarith) h6.le

end

/-! ### The two kinds of starts -/

theorem pos_single [Nonempty V] (hd : ∀ u, 0 < G.degree u)
    (hlim : Tendsto (fun t => unmerged (evP G) move t univ) atTop (𝓝 0)) (v : V) :
    ∃ t, ∫⁻ X, ENNReal.ofReal (taken G 1 t X) ∂(Measure.dirac {v}) ≠ 0 := by
  obtain ⟨t, h1⟩ := (hlim.eventually (gt_mem_nhds (stat_pos hd v))).exists
  refine ⟨t, ?_⟩
  rw [lintegral_dirac, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  linarith [stat_sub_taken_le hd t v]

theorem pos_uniform [Nonempty V] (hd : ∀ u, 0 < G.degree u)
    (hlim : Tendsto (fun t => unmerged (evP G) move t univ) atTop (𝓝 0)) :
    ∃ t, ∫⁻ X, ENNReal.ofReal (taken G 1 t X) ∂(uniformStart V) ≠ 0 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have : Nonempty V := ⟨v⟩
  obtain ⟨t, h1⟩ := pos_single hd hlim v
  refine ⟨t, ?_⟩
  unfold uniformStart
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  rw [ne_eq, Finset.sum_eq_zero_iff]
  intro h2
  rcases mul_eq_zero.1 (h2 v (mem_univ v)) with h3 | h3
  · exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _) h3
  · exact h1 h3

end Fixation

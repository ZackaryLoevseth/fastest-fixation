import Fixation.Finite

/-!
Comparison: a function on the set of states that satisfies one-step inequalities bounds the fixation
probability, the conditional fixation time or the absorption time.  Nothing is assumed about the
graph except that it is connected, and nothing about the fitness except `r > 0`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The absorption time**, also called the unconditional fixation time: the mean number of steps
until the mutants have died out or have taken over.  The initial set of mutants has law `μ₀`. -/
noncomputable def absorptionTime (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ)
    (μ₀ : Measure (Finset V)) : ℝ≥0∞ :=
  ∫⁻ ω, hitTime {∅, univ} ω ∂chain (bdStep G r) μ₀

/-! ### Sums over time -/

/-- `g` on the states that are not absorbing, and 0 on the two absorbing states. -/
def inside (g : Finset V → ℝ) (X : Finset V) : ℝ := if X = ∅ ∨ X = univ then 0 else g X

theorem alive_eq (r : ℝ) (t : ℕ) (X : Finset V) :
    alive G r t X = (bdOp G r)^[t] (inside fun _ => 1) X := rfl

theorem bdOp_absorbed [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r)
    (f : Finset V → ℝ) {X : Finset V} (h : X = ∅ ∨ X = univ) : bdOp G r f X = f X := by
  have h1 := iter_empty hd hr 1 f
  have h2 := iter_univ hd hr 1 f
  rcases h with rfl | rfl
  · exact h1
  · exact h2

/-- If `f` loses at least `g` in a step on average, then it is at least the sum of all later `g`. -/
theorem sum_le_of_super [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r)
    {f g : Finset V → ℝ} (hf : ∀ X, 0 ≤ f X)
    (h : ∀ X, X ≠ ∅ → X ≠ univ → bdOp G r f X + g X ≤ f X) (n : ℕ) (X : Finset V) :
    ∑ t ∈ range n, (bdOp G r)^[t] (inside g) X ≤ f X := by
  have h1 : ∀ n X, ∑ t ∈ range n, (bdOp G r)^[t] (inside g) X + (bdOp G r)^[n] f X ≤ f X := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro X
      have h2 : (bdOp G r)^[n] (inside g) X + (bdOp G r)^[n + 1] f X ≤ (bdOp G r)^[n] f X := by
        rw [Function.iterate_succ_apply, ← Pi.add_apply ((bdOp G r)^[n] _) _ X, ← iter_add]
        refine iter_mono hr n (fun Y => ?_) X
        rw [Pi.add_apply]
        unfold inside
        split_ifs with h3
        · rw [zero_add, bdOp_absorbed hd hr f h3]
        · rw [not_or] at h3
          linarith [h Y h3.1 h3.2]
      rw [Finset.sum_range_succ]
      linarith [ih X]
  have h2 : 0 ≤ (bdOp G r)^[n] f X := by
    rw [← iter_const hd hr n 0 X]
    exact iter_mono hr n hf X
  linarith [h1 n X]

/-- If `f` loses at most `g` in a step on average, then it is at most the sum of all later `g`, up
to the chance of not being absorbed yet. -/
theorem le_sum_of_sub [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r)
    {f g : Finset V → ℝ} {M : ℝ} (h0 : f ∅ ≤ 0) (h1 : f univ ≤ 0) (hM : ∀ X, f X ≤ M)
    (h : ∀ X, X ≠ ∅ → X ≠ univ → f X ≤ bdOp G r f X + g X) (n : ℕ) (X : Finset V) :
    f X ≤ ∑ t ∈ range n, (bdOp G r)^[t] (inside g) X + M * alive G r n X := by
  have h2 : ∀ n X, f X ≤ ∑ t ∈ range n, (bdOp G r)^[t] (inside g) X + (bdOp G r)^[n] f X := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro X
      have h2 : (bdOp G r)^[n] f X ≤ (bdOp G r)^[n] (inside g) X + (bdOp G r)^[n + 1] f X := by
        rw [Function.iterate_succ_apply, ← Pi.add_apply ((bdOp G r)^[n] _) _ X, ← iter_add]
        refine iter_mono hr n (fun Y => ?_) X
        rw [Pi.add_apply]
        unfold inside
        split_ifs with h3
        · rw [zero_add, bdOp_absorbed hd hr f h3]
        · rw [not_or] at h3
          linarith [h Y h3.1 h3.2]
      rw [Finset.sum_range_succ]
      linarith [ih X]
  refine (h2 n X).trans (add_le_add le_rfl ?_)
  rw [alive_eq, ← smul_eq_mul, ← Pi.smul_apply, ← iter_smul]
  refine iter_mono hr n (fun Y => ?_) X
  rw [Pi.smul_apply, smul_eq_mul]
  unfold inside
  split_ifs with h3
  · rcases h3 with rfl | rfl
    · simpa using h0
    · simpa using h1
  · simpa using hM Y

/-! ### Absorption is certain -/

/-- What connectedness is used for. -/
theorem tendsto_alive (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r)
    (X : Finset V) : Tendsto (fun t => alive G r t X) atTop (𝓝 0) := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  obtain ⟨t₁, ht, h⟩ := exists_small_of_connected hG hd hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (summable_block ht).tendsto_atTop_zero (fun t => alive_nonneg hr t X) fun t => ?_
  have h1 := alive_le_pow hd hr (by norm_num) h (t / t₁) (t % t₁) X
  rwa [mul_comm, Nat.div_add_mod] at h1

/-! ### The fixation probability of a state -/

variable (G) in
/-- The probability that the mutants take over when `X` is the set of mutants now. -/
noncomputable def fix (r : ℝ) (X : Finset V) : ℝ := ⨆ t, taken G r t X

section

variable [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r)
include hd hr

theorem tendsto_taken (X : Finset V) :
    Tendsto (fun t => taken G r t X) atTop (𝓝 (fix G r X)) := by
  refine tendsto_atTop_ciSup (fun t s h => ?_) ⟨1, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact taken_mono_add hd hr t k X
  · rintro _ ⟨t, rfl⟩
    exact taken_le_one hd hr t X

theorem taken_le_fix (t : ℕ) (X : Finset V) : taken G r t X ≤ fix G r X :=
  ge_of_tendsto (tendsto_taken hd hr X) (eventually_atTop.2 ⟨t, fun s hs => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    exact taken_mono_add hd hr t k X⟩)

theorem fix_empty : fix G r ∅ = 0 := by
  unfold fix
  simp_rw [taken_empty hd hr]
  exact ciSup_const

theorem fix_univ : fix G r univ = 1 := by
  unfold fix
  simp_rw [taken_univ hd hr]
  exact ciSup_const

/-- The fixation probability does not change on average. -/
theorem bdOp_fix : bdOp G r (fix G r) = fix G r := by
  funext X
  refine tendsto_nhds_unique (?_ : Tendsto (fun t => taken G r (t + 1) X) atTop _)
    ((tendsto_add_atTop_iff_nat 1).2 (tendsto_taken hd hr X))
  have h : ∀ t, taken G r (t + 1) X = bdOp G r (taken G r t) X := fun t => by
    unfold taken
    rw [Function.iterate_succ_apply']
  simp_rw [h]
  unfold bdOp
  exact tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
    (tendsto_taken hd hr _).const_mul _

/-- Whoever takes over after time `t` is not absorbed at time `t`. -/
theorem fix_sub_taken (t : ℕ) (X : Finset V) :
    fix G r X - taken G r t X = (bdOp G r)^[t] (inside (fix G r)) X := by
  have h1 : fix G r = (fun X => if X = univ then (1 : ℝ) else 0) + inside (fix G r) := by
    funext Y
    rw [Pi.add_apply]
    unfold inside
    by_cases h : Y = univ
    · rw [ite_eq_left h, ite_eq_left (Or.inr h), h, fix_univ hd hr, add_zero]
    · by_cases h2 : Y = ∅
      · rw [ite_eq_right h, ite_eq_left (Or.inl h2), h2, fix_empty hd hr, add_zero]
      · rw [ite_eq_right h, ite_eq_right (by tauto), zero_add]
  have h2 : (bdOp G r)^[t] (fix G r) = fix G r := Function.iterate_fixed (bdOp_fix hd hr) t
  have h3 := congrFun h2 X
  conv at h3 => lhs; rw [h1, iter_add]
  rw [Pi.add_apply] at h3
  unfold taken
  linarith

/-- **Upper bound for the fixation probability.** -/
theorem fix_le {h : Finset V → ℝ} (h0 : ∀ X, 0 ≤ h X) (h1 : 1 ≤ h univ)
    (hs : ∀ X, X ≠ ∅ → X ≠ univ → bdOp G r h X ≤ h X) (X : Finset V) : fix G r X ≤ h X := by
  refine le_of_tendsto' (tendsto_taken hd hr X) fun t => ?_
  have h2 : ∀ t X, (bdOp G r)^[t] h X ≤ h X := by
    intro t
    induction t with
    | zero => exact fun X => le_rfl
    | succ t ih =>
      intro X
      rw [Function.iterate_succ_apply]
      refine (iter_mono hr t (fun Y => ?_) X).trans (ih X)
      by_cases h3 : Y = ∅ ∨ Y = univ
      · rw [bdOp_absorbed hd hr h h3]
      · rw [not_or] at h3
        exact hs Y h3.1 h3.2
  refine (iter_mono hr t (fun Y => ?_) X).trans (h2 t X)
  by_cases h3 : Y = univ
  · rw [ite_eq_left h3, h3]
    exact h1
  · rw [ite_eq_right h3]
    exact h0 Y

end

/-- **Lower bound for the fixation probability.** -/
theorem le_fix (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r)
    {h : Finset V → ℝ} (h0 : h ∅ ≤ 0) (h1 : h univ ≤ 1)
    (hs : ∀ X, X ≠ ∅ → X ≠ univ → h X ≤ bdOp G r h X) (X : Finset V) : h X ≤ fix G r X := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  obtain ⟨Y, -, hY⟩ := Finset.exists_max_image univ h ⟨∅, mem_univ _⟩
  have h2 : ∀ t, h X - fix G r X ≤ |h Y| * alive G r t X := by
    intro t
    have h3 := le_sum_of_sub hd hr (f := fun X => h X - fix G r X) (g := fun _ => 0) (M := |h Y|)
      (by rw [fix_empty hd hr]; linarith) (by rw [fix_univ hd hr]; linarith)
      (fun Z => by
        have h4 := hY Z (mem_univ _)
        have h5 := le_abs_self (h Y)
        have h6 := (taken_nonneg hr 0 Z).trans (taken_le_fix hd hr 0 Z)
        linarith)
      (fun Z hZ hZ' => by
        have h4 : bdOp G r (fun X => h X - fix G r X) Z = bdOp G r h Z - fix G r Z := by
          have h5 : (fun X => h X - fix G r X) = h + (-1 : ℝ) • fix G r := by
            funext W
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [h5, bdOp_add, bdOp_smul, bdOp_fix hd hr]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [h4]
        linarith [hs Z hZ hZ']) t X
    have h4 : ∑ t ∈ range t, (bdOp G r)^[t] (inside fun _ => 0) X = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      have h5 : (inside fun _ => 0 : Finset V → ℝ) = fun _ => 0 := by
        funext W
        unfold inside
        split_ifs <;> rfl
      rw [h5, iter_const hd hr]
    linarith
  have h3 := (tendsto_alive hG hV hr X).const_mul |h Y|
  rw [mul_zero] at h3
  linarith [ge_of_tendsto' h3 h2]

/-! ### Means over the initial state -/

omit [DecidableEq V] in
theorem mean_sum {ι : Type*} (μ₀ : Measure (Finset V)) (s : Finset ι) (f : ι → Finset V → ℝ) :
    mean μ₀ (fun X => ∑ i ∈ s, f i X) = ∑ i ∈ s, mean μ₀ (f i) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq V] in
theorem mean_sub (μ₀ : Measure (Finset V)) (f g : Finset V → ℝ) :
    mean μ₀ (fun X => f X - g X) = mean μ₀ f - mean μ₀ g := by
  unfold mean
  simp_rw [mul_sub]
  exact Finset.sum_sub_distrib _ _

theorem mean_dirac (X : Finset V) (f : Finset V → ℝ) : mean (Measure.dirac X) f = f X := by
  unfold mean
  rw [Finset.sum_eq_single X]
  · simp [Measure.real]
  · intro Y _ hY
    simp [Measure.real, hY.symm]
  · exact fun h => absurd (mem_univ X) h

theorem mean_uniform [Nonempty V] (f : Finset V → ℝ) :
    mean (uniformStart V) f = (Fintype.card V : ℝ)⁻¹ * ∑ v, f {v} := by
  have h : ∀ X : Finset V, (uniformStart V).real {X} =
      ∑ v : V, (Fintype.card V : ℝ)⁻¹ * (Measure.dirac ({v} : Finset V)).real {X} := by
    intro X
    unfold uniformStart Measure.real
    rw [Measure.finsetSum_apply, ENNReal.toReal_sum fun v _ => ?_]
    · simp
    · exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  unfold mean
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mean_dirac {v} f]
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun X _ => mul_assoc _ _ _

theorem rho_eq [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r)
    (μ₀ : Measure (Finset V)) [IsProbabilityMeasure μ₀] : rho G μ₀ r = mean μ₀ (fix G r) := by
  refine tendsto_nhds_unique (tendsto_phi hd μ₀ hr) ?_
  unfold phi mean
  exact tendsto_finsetSum _ fun X _ => (tendsto_taken hd hr X).const_mul _

/-! ### The times -/

section times

variable (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r)
  (μ₀ : Measure (Finset V)) [IsProbabilityMeasure μ₀]
include hG hV hr

/-- The conditional fixation time as a sum over time. -/
theorem fixationTime_eq_sum (h : 0 < mean μ₀ (fix G r)) :
    Summable (fun t => mean μ₀ ((bdOp G r)^[t] (inside (fix G r)))) ∧
    fixationTime G r μ₀ = ENNReal.ofReal
      ((∑' t, mean μ₀ ((bdOp G r)^[t] (inside (fix G r)))) / mean μ₀ (fix G r)) := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  obtain ⟨t₁, ht, h1⟩ := exists_small_of_connected hG hd hr
  have h2 : ∀ t, rho G μ₀ r - phi G μ₀ r t = mean μ₀ ((bdOp G r)^[t] (inside (fix G r))) := by
    intro t
    rw [rho_eq hd hr]
    unfold phi
    rw [← mean_sub]
    unfold mean
    exact Finset.sum_congr rfl fun X _ => by beta_reduce; rw [fix_sub_taken hd hr]
  constructor
  · refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) (summable_block ht)
    · rw [← h2]
      exact sub_nonneg.2 (phi_le_rho hd μ₀ hr t)
    · rw [← h2]
      linarith [rho_le hd μ₀ hr h1 t]
  · rw [fixationTime_eq_tsum hd μ₀ hr ht h1 (by rwa [rho_eq hd hr]), tsum_div_const]
    simp_rw [h2]
    rw [rho_eq hd hr]

/-- **Upper bound for the conditional fixation time.**  `h⁻ ≤` fixation probability `≤ h⁺`, and `f`
loses at least `h⁺` in a step on average. -/
theorem fixationTime_le {hlo hhi f : Finset V → ℝ}
    (hlo0 : hlo ∅ ≤ 0) (hlo1 : hlo univ ≤ 1)
    (hlos : ∀ X, X ≠ ∅ → X ≠ univ → hlo X ≤ bdOp G r hlo X)
    (hhi0 : ∀ X, 0 ≤ hhi X) (hhi1 : 1 ≤ hhi univ)
    (hhis : ∀ X, X ≠ ∅ → X ≠ univ → bdOp G r hhi X ≤ hhi X)
    (hf : ∀ X, 0 ≤ f X) (hfs : ∀ X, X ≠ ∅ → X ≠ univ → bdOp G r f X + hhi X ≤ f X)
    (hpos : 0 < mean μ₀ hlo) :
    fixationTime G r μ₀ ≤ ENNReal.ofReal (mean μ₀ f / mean μ₀ hlo) := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have h1 : mean μ₀ hlo ≤ mean μ₀ (fix G r) := mean_mono (le_fix hG hV hr hlo0 hlo1 hlos)
  have h2 : 0 < mean μ₀ (fix G r) := hpos.trans_le h1
  obtain ⟨h3, h4⟩ := fixationTime_eq_sum hG hV hr μ₀ h2
  rw [h4]
  apply ENNReal.ofReal_le_ofReal
  have h5 : ∑' t, mean μ₀ ((bdOp G r)^[t] (inside (fix G r))) ≤ mean μ₀ f := by
    refine h3.tsum_le_of_sum_range_le fun n => ?_
    rw [← mean_sum]
    refine mean_mono fun X => sum_le_of_super hd hr hf (fun Y hY hY' => ?_) n X
    linarith [hfs Y hY hY', fix_le hd hr hhi0 hhi1 hhis Y]
  exact div_le_div₀ (mean_nonneg hf) h5 hpos h1

/-- **Lower bound for the conditional fixation time.** -/
theorem le_fixationTime {hlo hhi f : Finset V → ℝ}
    (hlo0 : hlo ∅ ≤ 0) (hlo1 : hlo univ ≤ 1)
    (hlos : ∀ X, X ≠ ∅ → X ≠ univ → hlo X ≤ bdOp G r hlo X)
    (hhi0 : ∀ X, 0 ≤ hhi X) (hhi1 : 1 ≤ hhi univ)
    (hhis : ∀ X, X ≠ ∅ → X ≠ univ → bdOp G r hhi X ≤ hhi X)
    (hf0 : f ∅ ≤ 0) (hf1 : f univ ≤ 0)
    (hfs : ∀ X, X ≠ ∅ → X ≠ univ → f X ≤ bdOp G r f X + hlo X)
    (hpos : 0 < mean μ₀ (fix G r)) (hf : 0 ≤ mean μ₀ f) :
    ENNReal.ofReal (mean μ₀ f / mean μ₀ hhi) ≤ fixationTime G r μ₀ := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have h1 : mean μ₀ (fix G r) ≤ mean μ₀ hhi := mean_mono (fix_le hd hr hhi0 hhi1 hhis)
  obtain ⟨h3, h4⟩ := fixationTime_eq_sum hG hV hr μ₀ hpos
  rw [h4]
  apply ENNReal.ofReal_le_ofReal
  have h5 : mean μ₀ f ≤ ∑' t, mean μ₀ ((bdOp G r)^[t] (inside (fix G r))) := by
    obtain ⟨Y, -, hY⟩ := Finset.exists_max_image univ f ⟨∅, mem_univ _⟩
    have h6 : ∀ n, mean μ₀ f ≤ ∑ t ∈ range n, mean μ₀ ((bdOp G r)^[t] (inside (fix G r))) +
        mean μ₀ (fun X => f Y * alive G r n X) := by
      intro n
      rw [← mean_sum]
      have h7 : mean μ₀ (fun X => ∑ t ∈ range n, (bdOp G r)^[t] (inside (fix G r)) X) +
          mean μ₀ (fun X => f Y * alive G r n X) = mean μ₀ (fun X =>
            ∑ t ∈ range n, (bdOp G r)^[t] (inside (fix G r)) X + f Y * alive G r n X) := by
        unfold mean
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun X _ => (mul_add _ _ _).symm
      rw [h7]
      refine mean_mono fun X => le_sum_of_sub hd hr hf0 hf1 (fun Z => hY Z (mem_univ _))
        (fun Z hZ hZ' => ?_) n X
      linarith [hfs Z hZ hZ', le_fix hG hV hr hlo0 hlo1 hlos Z]
    have h8 : Tendsto (fun n => mean μ₀ (fun X => f Y * alive G r n X)) atTop (𝓝 0) := by
      have h9 : Tendsto (fun n => mean μ₀ (fun X => f Y * alive G r n X)) atTop
          (𝓝 (∑ X, μ₀.real {X} * (f Y * 0))) :=
        tendsto_finsetSum _ fun X _ => ((tendsto_alive hG hV hr X).const_mul _).const_mul _
      simpa using h9
    have h10 := h3.hasSum.tendsto_sum_nat.add h8
    rw [add_zero] at h10
    exact ge_of_tendsto' h10 h6
  exact div_le_div₀ (hf.trans h5) h5 hpos h1

omit hG hV in
/-- The absorption time as a sum over time. -/
theorem absorptionTime_eq [Nonempty V] (hd : ∀ u, 0 < G.degree u) :
    absorptionTime G r μ₀ = ∑' t, ENNReal.ofReal (mean μ₀ (alive G r t)) := by
  have hκ := bdStep_isProbabilityMeasure hd hr
  unfold absorptionTime
  simp_rw [hitTime_eq_tsum]
  rw [lintegral_tsum fun t => (measurable_one.indicator (measurableSet_before _ t)).aemeasurable]
  refine tsum_congr fun t => ?_
  rw [lintegral_indicator_one (measurableSet_before _ t)]
  have h1 : chain (bdStep G r) μ₀ {ω | ∀ s ≤ t, ω s ∉ ({∅, univ} : Set (Finset V))} =
      chain (bdStep G r) μ₀ {ω | ω t ∈ ({∅, univ} : Set (Finset V))ᶜ} := by
    apply measure_congr
    filter_upwards [ae_absorbed (μ₀ := μ₀) hκ (bdStep_absorbing hd hr)] with ω hω
    change (∀ s ≤ t, ω s ∉ _) ↔ ω t ∉ _
    exact ⟨fun h => h t le_rfl, fun h s hs h2 => h (by rw [hω s h2 t hs]; exact h2)⟩
  have h2 := lintegral_chain (μ₀ := μ₀) hκ t (fun X => ENNReal.ofReal (inside (fun _ => 1) X))
  have h0 : ∀ X : Finset V, 0 ≤ inside (fun _ => (1 : ℝ)) X := by
    intro X
    unfold inside
    split_ifs <;> norm_num
  rw [avg_iterate hd hr h0] at h2
  rw [h1, ← lintegral_indicator_one (measurableSet_at t _),
    ← lintegral_eq_mean fun X => alive_nonneg hr t X]
  refine Eq.trans (lintegral_congr fun ω => ?_) h2
  unfold inside
  by_cases h : ω t = ∅ ∨ ω t = univ
  · rw [Set.indicator_of_notMem (s := {ω : ℕ → Finset V | ω t ∈ ({∅, univ} : Set (Finset V))ᶜ})
      (fun h3 => h3 h), ite_eq_left h, ENNReal.ofReal_zero]
  · rw [Set.indicator_of_mem (by exact h), ite_eq_right h, ENNReal.ofReal_one]
    rfl

/-- **Upper bound for the absorption time.** -/
theorem absorptionTime_le {f : Finset V → ℝ} (hf : ∀ X, 0 ≤ f X)
    (hfs : ∀ X, X ≠ ∅ → X ≠ univ → bdOp G r f X + 1 ≤ f X) :
    absorptionTime G r μ₀ ≤ ENNReal.ofReal (mean μ₀ f) := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  rw [absorptionTime_eq hr μ₀ hd]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => mean_nonneg fun X => alive_nonneg hr t X]
  apply ENNReal.ofReal_le_ofReal
  rw [← mean_sum]
  exact mean_mono fun X => sum_le_of_super hd hr hf hfs n X

/-- **Lower bound for the absorption time.** -/
theorem le_absorptionTime {f : Finset V → ℝ} (hf0 : f ∅ ≤ 0) (hf1 : f univ ≤ 0)
    (hfs : ∀ X, X ≠ ∅ → X ≠ univ → f X ≤ bdOp G r f X + 1) :
    ENNReal.ofReal (mean μ₀ f) ≤ absorptionTime G r μ₀ := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  rw [absorptionTime_eq hr μ₀ hd]
  obtain ⟨Y, -, hY⟩ := Finset.exists_max_image univ f ⟨∅, mem_univ _⟩
  have h6 : ∀ n, ENNReal.ofReal (mean μ₀ f) ≤ ∑' t, ENNReal.ofReal (mean μ₀ (alive G r t)) +
      ENNReal.ofReal (mean μ₀ (fun X => f Y * alive G r n X)) := by
    intro n
    refine le_trans ?_ (add_le_add (sum_le_tsum (range n)) le_rfl)
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => mean_nonneg fun X => alive_nonneg hr t X]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    rw [← mean_sum]
    have h7 : mean μ₀ (fun X => ∑ t ∈ range n, alive G r t X) +
        mean μ₀ (fun X => f Y * alive G r n X) = mean μ₀ (fun X =>
          ∑ t ∈ range n, alive G r t X + f Y * alive G r n X) := by
      unfold mean
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun X _ => (mul_add _ _ _).symm
    rw [h7]
    exact mean_mono fun X => le_sum_of_sub hd hr hf0 hf1 (fun Z => hY Z (mem_univ _)) hfs n X
  have h8 : Tendsto (fun n => mean μ₀ (fun X => f Y * alive G r n X)) atTop (𝓝 0) := by
    have h9 : Tendsto (fun n => mean μ₀ (fun X => f Y * alive G r n X)) atTop
        (𝓝 (∑ X, μ₀.real {X} * (f Y * 0))) :=
      tendsto_finsetSum _ fun X _ => ((tendsto_alive hG hV hr X).const_mul _).const_mul _
    simpa using h9
  have h10 := (ENNReal.tendsto_ofReal h8).const_add
    (∑' t, ENNReal.ofReal (mean μ₀ (alive G r t)))
  rw [ENNReal.ofReal_zero, add_zero] at h10
  exact ge_of_tendsto' h10 h6

end times

end Fixation

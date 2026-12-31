import Fixation.BD

/-!
Equal fitness (`r = 1`).  Backwards in time the process is a system of merging lineages, so the
expected fixation time is a sum of the probabilities that the lineages have not all merged.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem replace_eq (X : Finset V) (u v : V) :
    replace X u v = ({x | move (u, v) x ∈ X} : Finset V) := by
  ext x
  simp only [replace, move, mem_filter, mem_univ, true_and]
  by_cases hu : u ∈ X
  · rw [ite_eq_left hu]
    by_cases hx : x = v
    · simp [hx, hu]
    · simp [hx]
  · rw [ite_eq_right hu]
    by_cases hx : x = v
    · simp [hx, hu]
    · simp [hx]

theorem bdOp_one (f : Finset V → ℝ) (X : Finset V) :
    bdOp G 1 f X = pull (evP G) move f X := by
  have h1 : ∀ u, fitR 1 X u = 1 := by
    intro u
    unfold fitR
    split_ifs <;> rfl
  unfold bdOp
  rw [pull_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [h1, ← replace_eq, evP, rate]
  rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · rw [ite_eq_left h, ite_eq_left h]
    simp [div_eq_mul_inv, mul_comm]
  · rw [ite_eq_right h, ite_eq_right h]
    simp

theorem bdOp_one_iterate (t : ℕ) (f : Finset V → ℝ) :
    (bdOp G 1)^[t] f = (pull (evP G) move ^ t) f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ]
    have : bdOp G 1 f = pull (evP G) move f := funext (bdOp_one f)
    rw [this]
    rfl

/-- **Backwards in time**: the mutants started from `X` have taken over exactly when all lineages
have ended up in `X`. -/
theorem taken_one (t : ℕ) (X : Finset V) :
    taken G 1 t X = (push (evP G) move ^ t) (fun A => if A ⊆ X then 1 else 0) univ := by
  have h : (fun X : Finset V => if X = univ then (1 : ℝ) else 0) =
      fun X => if univ ⊆ X then 1 else 0 := by
    funext X
    simp only [Finset.univ_subset_iff]
  unfold taken
  rw [bdOp_one_iterate, ← pull_pow, h]

theorem sum_taken [Nonempty V] (hd : ∀ u, 0 < G.degree u) (t : ℕ) :
    ∑ v, taken G 1 t {v} = 1 - unmerged (evP G) move t univ := by
  simp_rw [taken_one]
  have h1 : ∑ v, (push (evP G) move ^ t) (fun A => if A ⊆ {v} then 1 else 0) univ =
      (push (evP G) move ^ t)
        (∑ v : V, fun A : Finset V => if A ⊆ {v} then (1 : ℝ) else 0) univ := by
    rw [map_sum, Finset.sum_apply]
  have h2 : (push (evP G) move ^ t) ((fun _ => 1) - many) univ =
      1 - unmerged (evP G) move t univ := by
    rw [map_sub, Pi.sub_apply, push_pow_const (sum_evP hd)]
    rfl
  rw [h1, ← h2]
  refine push_pow_congr (fun e => evP_nonneg e) t (fun A hA => ?_) univ_nonempty
  rw [Finset.sum_apply, Pi.sub_apply]
  unfold many
  by_cases h : 2 ≤ #A
  · rw [ite_eq_left h, sub_self]
    refine Finset.sum_eq_zero fun v _ => ite_eq_right fun h3 => ?_
    have := Finset.card_le_card h3
    simp at this
    omega
  · have h3 : #A = 1 := by
      have := hA.card_pos
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h3
    simp

theorem pull_pow_mono {E : Type*} [Fintype E] {p : E → ℝ} {m : E → V → V} (hp : ∀ e, 0 ≤ p e)
    (t : ℕ) {f g : Finset V → ℝ} (h : ∀ X, f X ≤ g X) (X : Finset V) :
    (pull p m ^ t) f X ≤ (pull p m ^ t) g X := by
  induction t generalizing X with
  | zero => exact h X
  | succ t ih =>
    rw [pow_succ']
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih _) (hp e)

theorem sum_evP_single [Nonempty V] (hd : ∀ u, 0 < G.degree u) (f : V → ℝ) (x : V) :
    ∑ e, evP G e * f (move e x) = f x + 1 / NN V * ∑ u, rate G x u * (f u - f x) := by
  have h1 : ∀ e : V × V, evP G e * f (move e x) = evP G e * f x +
      if e.2 = x then evP G e * (f e.1 - f x) else 0 := by
    rintro ⟨u, v⟩
    simp only [move]
    by_cases hx : v = x
    · rw [ite_eq_left hx.symm, ite_eq_left hx]
      ring
    · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx]
      ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_evP hd, one_mul, Fintype.sum_prod_type,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq' univ x]
  simp only [mem_univ, ite_true, evP]
  ring

variable (G) in
/-- The relative weight of a set; it is a martingale at equal fitness. -/
noncomputable def share (X : Finset V) : ℝ := ∑ x, wt G x / tot G * if x ∈ X then 1 else 0

theorem tot_pos [Nonempty V] (hd : ∀ u, 0 < G.degree u) : 0 < tot G := by
  obtain ⟨a⟩ := ‹Nonempty V›
  exact Finset.sum_pos (fun u _ => inv_pos.2 (by exact_mod_cast hd u)) ⟨a, mem_univ a⟩

theorem pull_share [Nonempty V] (hd : ∀ u, 0 < G.degree u) :
    pull (evP G) move (share G) = share G := by
  funext X
  rw [pull_apply]
  unfold share
  simp only [mem_filter, mem_univ, true_and]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ x, ∑ e, evP G e * (wt G x / tot G * if move e x ∈ X then 1 else 0) =
      wt G x / tot G * (if x ∈ X then 1 else 0) + 1 / NN V / tot G * ∑ u, wt G x * rate G x u *
        ((if u ∈ X then 1 else 0) - if x ∈ X then 1 else 0) := by
    intro x
    have h2 : ∀ e, evP G e * (wt G x / tot G * if move e x ∈ X then 1 else 0) =
        wt G x / tot G * (evP G e * if move e x ∈ X then 1 else 0) := fun e => by ring
    simp_rw [h2]
    rw [← Finset.mul_sum, sum_evP_single hd (fun y => if y ∈ X then 1 else 0) x, mul_add,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : ∑ x, ∑ u, wt G x * rate G x u *
      ((if u ∈ X then (1 : ℝ) else 0) - if x ∈ X then 1 else 0) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by
      rw [wt_rate_symm G u x]
  rw [h3, mul_zero, add_zero]

theorem share_singleton (v : V) : share G {v} = stat G v := by
  unfold share stat
  simp

theorem sum_stat [Nonempty V] (hd : ∀ u, 0 < G.degree u) : ∑ v, stat G v = 1 := by
  unfold stat
  rw [← Finset.sum_div]
  exact div_self (tot_pos hd).ne'

theorem stat_pos [Nonempty V] (hd : ∀ u, 0 < G.degree u) (v : V) : 0 < stat G v :=
  div_pos (inv_pos.2 (by exact_mod_cast hd v)) (tot_pos hd)

/-- The probability of having taken over by time `t` is at most the relative weight. -/
theorem taken_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) (t : ℕ) (v : V) :
    taken G 1 t {v} ≤ stat G v := by
  unfold taken
  rw [bdOp_one_iterate, ← share_singleton]
  have h1 : ∀ t, (pull (evP G) move ^ t) (share G) = share G := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ]
      change (pull (evP G) move ^ t) (pull (evP G) move (share G)) = _
      rw [pull_share hd, ih]
  conv_rhs => rw [← h1 t]
  refine pull_pow_mono (fun e => evP_nonneg e) t (fun X => ?_) _
  have h2 : ∀ x, 0 ≤ wt G x / tot G := fun x => div_nonneg (wt_nonneg G x) (tot_pos hd).le
  by_cases h : X = univ
  · rw [ite_eq_left h, h]
    unfold share
    simp only [mem_univ, ite_true, mul_one]
    exact (sum_stat hd).ge
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (h2 x) (by split_ifs <;> norm_num)

theorem taken_nonneg {r : ℝ} (hr : 0 < r) (t : ℕ) (X : Finset V) : 0 ≤ taken G r t X := by
  unfold taken
  generalize hf : (fun X : Finset V => if X = univ then (1 : ℝ) else 0) = f
  have h : ∀ X, 0 ≤ f X := fun X => by rw [← hf]; dsimp only; split_ifs <;> norm_num
  clear hf
  induction t generalizing f with
  | zero => exact h X
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (bdOp_nonneg hr h)

theorem stat_sub_taken_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) (t : ℕ) (v : V) :
    stat G v - taken G 1 t {v} ≤ unmerged (evP G) move t univ := by
  have h1 := sum_taken hd t
  have h2 := sum_stat hd
  have h3 : ∑ w, (stat G w - taken G 1 t {w}) = unmerged (evP G) move t univ := by
    rw [Finset.sum_sub_distrib, h1, h2]
    ring
  rw [← h3]
  exact Finset.single_le_sum (f := fun w => stat G w - taken G 1 t {w})
    (fun w _ => sub_nonneg.2 (taken_le hd t w)) (mem_univ v)

/-! ### The expected fixation time -/

/-- `fixationTime` in terms of the probabilities `φ t` of having taken over by time `t`, when they
converge to `ρ > 0`. -/
theorem fixationTime_eq [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r)
    {μ₀ : Measure (Finset V)} [IsProbabilityMeasure μ₀] {φ : ℕ → ℝ} {ρ : ℝ}
    (hφ : ∀ t, ∫⁻ X, ENNReal.ofReal (taken G r t X) ∂μ₀ = ENNReal.ofReal (φ t))
    (hφ0 : ∀ t, 0 ≤ φ t) (hle : ∀ t, φ t ≤ ρ) (hlim : Tendsto φ atTop (𝓝 ρ)) (hρ : 0 < ρ) :
    fixationTime G r μ₀ = ∑' t, ENNReal.ofReal ((ρ - φ t) / ρ) := by
  have hκ := bdStep_isProbabilityMeasure hd hr
  have h1 : ∀ t, chain (bdStep G r) μ₀ {ω | ω t ∈ ({univ} : Set (Finset V))} =
      ENNReal.ofReal (φ t) := fun t => by rw [chain_at_univ hd hr, hφ]
  have h2 : chain (bdStep G r) μ₀ (reach univ) = ENNReal.ofReal ρ := by
    rw [measure_reach hκ (bdStep_absorbing hd hr univ (by simp))]
    simp_rw [h1]
    apply le_antisymm
    · exact iSup_le fun t => ENNReal.ofReal_le_ofReal (hle t)
    · exact le_of_tendsto' (ENNReal.tendsto_ofReal hlim) fun t =>
        le_iSup (fun t => ENNReal.ofReal (φ t)) t
  unfold fixationTime
  rw [ProbabilityTheory.cond, lintegral_smul_measure,
    setLIntegral_hitTime hκ (bdStep_absorbing hd hr) (by simp), h2, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [h1, ← ENNReal.ofReal_sub _ (hφ0 t), ← ENNReal.ofReal_inv_of_pos hρ,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_inv_mul]

/-- **Expected fixation time at equal fitness from a uniformly random start**: the sum over all
times of the probability that the lineages of the `N` individuals have not all merged. -/
theorem fixationTime_uniform [Nonempty V] (hd : ∀ u, 0 < G.degree u)
    (hlim : Tendsto (fun t => unmerged (evP G) move t univ) atTop (𝓝 0)) :
    fixationTime G 1 (uniformStart V) =
      ∑' t, ENNReal.ofReal (unmerged (evP G) move t univ) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [fixationTime_eq (φ := fun t => (Fintype.card V : ℝ)⁻¹ * (1 - unmerged (evP G) move t univ))
    (ρ := (Fintype.card V : ℝ)⁻¹) hd one_pos]
  · refine tsum_congr fun t => ?_
    congr 1
    field_simp
    ring
  · intro t
    unfold uniformStart
    rw [lintegral_finsetSum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun v _ => taken_nonneg one_pos t _,
      sum_taken hd, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hN,
      ENNReal.ofReal_natCast]
  · intro t
    have := unmerged_le_one (m := move) (fun e => evP_nonneg e) (sum_evP hd) t
      (univ_nonempty (α := V))
    exact mul_nonneg (by positivity) (by linarith)
  · intro t
    have := unmerged_nonneg (m := move) (fun e => evP_nonneg (G := G) e) t univ
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  · have h1 : Tendsto (fun t => 1 - unmerged (evP G) move t univ) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hlim
    have h2 := h1.const_mul ((Fintype.card V : ℝ)⁻¹)
    simpa using h2
  · positivity

/-- The same for a mutant that starts at the vertex `v`. -/
theorem fixationTime_single [Nonempty V] (hd : ∀ u, 0 < G.degree u)
    (hlim : Tendsto (fun t => unmerged (evP G) move t univ) atTop (𝓝 0)) (v : V) :
    fixationTime G 1 (Measure.dirac {v}) =
      ∑' t, ENNReal.ofReal ((stat G v - taken G 1 t {v}) / stat G v) := by
  refine fixationTime_eq hd one_pos (fun t => ?_) (fun t => taken_nonneg one_pos t _)
    (fun t => taken_le hd t v) ?_ (stat_pos hd v)
  · rw [lintegral_dirac]
  · have h1 : Tendsto (fun t => stat G v - unmerged (evP G) move t univ) atTop (𝓝 (stat G v)) := by
      simpa using (tendsto_const_nhds (x := stat G v)).sub hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun t => by have := stat_sub_taken_le hd t v; dsimp only; linarith) fun t => taken_le hd t v

end Fixation

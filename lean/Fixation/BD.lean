import Fixation.Chain
import Fixation.Pair

/-!
Birth-death updating on a graph: the process, the fixation time, and what equal fitness means.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Fixation

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

instance : MeasurableSpace (Finset V) := ⊤
instance : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-! ### Definitions -/

/-- The fitness of `u` when `X` is the set of mutants: `r` for a mutant, `1` for a resident. -/
noncomputable def fitness (r : ℝ) (X : Finset V) (u : V) : ℝ≥0∞ :=
  if u ∈ X then ENNReal.ofReal r else 1

/-- The set of mutants after the offspring of `u` has replaced `v`. -/
def replace (X : Finset V) (u v : V) : Finset V := if u ∈ X then insert v X else X.erase v

/-- **One step of Birth-death updating** on `G` when `X` is the set of mutants.  An individual `u`
is chosen with probability proportional to its fitness, then a neighbour `v` of `u` uniformly at
random, and `v` is replaced by a copy of `u`. -/
noncomputable def bdStep (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (X : Finset V) :
    Measure (Finset V) :=
  ∑ u, ∑ v ∈ G.neighborFinset u,
    (fitness r X u / (∑ w, fitness r X w) * (G.degree u : ℝ≥0∞)⁻¹) • Measure.dirac (replace X u v)

/-- **The expected fixation time**: the mean number of steps until the mutants have died out or have
taken over, given that they take over.  Every step counts.  The initial set of mutants has law `μ₀`,
and the average is over trajectories `ω 0, ω 1, …` of the process. -/
noncomputable def fixationTime (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ)
    (μ₀ : Measure (Finset V)) : ℝ≥0∞ :=
  ∫⁻ ω, hitTime {∅, univ} ω ∂(chain (bdStep G r) μ₀)[|reach univ]

/-- One mutant, at a uniformly random vertex. -/
noncomputable def uniformStart (V : Type*) [Fintype V] [DecidableEq V] : Measure (Finset V) :=
  ∑ v : V, (Fintype.card V : ℝ≥0∞)⁻¹ • Measure.dirac {v}

/-! ### The law is a probability measure -/

theorem bdStep_isProbabilityMeasure [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (X : Finset V) :
    IsProbabilityMeasure (bdStep G r X) := by
  constructor
  unfold bdStep
  simp only [_root_.sum_apply, _root_.smul_apply, measure_univ,
    smul_eq_mul, mul_one, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : ∀ u, G.degree u • (fitness r X u / (∑ w, fitness r X w) * (G.degree u : ℝ≥0∞)⁻¹) =
      fitness r X u / ∑ w, fitness r X w := by
    intro u
    rw [nsmul_eq_mul, mul_left_comm, ENNReal.mul_inv_cancel, mul_one]
    · exact_mod_cast (hd u).ne'
    · exact ENNReal.natCast_ne_top _
  simp_rw [h1, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hpos : ∀ u, fitness r X u ≠ 0 := by
    intro u
    unfold fitness
    split_ifs
    · exact (ENNReal.ofReal_pos.2 hr).ne'
    · exact one_ne_zero
  apply ENNReal.mul_inv_cancel
  · obtain ⟨a⟩ := ‹Nonempty V›
    exact fun h => hpos a (Finset.sum_eq_zero_iff.1 h a (mem_univ a))
  · refine ENNReal.sum_ne_top.2 fun u _ => ?_
    unfold fitness
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.one_ne_top

theorem replace_univ (u v : V) : replace univ u v = univ := by simp [replace]

theorem replace_empty (u v : V) : replace ∅ u v = ∅ := by simp [replace]

theorem bdStep_of_fixed [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) {X : Finset V}
    (h : ∀ u v, replace X u v = X) : bdStep G r X = Measure.dirac X := by
  have h1 := (bdStep_isProbabilityMeasure hd hr X).measure_univ
  unfold bdStep at h1 ⊢
  simp only [h, _root_.sum_apply, _root_.smul_apply, measure_univ,
    smul_eq_mul, mul_one] at h1 ⊢
  simp_rw [← Finset.sum_smul]
  rw [h1, one_smul]

theorem bdStep_absorbing [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) :
    ∀ X ∈ ({∅, univ} : Set (Finset V)), bdStep G r X = Measure.dirac X := by
  rintro X (rfl | rfl)
  · exact bdStep_of_fixed hd hr replace_empty
  · exact bdStep_of_fixed hd hr replace_univ

instance [Nonempty V] : IsProbabilityMeasure (uniformStart V) := by
  constructor
  unfold uniformStart
  simp only [_root_.sum_apply, _root_.smul_apply, measure_univ,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-! ### The step acting on real functions -/

/-- Real weights. -/
noncomputable def fitR (r : ℝ) (X : Finset V) (u : V) : ℝ := if u ∈ X then r else 1

/-- One step, acting on real functions. -/
noncomputable def bdOp (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (f : Finset V → ℝ)
    (X : Finset V) : ℝ :=
  ∑ u, ∑ v ∈ G.neighborFinset u,
    fitR r X u / (∑ w, fitR r X w) * (G.degree u : ℝ)⁻¹ * f (replace X u v)

theorem fitR_pos {r : ℝ} (hr : 0 < r) (X : Finset V) (u : V) : 0 < fitR r X u := by
  unfold fitR
  split_ifs
  · exact hr
  · exact one_pos

theorem bdOp_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℝ} (hr : 0 < r)
    {f : Finset V → ℝ} (hf : ∀ X, 0 ≤ f X) (X : Finset V) : 0 ≤ bdOp G r f X :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg
    (mul_nonneg (div_nonneg (fitR_pos hr X u).le
      (Finset.sum_nonneg fun w _ => (fitR_pos hr X w).le)) (by positivity)) (hf _)

theorem avg_bdStep [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) {f : Finset V → ℝ} (hf : ∀ X, 0 ≤ f X) :
    avg (bdStep G r) (fun X => ENNReal.ofReal (f X)) = fun X => ENNReal.ofReal (bdOp G r f X) := by
  funext X
  have hfit : ∀ u, fitness r X u = ENNReal.ofReal (fitR r X u) := by
    intro u
    unfold fitness fitR
    split_ifs <;> simp
  have hS : 0 < ∑ w, fitR r X w := by
    obtain ⟨a⟩ := ‹Nonempty V›
    exact Finset.sum_pos (fun u _ => fitR_pos hr X u) ⟨a, mem_univ a⟩
  unfold avg bdStep bdOp
  rw [lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        ENNReal.ofReal_mul (by have := fitR_pos hr X u; positivity),
        ENNReal.ofReal_mul (by have := fitR_pos hr X u; positivity), ENNReal.ofReal_div_of_pos hS,
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hd u), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun w _ => (fitR_pos hr X w).le]
      simp_rw [hfit]
    · exact fun v _ => mul_nonneg (by have := fitR_pos hr X u; positivity) (hf _)
  · exact fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (by have := fitR_pos hr X u; positivity) (hf _)

theorem avg_iterate [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) {f : Finset V → ℝ} (hf : ∀ X, 0 ≤ f X) (t : ℕ) :
    (avg (bdStep G r))^[t] (fun X => ENNReal.ofReal (f X)) =
      fun X => ENNReal.ofReal ((bdOp G r)^[t] f X) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, avg_bdStep hd hr hf]
    exact ih (bdOp_nonneg hr hf)

/-- The probability that the mutants, started from the set `X`, have taken over by time `t`. -/
noncomputable def taken (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (t : ℕ) (X : Finset V) :
    ℝ := (bdOp G r)^[t] (fun X => if X = univ then 1 else 0) X

theorem chain_at_univ [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (μ₀ : Measure (Finset V))
    [IsProbabilityMeasure μ₀] (t : ℕ) :
    chain (bdStep G r) μ₀ {ω | ω t ∈ ({univ} : Set (Finset V))} =
      ∫⁻ X, ENNReal.ofReal (taken G r t X) ∂μ₀ := by
  have h1 := lintegral_chain (μ₀ := μ₀) (bdStep_isProbabilityMeasure hd hr) t
    (fun X => ENNReal.ofReal (if X = univ then 1 else 0))
  rw [avg_iterate hd hr (fun X => by split_ifs <;> norm_num)] at h1
  unfold taken
  rw [← h1, ← lintegral_indicator_one (measurableSet_at t _)]
  refine lintegral_congr fun ω => ?_
  by_cases h : ω t = univ
  · rw [Set.indicator_of_mem (by exact h), h]
    simp
  · rw [Set.indicator_of_notMem (by exact h)]
    simp [h]

end Fixation

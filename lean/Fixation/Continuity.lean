import Fixation.Equal

/-!
The expected fixation time depends continuously on the fitness `r` at `r = 1`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The transition operator for general fitness -/

theorem coef_nonneg {r : ℝ} (hr : 0 < r) (X : Finset V) (u : V) :
    0 ≤ fitR r X u / (∑ w, fitR r X w) * (G.degree u : ℝ)⁻¹ :=
  mul_nonneg (div_nonneg (fitR_pos hr X u).le
    (Finset.sum_nonneg fun w _ => (fitR_pos hr X w).le)) (by positivity)

theorem bdOp_mono {r : ℝ} (hr : 0 < r) {f g : Finset V → ℝ} (h : ∀ X, f X ≤ g X) (X : Finset V) :
    bdOp G r f X ≤ bdOp G r g X :=
  Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (h _) (coef_nonneg hr X u)

theorem bdOp_const [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (c : ℝ)
    (X : Finset V) : bdOp G r (fun _ => c) X = c := by
  have h1 : 0 < ∑ w, fitR r X w := Finset.sum_pos (fun w _ => fitR_pos hr X w) univ_nonempty
  unfold bdOp
  have h2 : ∀ u, ∑ _v ∈ G.neighborFinset u,
      fitR r X u / (∑ w, fitR r X w) * (G.degree u : ℝ)⁻¹ * c =
      fitR r X u * (c / ∑ w, fitR r X w) := by
    intro u
    have h3 : (0 : ℝ) < G.degree u := by exact_mod_cast hd u
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    field_simp
  simp_rw [h2]
  rw [← Finset.sum_mul]
  field_simp

theorem bdOp_add (r : ℝ) (f g : Finset V → ℝ) : bdOp G r (f + g) = bdOp G r f + bdOp G r g := by
  funext X
  unfold bdOp
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem bdOp_smul (r c : ℝ) (f : Finset V → ℝ) : bdOp G r (c • f) = c • bdOp G r f := by
  funext X
  unfold bdOp
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

theorem iter_mono {r : ℝ} (hr : 0 < r) (t : ℕ) {f g : Finset V → ℝ} (h : ∀ X, f X ≤ g X)
    (X : Finset V) : (bdOp G r)^[t] f X ≤ (bdOp G r)^[t] g X := by
  induction t generalizing f g with
  | zero => exact h X
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (bdOp_mono hr h)

theorem iter_const [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (t : ℕ) (c : ℝ)
    (X : Finset V) : (bdOp G r)^[t] (fun _ => c) X = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, funext (bdOp_const hd hr c)]
    exact ih

theorem iter_add (r : ℝ) (t : ℕ) (f g : Finset V → ℝ) :
    (bdOp G r)^[t] (f + g) = (bdOp G r)^[t] f + (bdOp G r)^[t] g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, bdOp_add, ih]; rfl

theorem iter_smul (r c : ℝ) (t : ℕ) (f : Finset V → ℝ) :
    (bdOp G r)^[t] (c • f) = c • (bdOp G r)^[t] f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, bdOp_smul, ih]; rfl

theorem iter_univ [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (t : ℕ)
    (f : Finset V → ℝ) : (bdOp G r)^[t] f univ = f univ := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    refine Eq.trans ?_ (bdOp_const hd hr (f univ) univ)
    unfold bdOp
    simp only [replace_univ]

theorem iter_empty [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (t : ℕ)
    (f : Finset V → ℝ) : (bdOp G r)^[t] f ∅ = f ∅ := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    refine Eq.trans ?_ (bdOp_const hd hr (f ∅) ∅)
    unfold bdOp
    simp only [replace_empty]

/-! ### Taking over, and still undecided -/

theorem taken_univ [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (t : ℕ) :
    taken G r t univ = 1 := by
  unfold taken
  rw [iter_univ hd hr]
  exact ite_eq_left rfl

theorem taken_empty [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (t : ℕ) :
    taken G r t ∅ = 0 := by
  unfold taken
  rw [iter_empty hd hr]
  exact ite_eq_right univ_nonempty.ne_empty.symm

theorem taken_le_one [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (t : ℕ)
    (X : Finset V) : taken G r t X ≤ 1 := by
  rw [← iter_const hd hr t 1 X]
  exact iter_mono hr t (fun X => by split_ifs <;> norm_num) X

theorem taken_add (r : ℝ) (t s : ℕ) (X : Finset V) :
    taken G r (t + s) X = (bdOp G r)^[t] (taken G r s) X := by
  unfold taken
  rw [Function.iterate_add_apply]

theorem taken_mono_add [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (t s : ℕ)
    (X : Finset V) : taken G r t X ≤ taken G r (t + s) X := by
  rw [taken_add]
  refine iter_mono hr t (fun Y => ?_) X
  by_cases h : Y = univ
  · rw [ite_eq_left h, h, taken_univ hd hr]
  · rw [ite_eq_right h]
    exact taken_nonneg hr s Y

/-- The probability that neither type has taken over by time `t`. -/
noncomputable def alive (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (t : ℕ) (X : Finset V) :
    ℝ := (bdOp G r)^[t] (fun X => if X = ∅ ∨ X = univ then 0 else 1) X

theorem alive_nonneg {r : ℝ} (hr : 0 < r) (t : ℕ) (X : Finset V) : 0 ≤ alive G r t X := by
  unfold alive
  generalize hf : (fun X : Finset V => if X = ∅ ∨ X = univ then (0 : ℝ) else 1) = f
  have h : ∀ X, 0 ≤ f X := fun X => by rw [← hf]; dsimp only; split_ifs <;> norm_num
  clear hf
  induction t generalizing f with
  | zero => exact h X
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (bdOp_nonneg hr h)

theorem alive_le_one [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (t : ℕ)
    (X : Finset V) : alive G r t X ≤ 1 := by
  rw [← iter_const hd hr t 1 X]
  exact iter_mono hr t (fun X => by split_ifs <;> norm_num) X

/-- Whoever takes over after time `t` was undecided at time `t`. -/
theorem taken_add_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (t s : ℕ)
    (X : Finset V) : taken G r (t + s) X ≤ taken G r t X + alive G r t X := by
  rw [taken_add]
  unfold taken alive
  rw [← Pi.add_apply ((bdOp G r)^[t] _) _ X, ← iter_add]
  refine iter_mono hr t (fun Y => ?_) X
  rw [Pi.add_apply]
  change taken G r s Y ≤ _
  by_cases h : Y = univ
  · rw [ite_eq_left h, ite_eq_left (Or.inr h), h, taken_univ hd hr]
    norm_num
  · by_cases h2 : Y = ∅
    · rw [ite_eq_right h, ite_eq_left (Or.inl h2), h2, taken_empty hd hr]
      norm_num
    · rw [ite_eq_right h, ite_eq_right (by tauto), zero_add]
      exact taken_le_one hd hr s Y

theorem alive_add_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r q : ℝ} (hr : 0 < r) {t₁ : ℕ}
    (h : ∀ X, alive G r t₁ X ≤ q) (s : ℕ) (X : Finset V) :
    alive G r (s + t₁) X ≤ q * alive G r s X := by
  have h1 : alive G r (s + t₁) X = (bdOp G r)^[s] (alive G r t₁) X := by
    unfold alive
    rw [Function.iterate_add_apply]
  rw [h1]
  unfold alive
  rw [← smul_eq_mul, ← Pi.smul_apply, ← iter_smul]
  refine iter_mono hr s (fun Y => ?_) X
  rw [Pi.smul_apply, smul_eq_mul]
  change alive G r t₁ Y ≤ _
  by_cases h2 : Y = ∅ ∨ Y = univ
  · rw [ite_eq_left h2, mul_zero]
    unfold alive
    rcases h2 with rfl | rfl
    · rw [iter_empty hd hr, ite_eq_left (Or.inl rfl)]
    · rw [iter_univ hd hr, ite_eq_left (Or.inr rfl)]
  · rw [ite_eq_right h2, mul_one]
    exact h Y

theorem alive_le_pow [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q)
    {t₁ : ℕ} (h : ∀ X, alive G r t₁ X ≤ q) (k s : ℕ) (X : Finset V) :
    alive G r (k * t₁ + s) X ≤ q ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact alive_le_one hd hr _ X
  | succ k ih =>
    rw [show (k + 1) * t₁ + s = (k * t₁ + s) + t₁ by ring, pow_succ']
    exact (alive_add_le hd hr h _ X).trans (mul_le_mul_of_nonneg_left ih hq)

/-! ### Equal fitness: absorbed once all lineages have merged -/

theorem pull_pow_gen {E : Type*} [Fintype E] {p : E → ℝ} {m : E → V → V}
    {D : Finset V → Finset V → ℝ}
    (hD : ∀ e A X, D A ({x | m e x ∈ X} : Finset V) = D (A.image (m e)) X) (t : ℕ)
    (A X : Finset V) : (pull p m ^ t) (D A) X = (push p m ^ t) (fun B => D B X) A := by
  induction t generalizing A with
  | zero => rfl
  | succ t ih =>
    have h1 : pull p m (D A) = ∑ e, p e • D (A.image (m e)) := by
      funext Y
      rw [pull_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun e _ => by rw [hD]; rfl
    rw [pow_succ, push_pow_succ]
    change (pull p m ^ t) (pull p m (D A)) X = _
    rw [h1, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, ih]

theorem alive_one_le [Nonempty V] (t : ℕ) (X : Finset V) :
    alive G 1 t X ≤ unmerged (evP G) move t univ := by
  have h1 : (fun X : Finset V => if X = ∅ ∨ X = univ then (0 : ℝ) else 1) =
      (fun A X : Finset V => if A ⊆ X ∨ Disjoint A X then (0 : ℝ) else 1) univ := by
    funext Y
    have h2 : Disjoint univ Y ↔ Y = ∅ := by
      rw [← Finset.top_eq_univ, top_disjoint, Finset.bot_eq_empty]
    simp only [Finset.univ_subset_iff, h2, or_comm]
  unfold alive
  rw [bdOp_one_iterate, h1,
    pull_pow_gen (D := fun A X : Finset V => if A ⊆ X ∨ Disjoint A X then (0 : ℝ) else 1)]
  · refine push_pow_mono (fun e => evP_nonneg e) t (fun A hA => ?_) univ_nonempty
    unfold many
    by_cases h2 : 2 ≤ #A
    · rw [ite_eq_left h2]
      split_ifs <;> norm_num
    · have h3 : #A = 1 := by
        have := hA.card_pos
        omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h3
      rw [ite_eq_right h2, ite_eq_left]
      by_cases h4 : a ∈ X
      · exact Or.inl (Finset.singleton_subset_iff.2 h4)
      · exact Or.inr (Finset.disjoint_singleton_left.2 h4)
  · intro e A X
    have h2 : A.image (move e) ⊆ X ↔ A ⊆ ({x | move e x ∈ X} : Finset V) := by
      rw [Finset.image_subset_iff]
      exact ⟨fun h x hx => mem_filter.2 ⟨mem_univ _, h x hx⟩, fun h x hx => (mem_filter.1 (h hx)).2⟩
    have h3 : Disjoint (A.image (move e)) X ↔ Disjoint A ({x | move e x ∈ X} : Finset V) := by
      rw [Finset.disjoint_left, Finset.disjoint_left]
      simp
    simp only [h2, h3]

/-! ### Continuity in the fitness -/

theorem continuousAt_bdOp [Nonempty V] {r₀ : ℝ} (hr : 0 < r₀) {F : ℝ → Finset V → ℝ}
    (hF : ∀ X, ContinuousAt (fun r => F r X) r₀) (X : Finset V) :
    ContinuousAt (fun r => bdOp G r (F r) X) r₀ := by
  have h1 : ∀ u, ContinuousAt (fun r => fitR r X u) r₀ := by
    intro u
    unfold fitR
    by_cases h : u ∈ X
    · simp only [ite_eq_left h]
      exact continuousAt_id
    · simp only [ite_eq_right h]
      exact continuousAt_const
  have h2 : ContinuousAt (fun r => ∑ w, fitR r X w) r₀ := tendsto_finsetSum _ fun w _ => h1 w
  have h3 : ∑ w, fitR r₀ X w ≠ 0 :=
    (Finset.sum_pos (fun w _ => fitR_pos hr X w) univ_nonempty).ne'
  unfold bdOp
  refine tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => ?_
  exact (((h1 u).div h2 h3).mul continuousAt_const).mul (hF _)

theorem continuousAt_iter [Nonempty V] {r₀ : ℝ} (hr : 0 < r₀) (f : Finset V → ℝ) (t : ℕ)
    (X : Finset V) : ContinuousAt (fun r => (bdOp G r)^[t] f X) r₀ := by
  induction t generalizing X with
  | zero => exact continuousAt_const
  | succ t ih =>
    simp_rw [Function.iterate_succ_apply']
    exact continuousAt_bdOp hr ih X

theorem exists_small [Nonempty V]
    (hlim : Tendsto (fun t => unmerged (evP G) move t univ) atTop (𝓝 0)) :
    ∃ t₁, 0 < t₁ ∧ ∀ᶠ r in 𝓝 (1 : ℝ), 0 < r ∧ ∀ X, alive G r t₁ X ≤ 1 / 2 := by
  have h1 : ∀ᶠ t in atTop, unmerged (evP G) move t univ < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨t₁, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
  refine ⟨t₁, h3, (lt_mem_nhds one_pos).and (eventually_all.2 fun X => ?_)⟩
  have h4 : ContinuousAt (fun r => alive G r t₁ X) 1 := continuousAt_iter one_pos _ t₁ X
  have h5 : alive G 1 t₁ X < 1 / 2 := (alive_one_le t₁ X).trans_lt h2
  filter_upwards [h4.eventually (gt_mem_nhds h5)] with r hr
  exact hr.le

end Fixation

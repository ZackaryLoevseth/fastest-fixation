import Fixation.General

/-!
The complete graph at equal fitness: the expected fixation time is exactly `(N - 1)²`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Relabelling the vertices -/

section relabel

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem replace_map (σ : Equiv.Perm V) (X : Finset V) (u v : V) :
    replace (X.map σ.toEmbedding) (σ u) (σ v) = (replace X u v).map σ.toEmbedding := by
  have h : σ u ∈ X.map σ.toEmbedding ↔ u ∈ X := by simp
  unfold replace
  simp only [h]
  split_ifs
  · rw [Finset.map_insert]
    rfl
  · rw [Finset.map_erase]
    rfl

theorem bdOp_map (σ : Equiv.Perm V) (hσ : ∀ u v, G.Adj (σ u) (σ v) ↔ G.Adj u v) (r : ℝ)
    (f : Finset V → ℝ) (X : Finset V) :
    bdOp G r f (X.map σ.toEmbedding) = bdOp G r (fun Y => f (Y.map σ.toEmbedding)) X := by
  have h1 : ∀ u, fitR r (X.map σ.toEmbedding) (σ u) = fitR r X u := by
    intro u
    unfold fitR
    simp
  have h2 : ∑ w, fitR r (X.map σ.toEmbedding) w = ∑ w, fitR r X w := by
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun u _ => h1 u
  have h3 : ∀ u, G.neighborFinset (σ u) = (G.neighborFinset u).map σ.toEmbedding := by
    intro u
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h
      exact ⟨σ.symm w, by rw [← hσ, Equiv.apply_symm_apply]; exact h, Equiv.apply_symm_apply _ _⟩
    · rintro ⟨a, ha, rfl⟩
      exact (hσ _ _).2 ha
  have h4 : ∀ u, G.degree (σ u) = G.degree u := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h3, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree]
  unfold bdOp
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [h3, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h1, h2, h4, Equiv.coe_toEmbedding, replace_map]

theorem taken_map (σ : Equiv.Perm V) (hσ : ∀ u v, G.Adj (σ u) (σ v) ↔ G.Adj u v) (r : ℝ)
    (t : ℕ) (X : Finset V) : taken G r t (X.map σ.toEmbedding) = taken G r t X := by
  unfold taken
  have h : ∀ f : Finset V → ℝ, (∀ Y, f (Y.map σ.toEmbedding) = f Y) →
      (bdOp G r)^[t] f (X.map σ.toEmbedding) = (bdOp G r)^[t] f X := by
    induction t with
    | zero => exact fun f hf => hf X
    | succ t ih =>
      intro f hf
      rw [Function.iterate_succ_apply]
      refine ih _ fun Y => ?_
      rw [bdOp_map σ hσ]
      congr 1
      exact funext hf
  refine h _ fun Y => ?_
  have : Y.map σ.toEmbedding = univ ↔ Y = univ := by
    constructor
    · intro h
      rw [Finset.eq_univ_iff_forall] at h ⊢
      intro x
      have := h (σ x)
      simpa using this
    · rintro rfl
      simp
  simp only [this]

/-- On the complete graph all starting vertices are equivalent, for every fitness. -/
theorem taken_top (r : ℝ) (t : ℕ) (v w : V) :
    taken (⊤ : SimpleGraph V) r t {v} = taken (⊤ : SimpleGraph V) r t {w} := by
  have := taken_map (G := (⊤ : SimpleGraph V)) (Equiv.swap v w)
    (fun a b => by simp) r t {v}
  rw [Finset.map_singleton, Equiv.coe_toEmbedding, Equiv.swap_apply_left] at this
  exact this.symm

end relabel

/-! ### The mean coalescence time -/

/-- `N (N-1) (1 - 1/k)`: the mean time for `k` lineages to merge. -/
noncomputable def mergeTime (V : Type*) [Fintype V] (A : Finset V) : ℝ :=
  NN V * (NN V - 1) * (1 - 1 / (#A : ℝ))

theorem evP_top (e : V × V) : evP (⊤ : SimpleGraph V) e =
    if e.1 = e.2 then 0 else 1 / (NN V * (NN V - 1)) := by
  obtain ⟨u, v⟩ := e
  unfold evP rate NN
  simp only [SimpleGraph.top_adj, SimpleGraph.complete_graph_degree, ne_eq]
  by_cases h : u = v
  · simp [h]
  · have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨u⟩
    rw [ite_eq_left h, ite_eq_right h, Nat.cast_sub h1, Nat.cast_one, one_div, mul_inv,
      div_eq_mul_inv, mul_comm]

theorem image_move_of_notMem {A : Finset V} {e : V × V} (h : e.2 ∉ A) :
    A.image (move e) = A := by
  conv_rhs => rw [← Finset.image_id (s := A)]
  refine Finset.image_congr fun x hx => ?_
  unfold move
  rw [ite_eq_right (by rintro rfl; exact h hx)]
  rfl

theorem image_move_of_mem {A : Finset V} {e : V × V} (h : e.2 ∈ A) :
    A.image (move e) = insert e.1 (A.erase e.2) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, move]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases h2 : x = e.2
    · simp [h2]
    · simp [h2, hx]
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨e.2, h, by simp⟩
    · exact ⟨y, h2, by simp [h1]⟩

/-- One step lowers the mean merging time by exactly 1 as long as two lineages are left. -/
theorem push_mergeTime (hV : 2 ≤ Fintype.card V) {A : Finset V} (hA : A.Nonempty) :
    push (evP (⊤ : SimpleGraph V)) move (mergeTime V) A = mergeTime V A - many A := by
  have hd : ∀ u, 0 < (⊤ : SimpleGraph V).degree u := by
    intro u
    rw [SimpleGraph.complete_graph_degree]
    omega
  have hne : Nonempty V := hA.to_subtype.map (fun x => x.1)
  have hN : (2 : ℝ) ≤ NN V := by
    unfold NN
    exact_mod_cast hV
  have hk : 0 < #A := hA.card_pos
  have hk' : (0 : ℝ) < #A := by exact_mod_cast hk
  have h1 : ∀ e : V × V, evP (⊤ : SimpleGraph V) e * mergeTime V (A.image (move e)) =
      evP (⊤ : SimpleGraph V) e * mergeTime V A +
        if e ∈ A.offDiag then -(1 / ((#A : ℝ) * (#A - 1))) else 0 := by
    intro e
    simp only [Finset.mem_offDiag]
    by_cases h0 : e.1 = e.2
    · rw [evP_top, ite_eq_left h0, ite_eq_right (fun h => h.2.2 h0)]
      ring
    by_cases h2 : e.2 ∈ A
    · rw [image_move_of_mem h2]
      by_cases h3 : e.1 ∈ A
      · have h4 : e.1 ∈ A.erase e.2 := Finset.mem_erase.2 ⟨h0, h3⟩
        rw [ite_eq_left ⟨h3, h2, h0⟩, Finset.insert_eq_of_mem h4, evP_top, ite_eq_right h0]
        unfold mergeTime
        have h5 : 1 < #A := Finset.one_lt_card.2 ⟨e.1, h3, e.2, h2, h0⟩
        have h6 : (0 : ℝ) < (#A : ℝ) - 1 := by
          have : (1 : ℝ) < #A := by exact_mod_cast h5
          linarith
        rw [Finset.card_erase_of_mem h2, Nat.cast_sub hk, Nat.cast_one]
        have h7 : (0 : ℝ) < NN V - 1 := by linarith
        have h8 : (0 : ℝ) < NN V := by linarith
        field_simp
        ring
      · have h4 : e.1 ∉ A.erase e.2 := fun h => h3 (Finset.mem_of_mem_erase h)
        rw [ite_eq_right (fun h => h3 h.1), add_zero]
        unfold mergeTime
        rw [Finset.card_insert_of_notMem h4, Finset.card_erase_of_mem h2, Nat.sub_add_cancel hk]
    · rw [image_move_of_notMem h2, ite_eq_right (fun h => h2 h.2.1), add_zero]
  change ∑ e, evP (⊤ : SimpleGraph V) e * mergeTime V (A.image (move e)) = _
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_evP hd, one_mul, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul]
  unfold many
  by_cases h2 : 2 ≤ #A
  · rw [ite_eq_left h2]
    have h3 : (0 : ℝ) < (#A : ℝ) - 1 := by
      have : (2 : ℝ) ≤ #A := by exact_mod_cast h2
      linarith
    rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    field_simp
    ring
  · have h3 : #A = 1 := by omega
    rw [ite_eq_right h2, h3]
    simp

theorem mergeTime_nonneg (hV : 2 ≤ Fintype.card V) {A : Finset V} (hA : A.Nonempty) :
    0 ≤ mergeTime V A := by
  have hN : (2 : ℝ) ≤ NN V := by
    unfold NN
    exact_mod_cast hV
  have hk' : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
  unfold mergeTime
  refine mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.2 ?_)
  rw [div_le_one (by linarith)]
  exact hk'

theorem mergeTime_le (hV : 2 ≤ Fintype.card V) {A : Finset V} (hA : A.Nonempty) :
    mergeTime V A ≤ NN V * (NN V - 1) * many A := by
  have hN : (2 : ℝ) ≤ NN V := by
    unfold NN
    exact_mod_cast hV
  have h1 : 0 ≤ NN V * (NN V - 1) := mul_nonneg (by linarith) (by linarith)
  unfold mergeTime many
  refine mul_le_mul_of_nonneg_left ?_ h1
  by_cases h2 : 2 ≤ #A
  · rw [ite_eq_left h2]
    have : 0 ≤ 1 / (#A : ℝ) := by positivity
    linarith
  · have h3 : #A = 1 := by
      have := hA.card_pos
      omega
    rw [ite_eq_right h2, h3]
    simp

theorem mergeTime_univ [Nonempty V] : mergeTime V univ = (NN V - 1) ^ 2 := by
  have h : (0 : ℝ) < NN V := by
    unfold NN
    exact_mod_cast Fintype.card_pos
  unfold mergeTime
  rw [Finset.card_univ]
  change NN V * (NN V - 1) * (1 - 1 / NN V) = _
  field_simp

theorem top_degree_pos (hV : 2 ≤ Fintype.card V) (u : V) : 0 < (⊤ : SimpleGraph V).degree u := by
  rw [SimpleGraph.complete_graph_degree]
  omega

theorem sum_unmerged_top (hV : 2 ≤ Fintype.card V) (n : ℕ) :
    ∑ t ∈ range n, unmerged (evP (⊤ : SimpleGraph V)) move t univ =
      (NN V - 1) ^ 2 - (push (evP (⊤ : SimpleGraph V)) move ^ n) (mergeTime V) univ := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, pow_zero, one_apply_eq_self, mergeTime_univ, sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    change _ = _ - (push (evP (⊤ : SimpleGraph V)) move ^ n)
      (push (evP (⊤ : SimpleGraph V)) move (mergeTime V)) univ
    have h1 : (push (evP (⊤ : SimpleGraph V)) move ^ n)
        (push (evP (⊤ : SimpleGraph V)) move (mergeTime V)) univ =
        (push (evP (⊤ : SimpleGraph V)) move ^ n) (mergeTime V - many) univ :=
      push_pow_congr (fun e => evP_nonneg e) n (fun A hA => push_mergeTime hV hA) univ_nonempty
    rw [h1, map_sub, Pi.sub_apply]
    unfold unmerged
    ring

theorem push_mergeTime_nonneg (hV : 2 ≤ Fintype.card V) (n : ℕ) :
    0 ≤ (push (evP (⊤ : SimpleGraph V)) move ^ n) (mergeTime V) univ := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h := push_pow_mono (m := move) (fun e => evP_nonneg (G := (⊤ : SimpleGraph V)) e) n
    (f := fun _ => 0) (g := mergeTime V) (fun A hA => mergeTime_nonneg hV hA) univ_nonempty
  rwa [push_pow_const (sum_evP (top_degree_pos hV))] at h

theorem tendsto_unmerged_top (hV : 2 ≤ Fintype.card V) :
    Tendsto (fun t => unmerged (evP (⊤ : SimpleGraph V)) move t univ) atTop (𝓝 0) := by
  refine (summable_of_sum_range_le (c := (NN V - 1) ^ 2)
    (fun t => unmerged_nonneg (fun e => evP_nonneg e) t _) fun n => ?_).tendsto_atTop_zero
  rw [sum_unmerged_top hV]
  linarith [push_mergeTime_nonneg hV n]

/-- The mean time for all lineages on the complete graph to merge is `(N - 1)²`. -/
theorem hasSum_unmerged_top (hV : 2 ≤ Fintype.card V) :
    HasSum (fun t => unmerged (evP (⊤ : SimpleGraph V)) move t univ) ((NN V - 1) ^ 2) := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rw [hasSum_iff_tendsto_nat_of_nonneg fun t => unmerged_nonneg (fun e => evP_nonneg e) t _]
  simp_rw [sum_unmerged_top hV]
  have h1 : Tendsto (fun n => (push (evP (⊤ : SimpleGraph V)) move ^ n) (mergeTime V) univ) atTop
      (𝓝 0) := by
    have h2 := (tendsto_unmerged_top hV).const_mul (NN V * (NN V - 1))
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => push_mergeTime_nonneg hV n) fun n => ?_
    have h3 := push_pow_mono (m := move) (fun e => evP_nonneg (G := (⊤ : SimpleGraph V)) e) n
      (f := mergeTime V) (g := (NN V * (NN V - 1)) • many) (fun A hA => mergeTime_le hV hA)
      univ_nonempty
    rwa [map_smul, Pi.smul_apply, smul_eq_mul] at h3
  simpa using h1.const_sub ((NN V - 1) ^ 2)

/-- **Complete graph, equal fitness, uniformly random start**: exactly `(N - 1)²`. -/
theorem top_uniform (hV : 2 ≤ Fintype.card V) :
    fixationTime (⊤ : SimpleGraph V) 1 (uniformStart V) = ENNReal.ofReal ((NN V - 1) ^ 2) := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rw [fixationTime_uniform (top_degree_pos hV) (tendsto_unmerged_top hV),
    ← ENNReal.ofReal_tsum_of_nonneg (fun t => unmerged_nonneg (fun e => evP_nonneg e) t _)
      (hasSum_unmerged_top hV).summable, (hasSum_unmerged_top hV).tsum_eq]

theorem stat_top (hV : 2 ≤ Fintype.card V) (v : V) : stat (⊤ : SimpleGraph V) v = (NN V)⁻¹ := by
  have hN : (2 : ℝ) ≤ NN V := by
    unfold NN
    exact_mod_cast hV
  unfold stat tot wt
  simp only [SimpleGraph.complete_graph_degree]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  change (NN V - 1)⁻¹ / (NN V * (NN V - 1)⁻¹) = _
  have h7 : (0 : ℝ) < NN V - 1 := by linarith
  field_simp

/-- **Complete graph, equal fitness, any single starting vertex**: exactly `(N - 1)²`. -/
theorem top_single (hV : 2 ≤ Fintype.card V) (v : V) :
    fixationTime (⊤ : SimpleGraph V) 1 (Measure.dirac {v}) = ENNReal.ofReal ((NN V - 1) ^ 2) := by
  have hne : Nonempty V := ⟨v⟩
  have hN : (2 : ℝ) ≤ NN V := by
    unfold NN
    exact_mod_cast hV
  rw [← top_uniform hV, fixationTime_uniform (top_degree_pos hV) (tendsto_unmerged_top hV),
    fixationTime_single (top_degree_pos hV) (tendsto_unmerged_top hV)]
  refine tsum_congr fun t => ?_
  congr 1
  have h1 := sum_taken (top_degree_pos hV) t
  simp_rw [fun w => taken_top 1 t w v] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  change NN V * _ = _ at h1
  rw [stat_top hV]
  field_simp
  linarith

end Fixation

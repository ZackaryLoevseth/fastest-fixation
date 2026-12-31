import Fixation.Tower
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
**Theorem 1.2: the absorption time can be of order `N`, and the complete graph needs `N log N`.**

* For every `r₀` there is a constant `C` such that for every `N ≥ 2` some connected graph on `N`
  vertices has mean absorption time at most `C N` for all `1 ≤ r ≤ r₀` (`exists_linear`).
* Every connected graph on `N` vertices needs at least `N / (r + 1)` steps (`le_absorption`).
* The complete graph needs at least `(N - 1) / (2 r) * log (N / 2)` steps
  (`le_absorption_complete`); `absorptionTime_complete` is an exact formula.
* So for every `r₀` and every large `N` one graph beats the complete graph for all `1 ≤ r ≤ r₀`
  (`complete_not_fastest`), by any factor (`complete_not_fastest_factor`).

The start is a single mutant at a uniformly random vertex.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

/-! ### Relabelling the vertices -/

section relabel

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {K : SimpleGraph W} [DecidableRel K.Adj]

omit [Fintype V] [Fintype W] in
theorem replace_iso (σ : V ≃ W) (X : Finset V) (u v : V) :
    replace (X.map σ.toEmbedding) (σ u) (σ v) = (replace X u v).map σ.toEmbedding := by
  have h : σ u ∈ X.map σ.toEmbedding ↔ u ∈ X := by simp
  unfold replace
  simp only [h]
  split_ifs
  · rw [Finset.map_insert]
    rfl
  · rw [Finset.map_erase]
    rfl

theorem bdOp_iso (σ : V ≃ W) (hσ : ∀ u v, K.Adj (σ u) (σ v) ↔ G.Adj u v) (r : ℝ)
    (f : Finset W → ℝ) (X : Finset V) :
    bdOp K r f (X.map σ.toEmbedding) = bdOp G r (fun Y => f (Y.map σ.toEmbedding)) X := by
  have h1 : ∀ u, fitR r (X.map σ.toEmbedding) (σ u) = fitR r X u := by
    intro u
    unfold fitR
    simp
  have h2 : ∑ w, fitR r (X.map σ.toEmbedding) w = ∑ w, fitR r X w := by
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun u _ => h1 u
  have h3 : ∀ u, K.neighborFinset (σ u) = (G.neighborFinset u).map σ.toEmbedding := by
    intro u
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h
      exact ⟨σ.symm w, by rw [← hσ, Equiv.apply_symm_apply]; exact h, Equiv.apply_symm_apply _ _⟩
    · rintro ⟨a, ha, rfl⟩
      exact (hσ _ _).2 ha
  have h4 : ∀ u, K.degree (σ u) = G.degree u := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h3, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree]
  unfold bdOp
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [h3, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h1, h2, h4, Equiv.coe_toEmbedding, replace_iso]

theorem alive_iso (σ : V ≃ W) (hσ : ∀ u v, K.Adj (σ u) (σ v) ↔ G.Adj u v) (r : ℝ) (t : ℕ)
    (X : Finset V) : alive K r t (X.map σ.toEmbedding) = alive G r t X := by
  unfold alive
  have h : ∀ (f : Finset W → ℝ) (g : Finset V → ℝ), (∀ Y, f (Y.map σ.toEmbedding) = g Y) →
      (bdOp K r)^[t] f (X.map σ.toEmbedding) = (bdOp G r)^[t] g X := by
    induction t with
    | zero => exact fun f g hf => hf X
    | succ t ih =>
      intro f g hf
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      refine ih _ _ fun Y => ?_
      rw [bdOp_iso σ hσ]
      congr 1
      exact funext hf
  refine h _ _ fun Y => ?_
  have h1 : Y.map σ.toEmbedding = ∅ ↔ Y = ∅ := Finset.map_eq_empty
  have h2 : Y.map σ.toEmbedding = univ ↔ Y = univ := by
    rw [← Finset.map_univ_equiv σ, Finset.map_inj]
  simp only [h1, h2]

/-- **The absorption time does not depend on the names of the vertices.** -/
theorem absorptionTime_iso [Nonempty V] (σ : V ≃ W) (hσ : ∀ u v, K.Adj (σ u) (σ v) ↔ G.Adj u v)
    (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) :
    absorptionTime K r (uniformStart W) = absorptionTime G r (uniformStart V) := by
  have hne : Nonempty W := ⟨σ (Classical.arbitrary V)⟩
  have hd' : ∀ u, 0 < K.degree u := by
    intro w
    obtain ⟨v, hv⟩ := (G.degree_pos_iff_exists_adj _).1 (hd (σ.symm w))
    refine (K.degree_pos_iff_exists_adj _).2 ⟨σ v, ?_⟩
    have := (hσ (σ.symm w) v).2 hv
    rwa [Equiv.apply_symm_apply] at this
  rw [absorptionTime_eq hr _ hd', absorptionTime_eq hr _ hd]
  refine tsum_congr fun t => ?_
  rw [mean_uniform, mean_uniform, Fintype.card_congr σ, ← Equiv.sum_comp σ]
  congr 2
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← alive_iso σ hσ, Finset.map_singleton]
  rfl

end relabel

/-! ### The upper bound for one member of the family -/

namespace Tower

variable {A n L s q : ℕ} {r₀ w : ℝ} {m : ℕ}

/-- The constant of the upper bound. -/
noncomputable def const (r₀ w a M : ℝ) : ℝ :=
  16 * r₀ * (a + 2) * Real.log (1 + w) + (4 * r₀ * (a + 2) + 1) * r₀ * (a + 2) ^ 3 / 2 *
    (8 * M ^ 2)

theorem Good.absorptionTime_le (H : Good r₀ w A q L n m s) {M : ℝ} (hM : (m : ℝ) ≤ M) {r : ℝ}
    (hr : 1 ≤ r) (hr0 : r ≤ r₀) :
    absorptionTime (graph A n L s q) r (uniformStart (Vert A n L s)) ≤
      ENNReal.ofReal (const r₀ w A M * Fintype.card (Vert A n L s)) := by
  have hL := H.L2
  have hA := H.A_ge
  have hw := H.w_pos
  have hm := H.m_pos
  have hr₀ := H.one_le
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast H.n_pos
  have hs := H.s_pos
  have hAq := H.Aq_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast H.q0
  have hcard : (n * A ^ (L - 1) : ℝ) ≤ Fintype.card (Vert A n L s) := by
    rw [card_vert]
    have h1 : A ^ (L - 1) ≤ ∑ j ∈ range L, A ^ j :=
      Finset.single_le_sum (f := fun j => A ^ j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    exact_mod_cast (Nat.mul_le_mul_left n h1).trans (Nat.le_add_right _ _)
  have hV : 2 ≤ Fintype.card (Vert A n L s) := by
    have h1 : 1 * 2 ≤ n * A ^ (L - 1) :=
      Nat.mul_le_mul H.n_pos (H.A2.trans (Nat.le_self_pow (by omega) A))
    have h2 : n * A ^ (L - 1) ≤ Fintype.card (Vert A n L s) := by exact_mod_cast hcard
    omega
  refine (H.root.absorptionTime_le H.connected hV (by positivity) (by positivity) hr hr0).trans
    (ENNReal.ofReal_le_ofReal ?_)
  -- the first term
  have h1 := H.sum_log_le
  have hl : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
  -- the second term
  have h2 : value (graph A n L s q) univ ^ 2 / w ^ L * ∑ v : Vert A n L s, w ^ (L - lev v) ≤
      8 * M ^ 2 * Fintype.card (Vert A n L s) := by
    have h3 : ∑ v : Vert A n L s, w ^ (L - lev v) ≤ 2 * (n * w ^ L) := by
      rw [← Finset.sum_add_sum_compl (Finset.univ.filter fun v : Vert A n L s => lev v = 0)]
      have := H.half
      rw [H.sum_root] at this ⊢
      linarith
    have h4 : 0 ≤ value (graph A n L s q) univ := by
      unfold value
      exact Finset.sum_nonneg fun v _ => by positivity
    have h5 : value (graph A n L s q) univ ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ h4 H.value_le 2
    have h6 : (n : ℝ) ^ 3 ≤ m ^ 2 * (n * (A : ℝ) ^ (L - 1)) := by
      have h7 : (n : ℝ) = q ^ (L - 1) * m := by
        rw [H.n_eq]
        push_cast
        ring
      have h8 : (q : ℝ) ^ (L - 1) * q ^ (L - 1) ≤ A ^ (L - 1) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        exact_mod_cast H.q_sq
      rw [h7]
      have h11 : 0 ≤ (m : ℝ) ^ 3 * q ^ (L - 1) := by positivity
      calc ((q : ℝ) ^ (L - 1) * m) ^ 3 =
            (m : ℝ) ^ 3 * q ^ (L - 1) * ((q : ℝ) ^ (L - 1) * q ^ (L - 1)) := by ring
        _ ≤ (m : ℝ) ^ 3 * q ^ (L - 1) * A ^ (L - 1) := mul_le_mul_of_nonneg_left h8 h11
        _ = _ := by ring
    calc value (graph A n L s q) univ ^ 2 / w ^ L * ∑ v : Vert A n L s, w ^ (L - lev v)
        ≤ (2 * n) ^ 2 / w ^ L * (2 * (n * w ^ L)) := by gcongr
      _ = 8 * (n : ℝ) ^ 3 := by
        field_simp
        ring
      _ ≤ 8 * (m ^ 2 * (n * (A : ℝ) ^ (L - 1))) := by linarith
      _ ≤ 8 * (M ^ 2 * Fintype.card (Vert A n L s)) := by gcongr
      _ = _ := by ring
  unfold const
  calc _ ≤ 2 * r₀ / (2 * ((A : ℝ) + 2))⁻¹ *
          (4 * Real.log (1 + w) * Fintype.card (Vert A n L s)) +
        (2 * r₀ / (2 * ((A : ℝ) + 2))⁻¹ + 1) * r₀ * ((A : ℝ) + 2) ^ 3 / 2 *
          (8 * M ^ 2 * Fintype.card (Vert A n L s)) := by gcongr
    _ = _ := by
      rw [div_inv_eq_mul]
      ring

/-! ### The choice of the sizes -/

/-- For every `N ≥ (A + 2 M₀) A q` the family has a member with exactly `N` vertices, and its
parameter `m` is bounded. -/
theorem exists_good {ρ q M₀ N : ℕ} (hρ : 1 ≤ ρ) (hq : q = 64 * ρ ^ 2)
    (hM₀ : (q ^ 2 + 3) * (ρ * (4 * ρ * (q ^ 2 + 2)) + 1) ≤ M₀)
    (hN : (q ^ 2 + 2 * M₀) * (q ^ 2 * q) ≤ N) :
    ∃ L n m s : ℕ, Good (ρ : ℝ) (4 * ρ * ((q ^ 2 : ℕ) + 2)) (q ^ 2) q L n m s ∧
      m ≤ (q ^ 2 + 2 * M₀) * (q ^ 2 * q) ∧ Fintype.card (Vert (q ^ 2) n L s) = N := by
  have hρ2 : 1 ≤ ρ ^ 2 := Nat.one_le_pow _ _ hρ
  have hq64 : 64 ≤ q := by omega
  set A := q ^ 2 with hA
  have hAq : A = q * q := by rw [hA, sq]
  have hA2 : 2 ≤ A := by rw [hAq]; nlinarith
  set B := A * q with hB
  have hB2 : 2 ≤ B := by nlinarith
  have hB0 : 0 < B := by omega
  have hM0 : 1 ≤ M₀ := by
    refine le_trans ?_ hM₀
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  set c := A + 2 * M₀ with hc
  have hc0 : 0 < c := by omega
  -- the number of levels
  set l := Nat.log B (N / c) with hl
  have h1 : B ≤ N / c := (Nat.le_div_iff_mul_le hc0).2 (by rw [mul_comm]; exact hN)
  have hl1 : 1 ≤ l := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (by rwa [pow_one])
  have h2 : B ^ l ≤ N / c := Nat.pow_log_le_self B (by omega)
  have h3 : N / c < B ^ (l + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have h4 : c * B ^ l ≤ N := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hc0).1 h2
  have h5 : N < c * B * B ^ l := by
    have := (Nat.div_lt_iff_lt_mul hc0).1 h3
    calc N < B ^ (l + 1) * c := this
      _ = c * B * B ^ l := by ring
  -- the block
  set σ := ∑ j ∈ range (l + 1), A ^ j with hσ
  have h6 : A ^ l ≤ σ := Finset.single_le_sum (f := fun j => A ^ j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))
  have h7 : σ ≤ 2 * A ^ l := by
    have := (sum_pow_le (a := (A : ℝ)) (by exact_mod_cast hA2) l).1
    exact_mod_cast this
  have hBl : B ^ l = q ^ l * A ^ l := by rw [hB, mul_pow, mul_comm]
  set K := q ^ l * σ with hK
  have hK1 : B ^ l ≤ K := by rw [hBl]; exact Nat.mul_le_mul_left _ h6
  have hK2 : K ≤ 2 * B ^ l := by
    rw [hBl]
    calc K ≤ q ^ l * (2 * A ^ l) := Nat.mul_le_mul_left _ h7
      _ = _ := by ring
  have hBl0 : 0 < B ^ l := by positivity
  have hK0 : 0 < K := by omega
  have h8 : A * B ^ l ≤ N := by
    refine le_trans ?_ h4
    exact Nat.mul_le_mul_right _ (by omega)
  set m := (N - A * B ^ l) / K with hm
  have h9 : m * K ≤ N - A * B ^ l := Nat.div_mul_le_self _ _
  have h10 : N - A * B ^ l < (m + 1) * K := by
    rw [mul_comm (m + 1) K]
    exact Nat.lt_mul_div_succ _ hK0
  have h11 : M₀ ≤ m := by
    refine (Nat.le_div_iff_mul_le hK0).2 ?_
    have h12 : M₀ * K ≤ M₀ * (2 * B ^ l) := Nat.mul_le_mul_left _ hK2
    have h13 : c * B ^ l = A * B ^ l + M₀ * (2 * B ^ l) := by rw [hc]; ring
    omega
  have h14 : (m + 1) * K = m * K + K := by ring
  have h15 : (A + 2) * B ^ l = A * B ^ l + 2 * B ^ l := by ring
  refine ⟨l + 1, q ^ l * m, m, N - m * K,
    ⟨?_, hA2, by omega, by omega, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast hρ
  · have h16 : (4 * ρ * (A + 2)) ^ 2 ≤ A * (A * q) := by
      have h17 : (A + 2) ^ 2 ≤ 4 * A ^ 2 := by nlinarith
      calc (4 * ρ * (A + 2)) ^ 2 = 16 * ρ ^ 2 * (A + 2) ^ 2 := by ring
        _ ≤ 16 * ρ ^ 2 * (4 * A ^ 2) := Nat.mul_le_mul_left _ h17
        _ = 64 * ρ ^ 2 * (A * A) := by ring
        _ = A * (A * q) := by rw [← hq]; ring
    exact_mod_cast h16
  · exact hAq.ge
  · change A * B ^ l ≤ N - m * K
    omega
  · change N - m * K ≤ (A + 2) * B ^ l
    omega
  · have h18 : (A + 3) * (ρ * (4 * ρ * (A + 2)) + 1) ≤ m := hM₀.trans h11
    exact_mod_cast h18
  · by_contra! h19
    have h20 : c * B * B ^ l ≤ m * K :=
      Nat.mul_le_mul h19.le hK1
    omega
  · rw [card_vert]
    have h21 : q ^ l * m * ∑ j ∈ range (l + 1), A ^ j = m * K := by rw [hK]; ring
    rw [h21]
    omega

end Tower

/-! ### Small graphs -/

section small

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem degree_top' (v : V) : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
  rw [SimpleGraph.complete_graph_degree]

/-- The complete graph, with a bound of the wrong order: this is only used for small `N`. -/
theorem absorptionTime_top_le (hV : 2 ≤ Fintype.card V) {r₀ r : ℝ} (hr : 1 ≤ r) (hr0 : r ≤ r₀) :
    absorptionTime (⊤ : SimpleGraph V) r (uniformStart V) ≤ ENNReal.ofReal
      ((2 * r₀ + (2 * r₀ + 1) * r₀ * (Fintype.card V : ℝ) ^ 3 * 2) * Fintype.card V) := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hV' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have hdeg : ∀ v : V, ((⊤ : SimpleGraph V).degree v : ℝ) = Fintype.card V - 1 := by
    intro v
    rw [degree_top', Nat.cast_sub (by omega), Nat.cast_one]
  have hR : Root (⊤ : SimpleGraph V) r₀ univ (fun _ => 1) 1 1 (Fintype.card V) :=
    { nonempty := univ_nonempty
      one_le := fun _ => le_rfl
      le_top := fun _ => le_rfl
      root := fun _ _ => rfl
      drift := fun v hv => absurd (mem_univ v) hv
      half := by simp
      edge := by
        rintro X ⟨u, -, hu⟩ ⟨v, -, hv⟩
        refine ⟨u, hu, v, hv, ?_, ?_, ?_⟩
        · rw [SimpleGraph.top_adj]
          rintro rfl
          exact hv hu
        · rw [hdeg]
          linarith
        · rw [hdeg]
          linarith }
  have hG : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  refine (hR.absorptionTime_le hG hV one_pos (by linarith) hr hr0).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : value (⊤ : SimpleGraph V) univ ≤ 2 := by
    unfold value
    simp_rw [hdeg]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← div_eq_mul_inv,
      div_le_iff₀ (by linarith)]
    linarith
  have h2 : 0 ≤ value (⊤ : SimpleGraph V) univ := by
    unfold value
    exact Finset.sum_nonneg fun v _ => by positivity
  have h3 : value (⊤ : SimpleGraph V) univ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h2 h1 2
  have h4 : Real.log (1 + 1) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 by norm_num)
    linarith
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_one]
  have h5 : 0 ≤ r₀ := by linarith
  calc _ ≤ 2 * r₀ * (Fintype.card V * 1) + (2 * r₀ + 1) * r₀ * (Fintype.card V : ℝ) ^ 3 / 2 *
        (2 ^ 2 * Fintype.card V) := by gcongr
    _ = _ := by ring

end small

/-! ### Theorem 1.2, upper bound -/

/-- **Theorem 1.2, upper bound.**  For every `r₀` there is a constant `C` such that for every
`N ≥ 2` some connected graph on `N` vertices has mean absorption time at most `C N`, for every
fitness `1 ≤ r ≤ r₀`, when one mutant starts at a uniformly random vertex. -/
theorem exists_linear (r₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj), G.Connected ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ r₀ →
        absorptionTime G r (uniformStart (Fin N)) ≤ ENNReal.ofReal (C * N) := by
  obtain ⟨ρ, hρ⟩ := exists_nat_ge (max r₀ 1)
  have hρ1 : 1 ≤ ρ := by exact_mod_cast (le_max_right r₀ 1).trans hρ
  have hρ0 : r₀ ≤ ρ := (le_max_left r₀ 1).trans hρ
  set q := 64 * ρ ^ 2 with hq
  set M₀ := (q ^ 2 + 3) * (ρ * (4 * ρ * (q ^ 2 + 2)) + 1) with hM₀
  set N₀ := (q ^ 2 + 2 * M₀) * (q ^ 2 * q) with hN₀
  set C₁ := Tower.const ρ (4 * ρ * ((q ^ 2 : ℕ) + 2)) (q ^ 2 : ℕ) N₀ with hC₁
  set C₂ : ℝ := 2 * ρ + (2 * (ρ : ℝ) + 1) * ρ * (N₀ : ℝ) ^ 3 * 2 with hC₂
  have hC1 : 0 ≤ C₁ := by
    rw [hC₁]
    unfold Tower.const
    have : 0 ≤ Real.log (1 + 4 * (ρ : ℝ) * ((q ^ 2 : ℕ) + 2)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    positivity
  have hC2 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun N hN => ?_⟩
  rcases le_or_gt N₀ N with h | h
  · obtain ⟨L, n, m, s, H, hm, hcard⟩ := Tower.exists_good hρ1 hq le_rfl h
    have hσ : Fintype.card (Tower.Vert (q ^ 2) n L s) = Fintype.card (Fin N) := by
      rw [hcard, Fintype.card_fin]
    let σ := Fintype.equivOfCardEq hσ
    let K : SimpleGraph (Fin N) := (Tower.graph (q ^ 2) n L s q).comap σ.symm
    have hσ' : ∀ u v, K.Adj (σ u) (σ v) ↔ (Tower.graph (q ^ 2) n L s q).Adj u v := by
      intro u v
      change (Tower.graph (q ^ 2) n L s q).Adj (σ.symm (σ u)) (σ.symm (σ v)) ↔ _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hK : K.Connected := by
      let e : K ≃g Tower.graph (q ^ 2) n L s q := ⟨σ.symm, Iff.rfl⟩
      exact e.connected_iff.2 H.connected
    have hne : Nonempty (Tower.Vert (q ^ 2) n L s) := H.connected.nonempty
    refine ⟨K, inferInstance, hK, fun r hr hr0 => ?_⟩
    rw [absorptionTime_iso σ hσ' H.degree_pos (by linarith)]
    refine (H.absorptionTime_le (M := N₀) (by exact_mod_cast hm) hr (hr0.trans hρ0)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hcard]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine ⟨⊤, inferInstance, ?_, fun r hr hr0 => ?_⟩
    · have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      exact SimpleGraph.connected_top
    · refine (absorptionTime_top_le (by rwa [Fintype.card_fin]) hr (hr0.trans hρ0)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [Fintype.card_fin]
      have h1 : (N : ℝ) ≤ N₀ := by exact_mod_cast h.le
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc _ ≤ C₂ := by rw [hC₂]; gcongr
        _ ≤ _ := by linarith

/-! ### Lower bound for every graph -/

section lower

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem sum_temp (hd : ∀ u, 0 < G.degree u) : ∑ v, temp G v = Fintype.card V := by
  have h1 : ∀ v, temp G v = ∑ u, if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0 := by
    intro v
    unfold temp
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp [G.adj_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ u, ∑ v, (if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0) = 1 := by
    intro u
    have h3 : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast (hd u).ne'
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h4 : (univ.filter fun v => G.Adj u v) = G.neighborFinset u := by
      ext v
      simp
    rw [h4, SimpleGraph.card_neighborFinset_eq_degree, mul_inv_cancel₀ h3]
  simp_rw [h2]
  simp

/-- **Theorem 1.2, lower bound for every graph.**  On every connected graph with `N ≥ 2` vertices
the mean absorption time is at least `N / (r + 1)`, for every fitness `r ≥ 1`. -/
theorem le_absorption (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 1 ≤ r) :
    ENNReal.ofReal (Fintype.card V / (r + 1)) ≤ absorptionTime G r (uniformStart V) := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have hr0 : 0 < r := by linarith
  have hN : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have ht : ∀ v, 0 ≤ temp G v := fun v => by
    unfold temp
    exact Finset.sum_nonneg fun u _ => by positivity
  set a : V → ℝ := fun v => Fintype.card V / (r + temp G v) with ha
  have ha0 : ∀ v, 0 ≤ a v := fun v => div_nonneg (by linarith) (by linarith [ht v])
  set f : Finset V → ℝ := fun X => ∑ v, if X = {v} then a v else 0 with hf
  have hf0 : ∀ X, 0 ≤ f X := fun X => Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact ha0 v
    · exact le_rfl
  have hf1 : ∀ v, f {v} = a v := by
    intro v
    rw [hf]
    dsimp only
    simp_rw [Finset.singleton_inj]
    rw [Finset.sum_ite_eq, ite_eq_left (mem_univ v)]
  have hf2 : ∀ X, (∀ v, X ≠ {v}) → f X = 0 := by
    intro X hX
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [ite_eq_right (hX v)]
  have h1 := le_absorptionTime (G := G) hG hV hr0 (uniformStart V) (f := f)
    (hf2 ∅ fun v h => (Finset.singleton_nonempty v).ne_empty h.symm).le
    (hf2 univ fun v h => by
      have := congrArg Finset.card h
      rw [Finset.card_univ, Finset.card_singleton] at this
      omega).le ?_
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
    rw [mean_uniform]
    simp_rw [hf1]
    have h2 := Finset.sq_sum_div_le_sum_sq_div univ (fun _ : V => (1 : ℝ))
      (g := fun v => r + temp G v) (fun v _ => by linarith [ht v])
    rw [Finset.sum_add_distrib, sum_temp hd] at h2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_pow] at h2
    have h3 : (Fintype.card V : ℝ)⁻¹ * ∑ v, a v = ∑ v, 1 / (r + temp G v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [ha]
      have : r + temp G v ≠ 0 := by linarith [ht v]
      field_simp
    rw [h3]
    refine le_trans (le_of_eq ?_) h2
    field_simp
  · intro X _ _
    have h0 : 0 ≤ bdOp G r f X := by
      have := bdOp_mono (G := G) hr0 (f := fun _ => 0) (g := f) hf0 X
      refine le_trans (le_of_eq ?_) this
      unfold bdOp
      simp
    by_cases hX : ∃ v, X = {v}
    swap
    · push Not at hX
      rw [hf2 X hX]
      linarith
    obtain ⟨v, rfl⟩ := hX
    have h2 := sub_bdOp (G := G) hd hr0 f {v}
    have h3 : ∑ u ∈ ({v} : Finset V)ᶜ, r * (∑ w ∈ ({v} : Finset V) with G.Adj w u,
        (G.degree w : ℝ)⁻¹) * (f {v} - f (insert u {v})) ≤ r * a v := by
      have h9 : ∀ u, ∑ w ∈ ({v} : Finset V) with G.Adj w u, (G.degree w : ℝ)⁻¹ =
          if G.Adj v u then (G.degree v : ℝ)⁻¹ else 0 := by
        intro u
        rw [Finset.sum_filter, Finset.sum_singleton]
      have h10 : ∑ u, (if G.Adj v u then (G.degree v : ℝ)⁻¹ else 0) = 1 := by
        have h3 : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast (hd v).ne'
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h4 : (univ.filter fun u => G.Adj v u) = G.neighborFinset v := by
          ext u
          simp
        rw [h4, SimpleGraph.card_neighborFinset_eq_degree, mul_inv_cancel₀ h3]
      have h11 : ∀ u, 0 ≤ if G.Adj v u then (G.degree v : ℝ)⁻¹ else 0 := fun u => by
        split_ifs <;> positivity
      calc _ ≤ ∑ u ∈ ({v} : Finset V)ᶜ,
            r * (if G.Adj v u then (G.degree v : ℝ)⁻¹ else 0) * a v := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [h9 u]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hr0.le (h11 u))
            rw [hf1 v]
            linarith [hf0 (insert u {v})]
        _ ≤ ∑ u, r * (if G.Adj v u then (G.degree v : ℝ)⁻¹ else 0) * a v :=
            Finset.sum_le_univ_sum_of_nonneg fun u =>
              mul_nonneg (mul_nonneg hr0.le (h11 u)) (ha0 v)
        _ = r * a v := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, h10, mul_one]
    have h4 : ∑ u ∈ ({v} : Finset V), (∑ w ∈ ({v} : Finset V)ᶜ with G.Adj w u,
        (G.degree w : ℝ)⁻¹) * (f {v} - f (({v} : Finset V).erase u)) ≤ temp G v * a v := by
      rw [Finset.sum_singleton]
      have h9 : (({v} : Finset V)ᶜ.filter fun w => G.Adj w v) = G.neighborFinset v := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton,
          SimpleGraph.mem_neighborFinset]
        constructor
        · exact fun h => h.2.symm
        · exact fun h => ⟨h.ne', h.symm⟩
      rw [h9]
      refine mul_le_mul_of_nonneg_left ?_ (ht v)
      rw [hf1 v]
      linarith [hf0 (({v} : Finset V).erase v)]
    have h5 : (r + temp G v) * a v = Fintype.card V := by
      rw [ha]
      exact mul_div_cancel₀ _ (by linarith [ht v])
    have h6 : ∑ w, fitR r {v} w = Fintype.card V - 1 + r := by
      rw [sum_fitR, Finset.card_singleton]
      push_cast
      ring
    rw [h6] at h2
    have h7 : (Fintype.card V - 1 + r) * (f {v} - bdOp G r f {v}) ≤
        (Fintype.card V - 1 + r) * 1 := by linarith
    have h8 := le_of_mul_le_mul_left h7 (by linarith)
    linarith

end lower

/-! ### The complete graph -/

namespace Complete

/-- `1 + 1/r + ... + 1/r^(k-1)`. -/
noncomputable def geo (r : ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, (r⁻¹) ^ i

theorem geo_zero (r : ℝ) : geo r 0 = 0 := by simp [geo]

theorem geo_one (r : ℝ) : geo r 1 = 1 := by simp [geo]

theorem geo_succ (r : ℝ) (k : ℕ) : geo r (k + 1) = geo r k + (r⁻¹) ^ k :=
  Finset.sum_range_succ _ _

/-- The function `geo` is harmonic for the number of mutants. -/
theorem geo_harmonic {r : ℝ} (hr : 0 < r) (k : ℕ) :
    r * (geo r (k + 1) - geo r (k + 2)) + (geo r (k + 1) - geo r k) = 0 := by
  rw [geo_succ r (k + 1), geo_succ r k, pow_succ]
  field_simp
  ring

theorem geo_nonneg {r : ℝ} (hr : 0 < r) (k : ℕ) : 0 ≤ geo r k :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem geo_pos {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 0 < k) : 0 < geo r k :=
  Finset.sum_pos (fun _ _ => by positivity) ⟨0, Finset.mem_range.2 hk⟩

theorem geo_mono {r : ℝ} (hr : 0 < r) {a b : ℕ} (h : a ≤ b) : geo r a ≤ geo r b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => by positivity

theorem geo_add_le {r : ℝ} (hr : 1 ≤ r) (a b : ℕ) : geo r (a + b) ≤ geo r a + geo r b := by
  unfold geo
  rw [Finset.sum_range_add]
  refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
  have h1 : 0 < r⁻¹ := by positivity
  have h2 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  rw [pow_add]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ h1.le h2)

/-- The mean time in the state with `j` mutants between two changes, up to a factor. -/
noncomputable def wait (r : ℝ) (N j : ℕ) : ℝ := (N - 1) * (N - j + r * j) / (j * (N - j))

theorem wait_zero (r : ℝ) (N : ℕ) : wait r N 0 = 0 := by simp [wait]

noncomputable def conv (r : ℝ) (N i : ℕ) : ℝ := ∑ j ∈ range i, wait r N j * geo r (i - j)

theorem conv_step {r : ℝ} (hr : 0 < r) (N k : ℕ) :
    r * (conv r N (k + 1) - conv r N (k + 2)) + (conv r N (k + 1) - conv r N k) =
      -(r * wait r N (k + 1)) := by
  have h1 : conv r N (k + 2) = ∑ j ∈ range (k + 1), wait r N j * geo r (k + 2 - j) +
      wait r N (k + 1) := by
    unfold conv
    rw [Finset.sum_range_succ]
    have : k + 2 - (k + 1) = 1 := by omega
    rw [this, geo_one, mul_one]
  have h2 : conv r N k = ∑ j ∈ range (k + 1), wait r N j * geo r (k - j) := by
    unfold conv
    rw [Finset.sum_range_succ, Nat.sub_self, geo_zero, mul_zero, add_zero]
  have h3 : conv r N (k + 1) = ∑ j ∈ range (k + 1), wait r N j * geo r (k + 1 - j) := rfl
  have h4 : r * (∑ j ∈ range (k + 1), wait r N j * geo r (k + 1 - j) -
      ∑ j ∈ range (k + 1), wait r N j * geo r (k + 2 - j)) +
      (∑ j ∈ range (k + 1), wait r N j * geo r (k + 1 - j) -
        ∑ j ∈ range (k + 1), wait r N j * geo r (k - j)) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
    have h5 : j + i + 1 - j = i + 1 := by omega
    have h6 : j + i + 2 - j = i + 2 := by omega
    have h7 : j + i - j = i := by omega
    rw [h5, h6, h7]
    linear_combination wait r N j * geo_harmonic hr i
  rw [h1, h2, h3]
  linear_combination h4

/-- The mean absorption time of the complete graph, starting from one mutant. -/
noncomputable def start (r : ℝ) (N : ℕ) : ℝ := r⁻¹ * conv r N N / geo r N

/-- The mean absorption time of the complete graph as a function of the number of mutants. -/
noncomputable def time (r : ℝ) (N i : ℕ) : ℝ := start r N * geo r i - r⁻¹ * conv r N i

theorem time_zero (r : ℝ) (N : ℕ) : time r N 0 = 0 := by simp [time, geo_zero, conv]

theorem time_self {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N) : time r N N = 0 := by
  unfold time start
  rw [div_mul_cancel₀ _ (geo_pos hr hN).ne', sub_self]

theorem time_one (r : ℝ) (N : ℕ) : time r N 1 = start r N := by
  simp [time, geo_one, conv, wait_zero]

theorem time_step {r : ℝ} (hr : 0 < r) (N k : ℕ) :
    r * (time r N (k + 1) - time r N (k + 2)) + (time r N (k + 1) - time r N k) =
      wait r N (k + 1) := by
  have h1 := geo_harmonic hr k
  have h2 := conv_step hr N k
  have h3 : r⁻¹ * (r * wait r N (k + 1)) = wait r N (k + 1) := by
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  unfold time
  linear_combination start r N * h1 - r⁻¹ * h2 + h3

theorem time_nonneg {r : ℝ} (hr : 0 < r) {N i : ℕ} (hi : i ≤ N) : 0 ≤ time r N i := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (range (N + 1)) (time r N)
    ⟨0, Finset.mem_range.2 (by omega)⟩
  have hk' : k ≤ N := by
    have := Finset.mem_range.1 hk
    omega
  refine le_trans ?_ (hmin i (Finset.mem_range.2 (by omega)))
  by_contra! h
  have h0 : k ≠ 0 := by
    rintro rfl
    rw [time_zero] at h
    exact lt_irrefl _ h
  have h1 : k ≠ N := by
    rintro rfl
    rw [time_self hr (by omega)] at h
    exact lt_irrefl _ h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h2 := time_step hr N j
  have h3 := hmin j (Finset.mem_range.2 (by omega))
  have h4 := hmin (j + 2) (Finset.mem_range.2 (by omega))
  have h5 : 0 < wait r N (j + 1) := by
    have h6 : ((j + 1 : ℕ) : ℝ) < N := by exact_mod_cast (by omega : j + 1 < N)
    have h7 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have h8 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    unfold wait
    exact div_pos (mul_pos (by linarith) (by linarith [mul_pos hr h7])) (mul_pos h7 (by linarith))
  have h9 : r * (time r N (j + 1) - time r N (j + 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
  linarith

/-- The mean absorption time of the complete graph is of order `N log N`. -/
theorem le_start {r : ℝ} (hr : 1 ≤ r) {N : ℕ} (hN : 2 ≤ N) :
    (N - 1) / (2 * r) * Real.log (N / 2) ≤ start r N := by
  have hr0 : 0 < r := by linarith
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hS : 0 < geo r N := geo_pos hr0 (by omega)
  -- every state
  have hw : ∀ j < N, 0 ≤ wait r N j := by
    intro j hj
    have h1 : (j : ℝ) < N := by exact_mod_cast hj
    unfold wait
    have h2 : 0 ≤ r * (j : ℝ) := by positivity
    exact div_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by positivity) (by linarith))
  -- the states up to `N / 2`
  have h1 : ∀ i < N / 2, ((N : ℝ) - 1) * ((i : ℝ) + 1)⁻¹ * (geo r N / 2) ≤
      wait r N (i + 1) * geo r (N - (i + 1)) := by
    intro i hi
    have h2 : (i + 1) + (i + 1) ≤ N := by omega
    have h3 : ((i + 1 : ℕ) : ℝ) < N := by exact_mod_cast (by omega : i + 1 < N)
    have h4 : (0 : ℝ) < (i + 1 : ℕ) := by positivity
    have h5 : ((N : ℝ) - 1) * ((i : ℝ) + 1)⁻¹ ≤ wait r N (i + 1) := by
      unfold wait
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (mul_pos h4 (by linarith))]
      push_cast at h3 h4 ⊢
      have h6 : 0 ≤ ((N : ℝ) - 1) * (r * (i + 1)) * (i + 1) :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
      nlinarith
    have h6 : geo r N / 2 ≤ geo r (N - (i + 1)) := by
      have h7 := geo_add_le hr (N - (i + 1)) (i + 1)
      have h8 : N - (i + 1) + (i + 1) = N := by omega
      rw [h8] at h7
      have h9 := geo_mono hr0 (show i + 1 ≤ N - (i + 1) by omega)
      linarith
    exact mul_le_mul h5 h6 (by positivity) (hw _ (by omega))
  have h2 : ((N : ℝ) - 1) * (geo r N / 2) * Real.log (N / 2) ≤ conv r N N := by
    have h3 : ((harmonic (N / 2) : ℚ) : ℝ) = ∑ i ∈ range (N / 2), ((i : ℝ) + 1)⁻¹ := by
      unfold harmonic
      push_cast
      rfl
    have h4 : Real.log (N / 2) ≤ ∑ i ∈ range (N / 2), ((i : ℝ) + 1)⁻¹ := by
      rw [← h3]
      refine le_trans (Real.log_le_log (by positivity) ?_) (log_add_one_le_harmonic (N / 2))
      have h5 : N < 2 * (N / 2 + 1) := by omega
      have h6 : (N : ℝ) < 2 * ((N / 2 : ℕ) + 1) := by exact_mod_cast h5
      push_cast
      linarith
    calc _ ≤ ((N : ℝ) - 1) * (geo r N / 2) * ∑ i ∈ range (N / 2), ((i : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg (by linarith) (by positivity))
      _ = ∑ i ∈ range (N / 2), ((N : ℝ) - 1) * ((i : ℝ) + 1)⁻¹ * (geo r N / 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ range (N / 2), wait r N (i + 1) * geo r (N - (i + 1)) :=
          Finset.sum_le_sum fun i hi => h1 i (Finset.mem_range.1 hi)
      _ ≤ ∑ j ∈ range (N / 2 + 1), wait r N j * geo r (N - j) := by
          rw [Finset.sum_range_succ', wait_zero, zero_mul, add_zero]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun j hj _ => mul_nonneg (hw j (Finset.mem_range.1 hj)) (geo_nonneg hr0 _)
  unfold start
  rw [le_div_iff₀ hS]
  calc (N - 1) / (2 * r) * Real.log (N / 2) * geo r N =
        r⁻¹ * (((N : ℝ) - 1) * (geo r N / 2) * Real.log (N / 2)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step on the complete graph, for a function of the number of mutants. -/
theorem sub_bdOp_top (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r) (g : ℕ → ℝ) (X : Finset V) :
    ((Fintype.card V : ℝ) + (r - 1) * #X) *
      (g #X - bdOp (⊤ : SimpleGraph V) r (fun Y => g #Y) X) =
      #X * (Fintype.card V - #X) / (Fintype.card V - 1) *
        (r * (g #X - g (#X + 1)) + (g #X - g (#X - 1))) := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hN : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have hdeg : ∀ v : V, ((⊤ : SimpleGraph V).degree v : ℝ) = Fintype.card V - 1 := by
    intro v
    rw [degree_top', Nat.cast_sub (by omega), Nat.cast_one]
  have hd : ∀ v : V, 0 < (⊤ : SimpleGraph V).degree v := by
    intro v
    rw [degree_top']
    omega
  have hc : (#Xᶜ : ℝ) = Fintype.card V - #X := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ X)]
  rw [← sum_fitR, sub_bdOp hd hr (fun Y => g #Y) X]
  have h1 : ∀ v ∈ Xᶜ, r * (∑ u ∈ X with (⊤ : SimpleGraph V).Adj u v,
      ((⊤ : SimpleGraph V).degree u : ℝ)⁻¹) * (g #X - g #(insert v X)) =
      r * (#X * ((Fintype.card V : ℝ) - 1)⁻¹) * (g #X - g (#X + 1)) := by
    intro v hv
    rw [Finset.mem_compl] at hv
    have h2 : (X.filter fun u => (⊤ : SimpleGraph V).Adj u v) = X := by
      refine Finset.filter_true_of_mem fun u hu => ?_
      rw [SimpleGraph.top_adj]
      rintro rfl
      exact hv hu
    rw [h2, Finset.card_insert_of_notMem hv]
    simp_rw [hdeg]
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∀ v ∈ X, (∑ u ∈ Xᶜ with (⊤ : SimpleGraph V).Adj u v,
      ((⊤ : SimpleGraph V).degree u : ℝ)⁻¹) * (g #X - g #(X.erase v)) =
      (((Fintype.card V : ℝ) - #X) * ((Fintype.card V : ℝ) - 1)⁻¹) * (g #X - g (#X - 1)) := by
    intro v hv
    have h3 : (Xᶜ.filter fun u => (⊤ : SimpleGraph V).Adj u v) = Xᶜ := by
      refine Finset.filter_true_of_mem fun u hu => ?_
      rw [SimpleGraph.top_adj]
      rintro rfl
      exact (Finset.mem_compl.1 hu) hv
    rw [h3, Finset.card_erase_of_mem hv]
    simp_rw [hdeg]
    rw [Finset.sum_const, nsmul_eq_mul, hc]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, hc]
  ring

theorem wait_mul {r n x : ℝ} (hx : 0 < x) (hxn : x < n) (hn : 1 < n) :
    x * (n - x) / (n - 1) * ((n - 1) * (n - x + r * x) / (x * (n - x))) = n + (r - 1) * x := by
  have h1 : n - x ≠ 0 := by linarith
  have h2 : n - 1 ≠ 0 := by linarith
  have h3 : x ≠ 0 := hx.ne'
  field_simp
  ring

/-- The function `time` solves the equation for the mean absorption time. -/
theorem time_bdOp (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r) {X : Finset V} (h0 : X ≠ ∅)
    (h1 : X ≠ univ) :
    bdOp (⊤ : SimpleGraph V) r (fun Y => time r (Fintype.card V) #Y) X + 1 =
      time r (Fintype.card V) #X := by
  have hN : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have h2 : 0 < #X := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 h0)
  have h3 : #X < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 h1)
  have h2' : (0 : ℝ) < #X := by exact_mod_cast h2
  have h3' : (#X : ℝ) < Fintype.card V := by exact_mod_cast h3
  have h4 := sub_bdOp_top hV hr (time r (Fintype.card V)) X
  obtain ⟨k, hk⟩ : ∃ k, #X = k + 1 := ⟨#X - 1, by omega⟩
  have h5 := time_step hr (Fintype.card V) k
  have h6 : #X - 1 = k := by omega
  rw [h6] at h4
  rw [← hk, show k + 2 = #X + 1 by omega] at h5
  rw [h5] at h4
  have h7 : #X * ((Fintype.card V : ℝ) - #X) / (Fintype.card V - 1) * wait r (Fintype.card V) #X =
      (Fintype.card V : ℝ) + (r - 1) * #X := by
    exact wait_mul h2' h3' (by linarith)
  rw [h7] at h4
  have h10 : (Fintype.card V : ℝ) + (r - 1) * #X ≠ 0 := by
    have : 0 < r * (#X : ℝ) := mul_pos hr h2'
    linarith
  have h11 := mul_left_cancel₀ h10 (h4.trans (mul_one _).symm)
  linarith

end Complete

/-- **The mean absorption time on the complete graph, exactly**, for every fitness `r > 0`: with
`S k = 1 + 1/r + ... + 1/r^(k-1)` it is
`(N - 1) / (r S N) * ∑ j < N, S (N - j) (N - j + r j) / (j (N - j))` (the sum starts at `j = 1`). -/
theorem absorptionTime_complete {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r) :
    absorptionTime (⊤ : SimpleGraph V) r (uniformStart V) =
      ENNReal.ofReal (Complete.start r (Fintype.card V)) := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h1 : mean (uniformStart V) (fun Y => Complete.time r (Fintype.card V) #Y) =
      Complete.start r (Fintype.card V) := by
    rw [mean_uniform]
    simp_rw [Finset.card_singleton]
    rw [Complete.time_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  rw [← h1]
  refine le_antisymm ?_ ?_
  · exact absorptionTime_le (G := (⊤ : SimpleGraph V)) SimpleGraph.connected_top hV hr
      (uniformStart V) (fun X => Complete.time_nonneg hr (Finset.card_le_univ X))
      (fun X h0 h1 => (Complete.time_bdOp hV hr h0 h1).le)
  · exact le_absorptionTime (G := (⊤ : SimpleGraph V)) SimpleGraph.connected_top hV hr
      (uniformStart V)
      (by rw [Finset.card_empty, Complete.time_zero])
      (by rw [Finset.card_univ, Complete.time_self hr (by omega)])
      (fun X h0 h1 => (Complete.time_bdOp hV hr h0 h1).ge)

/-- **Theorem 1.2, lower bound for the complete graph.**  On the complete graph with `N ≥ 2`
vertices the mean absorption time is at least `(N - 1) / (2 r) * log (N / 2)`, for every fitness
`r ≥ 1`. -/
theorem le_absorption_complete {V : Type*} [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V)
    {r : ℝ} (hr : 1 ≤ r) :
    ENNReal.ofReal ((Fintype.card V - 1) / (2 * r) * Real.log (Fintype.card V / 2)) ≤
      absorptionTime (⊤ : SimpleGraph V) r (uniformStart V) := by
  rw [absorptionTime_complete hV (by linarith)]
  exact ENNReal.ofReal_le_ofReal (Complete.le_start hr hV)

/-! ### The complete graph is not the fastest -/

/-- **For every range of fitness values and every factor `K`, one graph beats the complete graph by
the factor `K` in mean absorption time, for all fitness values in the range at once, as soon as
the number of vertices is large.** -/
theorem complete_not_fastest_factor (r₀ K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj), G.Connected ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ r₀ → ENNReal.ofReal K * absorptionTime G r (uniformStart (Fin N)) <
        absorptionTime (⊤ : SimpleGraph (Fin N)) r (uniformStart (Fin N)) := by
  obtain ⟨C, hC, h⟩ := exists_linear r₀
  set b : ℝ := 4 * max r₀ 1 * (max K 0 * C) + 1 with hb
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * Real.exp b)
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : 2 * Real.exp b ≤ N := hN₀.trans (by exact_mod_cast (le_max_left _ _).trans hN)
  obtain ⟨G, inst, hG, hT⟩ := h N hN2
  refine ⟨G, inst, hG, fun r hr hr0 => ?_⟩
  have h1 := le_absorption_complete (V := Fin N) (by rwa [Fintype.card_fin]) hr
  rw [Fintype.card_fin] at h1
  refine lt_of_lt_of_le ?_ h1
  have h2 : b ≤ Real.log (N / 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hK : 0 ≤ max K 0 := le_max_right _ _
  have hr1 : r ≤ max r₀ 1 := hr0.trans (le_max_left _ _)
  have hr2 : 0 < max r₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hb0 : 0 < b := by positivity
  have h3 : max K 0 * (C * N) < (N - 1) / (2 * r) * Real.log (N / 2) := by
    have h4 : (N : ℝ) / (4 * max r₀ 1) ≤ (N - 1) / (2 * r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc max K 0 * (C * N) = N / (4 * max r₀ 1) * (b - 1) := by
          rw [hb]
          field_simp
          ring
      _ < N / (4 * max r₀ 1) * b := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul h4 h2 hb0.le (div_nonneg (by linarith) (by positivity))
  calc ENNReal.ofReal K * absorptionTime G r (uniformStart (Fin N))
      ≤ ENNReal.ofReal (max K 0) * ENNReal.ofReal (C * N) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (hT r hr hr0)
    _ = ENNReal.ofReal (max K 0 * (C * N)) := (ENNReal.ofReal_mul hK).symm
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) h3)).2 h3

/-- **The third question of the paper, answered no for every fitness `r ≥ 1`.**  For every `r₀` and
all large `N` some connected graph on `N` vertices has a smaller mean absorption time than the
complete graph, for all `1 ≤ r ≤ r₀` at once. -/
theorem complete_not_fastest (r₀ : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj), G.Connected ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ r₀ → absorptionTime G r (uniformStart (Fin N)) <
        absorptionTime (⊤ : SimpleGraph (Fin N)) r (uniformStart (Fin N)) := by
  obtain ⟨N₀, h⟩ := complete_not_fastest_factor r₀ 1
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨G, inst, hG, hT⟩ := h N hN
  refine ⟨G, inst, hG, fun r hr hr0 => ?_⟩
  have := hT r hr hr0
  rwa [ENNReal.ofReal_one, one_mul] at this

end Fixation

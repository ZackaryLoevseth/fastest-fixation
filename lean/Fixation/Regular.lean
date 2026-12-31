import Fixation.Complete
import Fixation.Slope

/-!
Among the connected regular graphs the complete graph is the fastest, for every fitness `r > 0`,
every starting vertex and each of the three mean times (absorption, fixation, extinction).

This is a version of a theorem of Haslegrave and Puljiz.  The proof compares with one test function:
a function of the number `k` of mutants, plus a nonnegative function of `k` times the amount by
which the boundary of the set of mutants is smaller than on the complete graph.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

set_option linter.unusedSectionVars false

/-! ### Two sequences -/

/-- The mean time on the complete graph: a solution of a second-order recurrence. -/
theorem exists_tau {r : ℝ} (hr : 0 < r) (w : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ τ N = 0 ∧
      ∀ k, (1 + r) * τ (k + 1) - r * τ (k + 2) - τ k = w (k + 1) := by
  let D : ℕ → ℝ := fun n => Nat.rec 0 (fun k d => r⁻¹ * (d + w (k + 1))) n
  have hD : ∀ k, D (k + 1) = r⁻¹ * (D k + w (k + 1)) := fun k => rfl
  set s : ℕ → ℝ := fun k => ∑ j ∈ range k, r⁻¹ ^ j with hs
  set P : ℕ → ℝ := fun k => ∑ j ∈ range k, D j with hP
  have hsN : 0 < s N := Finset.sum_pos (fun j _ => by positivity) (by simpa using hN.ne')
  refine ⟨fun k => P N / s N * s k - P k, by simp [hs, hP], ?_, fun k => ?_⟩
  · dsimp only
    rw [div_mul_cancel₀ _ hsN.ne', sub_self]
  · have h1 : s (k + 2) = s (k + 1) + r⁻¹ ^ (k + 1) := Finset.sum_range_succ _ _
    have h2 : s (k + 1) = s k + r⁻¹ ^ k := Finset.sum_range_succ _ _
    have h3 : P (k + 2) = P (k + 1) + D (k + 1) := Finset.sum_range_succ _ _
    have h4 : P (k + 1) = P k + D k := Finset.sum_range_succ _ _
    have h5 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    dsimp only
    rw [h3, h4, h1, h2, hD, pow_succ]
    linear_combination (P N / s N * -(r⁻¹ ^ k) + (D k + w (k + 1))) * h5

/-- The weight of the boundary term in the test function. -/
theorem exists_weight {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 2 ≤ N) {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∃ b : ℕ → ℝ, (∀ k, 0 ≤ b k) ∧ b 0 = 0 ∧ b N = 0 ∧ ∀ k, k + 1 < N →
      (1 + r) * b (k + 1) - r * (b (k + 2) * (1 - 2 / ((N : ℝ) - (k + 1)))) -
        b k * (1 - 2 / ((k : ℝ) + 1)) = w (k + 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set θ : ℝ := 1 - 2 / N with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, div_le_one hN0]
    exact hN2
  have hθ1 : θ < 1 := by
    rw [hθ]
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  let up : ℕ → ℝ := fun k => max 0 (1 - 2 / ((N : ℝ) - k))
  let dn : ℕ → ℝ := fun k => max 0 (1 - 2 / (k : ℝ))
  have hup : ∀ k, 0 ≤ up k := fun k => le_max_left _ _
  have hdn : ∀ k, 0 ≤ dn k := fun k => le_max_left _ _
  have hup1 : ∀ k, k < N → up k ≤ θ := by
    intro k hk
    have h : (0 : ℝ) < N - k := by
      have : (k : ℝ) < N := by exact_mod_cast hk
      linarith
    refine max_le hθ0 (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_two h ?_) 1)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdn1 : ∀ k, 0 < k → k < N → dn k ≤ θ := by
    intro k h0 hk
    have h : (0 : ℝ) < k := by exact_mod_cast h0
    have h' : (k : ℝ) ≤ N := by exact_mod_cast hk.le
    exact max_le hθ0 (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_two h h') 1)
  let T : (ℕ → ℝ) → ℕ → ℝ := fun f k =>
    if 0 < k ∧ k < N then (r * (up k * f (k + 1)) + dn k * f (k - 1)) / (1 + r) else 0
  let g : ℕ → ℝ := fun k => if 0 < k ∧ k < N then w k / (1 + r) else 0
  have hg0 : ∀ k, 0 ≤ g k := by
    intro k
    simp only [g]
    split_ifs
    · exact div_nonneg (hw k) (by linarith)
    · exact le_rfl
  set B : ℝ := ∑ i ∈ range N, g i with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => hg0 i
  have hgB : ∀ k, g k ≤ B := by
    intro k
    by_cases hk : k < N
    · exact Finset.single_le_sum (fun i _ => hg0 i) (Finset.mem_range.2 hk)
    · have : g k = 0 := ite_eq_right fun h => hk h.2
      rw [this]
      exact hB0
  have h1 : ∀ j k, 0 ≤ T^[j] g k ∧ T^[j] g k ≤ B * θ ^ j := by
    intro j
    induction j with
    | zero => exact fun k => ⟨hg0 k, by simpa using hgB k⟩
    | succ j ih =>
      intro k
      rw [Function.iterate_succ_apply']
      simp only [T]
      split_ifs with hk
      · have h2 := ih (k + 1)
        have h3 := ih (k - 1)
        constructor
        · exact div_nonneg (add_nonneg (mul_nonneg hr.le (mul_nonneg (hup k) h2.1))
            (mul_nonneg (hdn k) h3.1)) (by linarith)
        · rw [div_le_iff₀ (by linarith)]
          have h4 : up k * T^[j] g (k + 1) ≤ θ * (B * θ ^ j) :=
            mul_le_mul (hup1 k hk.2) h2.2 h2.1 hθ0
          have h5 : dn k * T^[j] g (k - 1) ≤ θ * (B * θ ^ j) :=
            mul_le_mul (hdn1 k hk.1 hk.2) h3.2 h3.1 hθ0
          have h6 := mul_le_mul_of_nonneg_left h4 hr.le
          rw [pow_succ]
          nlinarith
      · exact ⟨le_rfl, mul_nonneg hB0 (pow_nonneg hθ0 _)⟩
  have h2 : ∀ k, Summable fun j => T^[j] g k := fun k =>
    Summable.of_nonneg_of_le (fun j => (h1 j k).1) (fun j => (h1 j k).2)
      ((summable_geometric_of_lt_one hθ0 hθ1).mul_left B)
  have h3 : ∀ k, ∑' j, T^[j] g k = g k + ∑' j, T (T^[j] g) k := by
    intro k
    rw [(h2 k).tsum_eq_zero_add]
    simp_rw [Function.iterate_succ_apply']
    rfl
  have h4 : ∀ k, ¬(0 < k ∧ k < N) → ∑' j, T^[j] g k = 0 := by
    intro k hk
    rw [h3 k]
    have h5 : g k = 0 := ite_eq_right hk
    have h6 : ∀ j, T (T^[j] g) k = 0 := fun j => ite_eq_right hk
    simp_rw [h6, h5, tsum_zero, add_zero]
  refine ⟨fun k => ∑' j, T^[j] g k, fun k => tsum_nonneg fun j => (h1 j k).1, h4 0 (by omega),
    h4 N (by omega), fun k hk => ?_⟩
  have h5 : (1 + r) * ∑' j, T^[j] g (k + 1) = w (k + 1) +
      (r * (up (k + 1) * ∑' j, T^[j] g (k + 2)) + dn (k + 1) * ∑' j, T^[j] g k) := by
    have h6 : ∀ j, T (T^[j] g) (k + 1) =
        (r * (up (k + 1) * T^[j] g (k + 2)) + dn (k + 1) * T^[j] g k) / (1 + r) := fun j =>
      ite_eq_left ⟨Nat.succ_pos k, hk⟩
    have h7 : g (k + 1) = w (k + 1) / (1 + r) := ite_eq_left ⟨Nat.succ_pos k, hk⟩
    rw [h3 (k + 1), h7]
    simp_rw [h6]
    rw [tsum_div_const, Summable.tsum_add (((h2 _).mul_left _).mul_left _) ((h2 _).mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
    field_simp
  have h6 : up (k + 1) * ∑' j, T^[j] g (k + 2) =
      ∑' j, T^[j] g (k + 2) * (1 - 2 / ((N : ℝ) - (k + 1))) := by
    rw [tsum_mul_right, mul_comm]
    by_cases hk2 : k + 2 = N
    · have h8 : ∑' j, T^[j] g (k + 2) = 0 := h4 _ (by omega)
      rw [h8, zero_mul, zero_mul]
    · congr 1
      have h8 : (2 : ℝ) ≤ N - (k + 1) := by
        have : ((k + 3 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : k + 3 ≤ N)
        push_cast at this
        linarith
      simp only [up]
      push_cast
      refine max_eq_right (sub_nonneg.2 ?_)
      rw [div_le_one (by linarith)]
      exact h8
  have h7 : dn (k + 1) * ∑' j, T^[j] g k = (∑' j, T^[j] g k) * (1 - 2 / ((k : ℝ) + 1)) := by
    rw [mul_comm]
    by_cases hk2 : k = 0
    · have h8 : ∑' j, T^[j] g k = 0 := h4 _ (by omega)
      rw [h8, zero_mul, zero_mul]
    · congr 1
      have h8 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ k + 1)
      simp only [dn]
      push_cast
      refine max_eq_right (sub_nonneg.2 ?_)
      rw [div_le_one (by linarith)]
      exact h8
  rw [tsum_mul_right] at h6
  dsimp only
  rw [h6, h7] at h5
  linarith

/-! ### The boundary of a set in a regular graph -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- The rate at which offspring of `X` lands on `v`. -/
noncomputable def hits (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) : ℝ :=
  ∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹

/-- The number of edges between `X` and its complement, divided by the degree. -/
noncomputable def edgeCut (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℝ :=
  ∑ v ∈ Xᶜ, hits G X v

/-- The value of `edgeCut` on the complete graph with `N` vertices for a set of `k` vertices. -/
noncomputable def cutTop (N : ℕ) (k : ℕ) : ℝ := k * ((N : ℝ) - k) / ((N : ℝ) - 1)

section Regular

variable (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
include hreg hd

theorem hits_eq (X : Finset V) (v : V) : hits G X v = (d : ℝ)⁻¹ * #{u ∈ X | G.Adj u v} := by
  unfold hits
  rw [Finset.sum_congr rfl fun u _ => by rw [hreg.degree_eq u], Finset.sum_const, nsmul_eq_mul,
    mul_comm]

theorem hits_add_hits_compl (X : Finset V) (v : V) : hits G X v + hits G Xᶜ v = 1 := by
  rw [hits_eq hreg hd, hits_eq hreg hd, ← mul_add, ← Nat.cast_add, ← Finset.card_union_of_disjoint,
    ← Finset.filter_union, Finset.union_compl]
  · have h : ({u | G.Adj u v} : Finset V) = G.neighborFinset v := by
      ext u
      simp [G.adj_comm]
    rw [h, SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v]
    exact inv_mul_cancel₀ (by exact_mod_cast hd.ne')
  · exact Finset.disjoint_filter_filter disjoint_compl_right

theorem edgeCut_compl (X : Finset V) : edgeCut G Xᶜ = edgeCut G X := by
  unfold edgeCut
  rw [compl_compl]
  simp_rw [hits_eq hreg hd]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp only [G.adj_comm]

theorem edgeCut_insert {X : Finset V} {v : V} (hv : v ∉ X) :
    edgeCut G (insert v X) = edgeCut G X + 1 - 2 * hits G X v := by
  have hv' : v ∈ Xᶜ := Finset.mem_compl.2 hv
  have h1 : (insert v X)ᶜ = Xᶜ.erase v := by
    ext w
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or]
  have h2 : ∀ w ∈ Xᶜ.erase v, hits G (insert v X) w =
      hits G X w + if G.Adj w v then (G.degree w : ℝ)⁻¹ else 0 := by
    intro w _
    unfold hits
    rw [Finset.sum_filter, Finset.sum_insert hv, ← Finset.sum_filter, add_comm]
    simp only [G.adj_comm v w, hreg.degree_eq v, hreg.degree_eq w]
  have h3 : edgeCut G X = hits G X v + ∑ w ∈ Xᶜ.erase v, hits G X w :=
    (Finset.add_sum_erase Xᶜ _ hv').symm
  have h4 : hits G Xᶜ v = ∑ w ∈ Xᶜ.erase v, if G.Adj w v then (G.degree w : ℝ)⁻¹ else 0 := by
    unfold hits
    rw [Finset.sum_filter, ← Finset.add_sum_erase Xᶜ _ hv', ite_eq_right (G.loopless.irrefl v),
      zero_add]
  have h5 := hits_add_hits_compl hreg hd X v
  have h6 : edgeCut G (insert v X) = ∑ w ∈ Xᶜ.erase v, hits G (insert v X) w := by
    unfold edgeCut
    rw [h1]
  rw [h6, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← h4]
  linarith

theorem edgeCut_erase {X : Finset V} {v : V} (hv : v ∈ X) :
    edgeCut G (X.erase v) = edgeCut G X + 1 - 2 * hits G Xᶜ v := by
  have h1 : (X.erase v)ᶜ = insert v Xᶜ := by
    ext w
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_and_or, not_not]
  rw [← edgeCut_compl hreg hd, h1, edgeCut_insert hreg hd (by simpa using hv),
    edgeCut_compl hreg hd]

theorem edgeCut_singleton (v : V) : edgeCut G {v} = 1 := by
  have h := edgeCut_insert hreg hd (Finset.notMem_empty v)
  have h1 : hits G ∅ v = 0 := by simp [hits]
  have h2 : edgeCut G ∅ = 0 := by simp [edgeCut, hits]
  rw [h1, h2] at h
  simpa using h

theorem edgeCut_nonneg (X : Finset V) : 0 ≤ edgeCut G X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- The one-step loss of a function that depends on the number `k` of mutants and, through `β k`, on
the boundary of the set of mutants. -/
theorem loss_test [Nonempty V] {r : ℝ} (hr : 0 < r) (τ β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    {X : Finset V} {k : ℕ} (hk : #X = k + 1) (hk' : k + 1 < Fintype.card V) :
    (∑ w, fitR r X w) * ((τ #X - β #X * edgeCut G X) -
      bdOp G r (fun Y => τ #Y - β #Y * edgeCut G Y) X) ≤
      edgeCut G X * ((1 + r) * (τ (k + 1) - β (k + 1) * edgeCut G X) -
        r * (τ (k + 2) - β (k + 2) * (1 + (1 - 2 / ((Fintype.card V : ℝ) - (k + 1))) *
          edgeCut G X)) -
        (τ k - β k * (1 + (1 - 2 / ((k : ℝ) + 1)) * edgeCut G X))) := by
  have hd' : ∀ u, 0 < G.degree u := fun u => by rw [hreg.degree_eq u]; exact hd
  rw [sub_bdOp hd' hr (fun Y => τ #Y - β #Y * edgeCut G Y) X]
  set c := edgeCut G X with hc
  have h1 : ∀ v ∈ Xᶜ, r * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      ((τ #X - β #X * c) - (τ #(insert v X) - β #(insert v X) * edgeCut G (insert v X))) =
      r * ((τ (k + 1) - β (k + 1) * c) - (τ (k + 2) - β (k + 2) * (c + 1))) * hits G X v -
        2 * r * β (k + 2) * hits G X v ^ 2 := by
    intro v hv
    have hv' := Finset.mem_compl.1 hv
    rw [Finset.card_insert_of_notMem hv', hk, edgeCut_insert hreg hd hv']
    unfold hits
    ring
  have h2 : ∀ v ∈ X, (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      ((τ #X - β #X * c) - (τ #(X.erase v) - β #(X.erase v) * edgeCut G (X.erase v))) =
      ((τ (k + 1) - β (k + 1) * c) - (τ k - β k * (c + 1))) * hits G Xᶜ v -
        2 * β k * hits G Xᶜ v ^ 2 := by
    intro v hv
    rw [Finset.card_erase_of_mem hv, hk, edgeCut_erase hreg hd hv, Nat.add_sub_cancel]
    unfold hits
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h3 : ∑ v ∈ Xᶜ, hits G X v = c := rfl
  have h4 : ∑ v ∈ X, hits G Xᶜ v = c := by
    have := edgeCut_compl hreg hd X
    unfold edgeCut at this
    rw [compl_compl] at this
    exact this
  have h5 : (#Xᶜ : ℝ) = Fintype.card V - (k + 1) := by
    rw [Finset.card_compl, hk, Nat.cast_sub hk'.le]
    push_cast
    ring
  have h6 : (0 : ℝ) < Fintype.card V - (k + 1) := by
    have : ((k + 1 : ℕ) : ℝ) < Fintype.card V := by exact_mod_cast hk'
    push_cast at this
    linarith
  have h7 : c ^ 2 / (Fintype.card V - (k + 1)) ≤ ∑ v ∈ Xᶜ, hits G X v ^ 2 := by
    rw [div_le_iff₀ h6, ← h5, ← h3, mul_comm]
    exact sq_sum_le_card_mul_sum_sq
  have h8 : c ^ 2 / (k + 1) ≤ ∑ v ∈ X, hits G Xᶜ v ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← h4, mul_comm]
    have : ((k : ℝ) + 1) = #X := by rw [hk]; push_cast; ring
    rw [this]
    exact sq_sum_le_card_mul_sum_sq
  rw [h3, h4]
  have h9 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (mul_nonneg zero_le_two hr.le) (hβ (k + 2)))
  have h10 := mul_le_mul_of_nonneg_left h8 (mul_nonneg zero_le_two (hβ k))
  have e1 : c * (2 / ((Fintype.card V : ℝ) - (k + 1)) * c) =
      2 * (c ^ 2 / (Fintype.card V - (k + 1))) := by ring
  have e2 : c * (2 / ((k : ℝ) + 1) * c) = 2 * (c ^ 2 / (k + 1)) := by ring
  linear_combination h9 + h10 + r * β (k + 2) * e1 + β k * e2

end Regular

/-! ### Sums over time -/

section Total

variable (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r)
include hG hV hr

theorem summable_iter (g : Finset V → ℝ) (X : Finset V) :
    Summable fun t => (bdOp G r)^[t] (inside g) X := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  obtain ⟨t₁, ht, h⟩ := exists_small_of_connected hG hd hr
  set Q : ℝ := ∑ Y, |g Y| with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∀ Y, |g Y| ≤ Q := fun Y =>
    Finset.single_le_sum (f := fun Y => |g Y|) (fun _ _ => abs_nonneg _) (mem_univ Y)
  refine Summable.of_norm_bounded ((summable_block ht).mul_left Q) fun t => ?_
  rw [Real.norm_eq_abs, abs_le]
  have h2 := alive_le_half_pow hd hr h t X
  have h3 := mul_le_mul_of_nonneg_left h2 hQ0
  have h4 : (bdOp G r)^[t] (inside g) X ≤ Q * alive G r t X := by
    rw [alive_eq, ← smul_eq_mul, ← Pi.smul_apply, ← iter_smul]
    refine iter_mono hr t (fun Y => ?_) X
    rw [Pi.smul_apply, smul_eq_mul]
    unfold inside
    split_ifs
    · rw [mul_zero]
    · rw [mul_one]
      exact (le_abs_self _).trans (h1 Y)
  have h5 : -Q * alive G r t X ≤ (bdOp G r)^[t] (inside g) X := by
    rw [alive_eq, ← smul_eq_mul, ← Pi.smul_apply, ← iter_smul]
    refine iter_mono hr t (fun Y => ?_) X
    rw [Pi.smul_apply, smul_eq_mul]
    unfold inside
    split_ifs
    · rw [mul_zero]
    · rw [mul_one]
      linarith [(abs_le.1 (h1 Y)).1]
  constructor <;> linarith

/-- A function that loses at most `g` in a step on average is at most the sum of all later `g`. -/
theorem le_total {f g : Finset V → ℝ} (hf0 : f ∅ ≤ 0) (hf1 : f univ ≤ 0)
    (h : ∀ X, X ≠ ∅ → X ≠ univ → f X - bdOp G r f X ≤ g X) (X : Finset V) :
    f X ≤ ∑' t, (bdOp G r)^[t] (inside g) X := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  obtain ⟨Y, -, hY⟩ := Finset.exists_max_image univ f ⟨∅, mem_univ _⟩
  have h1 := (summable_iter hG hV hr g X).hasSum.tendsto_sum_nat.add
    ((tendsto_alive hG hV hr X).const_mul (f Y))
  rw [mul_zero, add_zero] at h1
  exact ge_of_tendsto' h1 fun n => le_sum_of_sub hd hr hf0 hf1 (fun Z => hY Z (mem_univ _))
    (fun Z hZ hZ' => by linarith [h Z hZ hZ']) n X

theorem eq_total {f g : Finset V → ℝ} (hf0 : f ∅ = 0) (hf1 : f univ = 0)
    (h : ∀ X, X ≠ ∅ → X ≠ univ → f X - bdOp G r f X = g X) (X : Finset V) :
    ∑' t, (bdOp G r)^[t] (inside g) X = f X := by
  refine le_antisymm ?_ (le_total hG hV hr hf0.le hf1.le (fun Y hY hY' => (h Y hY hY').le) X)
  have h1 := le_total hG hV hr (f := (-1 : ℝ) • f) (g := (-1 : ℝ) • g)
    (by simp [hf0]) (by simp [hf1])
    (fun Y hY hY' => by
      rw [bdOp_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [h Y hY hY']) X
  have h2 : inside ((-1 : ℝ) • g) = (-1 : ℝ) • inside g := by
    funext Y
    simp only [inside, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [h2] at h1
  simp_rw [iter_smul, Pi.smul_apply, smul_eq_mul] at h1
  rw [tsum_mul_left] at h1
  linarith

/-- The inequality is strict if it is strict at a pair of neighbours. -/
theorem lt_total {f g : Finset V → ℝ} (hf0 : f ∅ ≤ 0) (hf1 : f univ ≤ 0)
    (h : ∀ X, X ≠ ∅ → X ≠ univ → f X - bdOp G r f X ≤ g X) {v w : V} (hvw : G.Adj v w)
    (hvw' : insert w {v} ≠ (univ : Finset V))
    (h2 : f (insert w {v}) - bdOp G r f (insert w {v}) < g (insert w {v})) :
    f {v} < ∑' t, (bdOp G r)^[t] (inside g) {v} := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  set g' : Finset V → ℝ := fun X => f X - bdOp G r f X with hg'
  have h3 := le_total hG hV hr hf0 hf1 (g := g') (fun X _ _ => le_rfl) {v}
  have h4 : ∀ X, 0 ≤ inside (fun Y => g Y - g' Y) X := by
    intro X
    unfold inside
    split_ifs with hX
    · exact le_rfl
    · rw [not_or] at hX
      exact sub_nonneg.2 (h X hX.1 hX.2)
  have h5 : ∑' t, (bdOp G r)^[t] (inside g) {v} = ∑' t, (bdOp G r)^[t] (inside g') {v} +
      ∑' t, (bdOp G r)^[t] (inside fun Y => g Y - g' Y) {v} := by
    have h : inside g = inside g' + inside fun Y => g Y - g' Y := by
      funext Y
      simp only [inside, Pi.add_apply]
      split_ifs <;> ring
    rw [← (summable_iter hG hV hr g' {v}).tsum_add (summable_iter hG hV hr _ {v})]
    refine tsum_congr fun t => ?_
    rw [← Pi.add_apply ((bdOp G r)^[t] _) _ ({v} : Finset V), ← iter_add, ← h]
  have h6 : ∀ t X, 0 ≤ (bdOp G r)^[t] (inside fun Y => g Y - g' Y) X := by
    intro t
    induction t with
    | zero => exact h4
    | succ t ih =>
      intro X
      rw [Function.iterate_succ_apply']
      exact bdOp_nonneg hr ih X
  have h7 : 0 < (bdOp G r)^[1] (inside fun Y => g Y - g' Y) {v} := by
    rw [Function.iterate_one]
    unfold bdOp
    have hS : 0 < ∑ x, fitR r {v} x := sum_fitR_pos hr {v}
    have h8 : ∀ u, 0 ≤ ∑ x ∈ G.neighborFinset u, fitR r {v} u / (∑ x, fitR r {v} x) *
        (G.degree u : ℝ)⁻¹ * inside (fun Y => g Y - g' Y) (replace {v} u x) := fun u =>
      Finset.sum_nonneg fun x _ => mul_nonneg (coef_nonneg hr {v} u) (h4 _)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun u _ => h8 u) (mem_univ v))
    have h9 : ∀ x ∈ G.neighborFinset v, 0 ≤ fitR r {v} v / (∑ x, fitR r {v} x) *
        (G.degree v : ℝ)⁻¹ * inside (fun Y => g Y - g' Y) (replace {v} v x) := fun x _ =>
      mul_nonneg (coef_nonneg hr {v} v) (h4 _)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum h9 ((G.mem_neighborFinset v w).2 hvw))
    refine mul_pos (mul_pos (div_pos (fitR_pos hr _ _) hS)
      (inv_pos.2 (by exact_mod_cast hd v))) ?_
    have h10 : replace {v} v w = insert w {v} := by
      unfold replace
      rw [ite_eq_left (Finset.mem_singleton_self v)]
    rw [h10]
    unfold inside
    rw [ite_eq_right (not_or.2 ⟨(Finset.insert_nonempty _ _).ne_empty, hvw'⟩)]
    exact sub_pos.2 h2
  have h11 := (summable_iter hG hV hr (fun Y => g Y - g' Y) {v}).le_tsum 1 fun t _ => h6 t {v}
  linarith

end Total

/-! ### The complete graph and the test function -/

theorem cutTop_one {N : ℕ} (hN : 2 ≤ N) : cutTop N 1 = 1 := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold cutTop
  rw [Nat.cast_one, one_mul]
  exact div_self (by linarith)

theorem cutTop_pos {N k : ℕ} (hk : 0 < k) (hk' : k < N) : 0 < cutTop N k := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (k : ℝ) < N := by exact_mod_cast hk'
  have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (mul_pos h1 (by linarith)) (by linarith)

theorem cutTop_succ {N k : ℕ} (hk : k + 1 < N) :
    cutTop N (k + 2) = 1 + (1 - 2 / ((N : ℝ) - (k + 1))) * cutTop N (k + 1) := by
  have h2 : ((k + 1 : ℕ) : ℝ) < N := by exact_mod_cast hk
  push_cast at h2
  have h3 : (0 : ℝ) < N - (k + 1) := by linarith
  have h4 : (0 : ℝ) < N - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold cutTop
  push_cast
  field_simp
  ring

theorem cutTop_pred {N k : ℕ} (hk : k + 1 < N) :
    cutTop N k = 1 + (1 - 2 / ((k : ℝ) + 1)) * cutTop N (k + 1) := by
  have h2 : ((k + 1 : ℕ) : ℝ) < N := by exact_mod_cast hk
  push_cast at h2
  have h4 : (0 : ℝ) < N - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h5 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  unfold cutTop
  push_cast
  field_simp
  ring

theorem edgeCut_top {X : Finset V} :
    edgeCut (⊤ : SimpleGraph V) X = cutTop (Fintype.card V) #X := by
  unfold edgeCut
  have h : ∀ v ∈ Xᶜ, hits (⊤ : SimpleGraph V) X v = ((Fintype.card V : ℝ) - 1)⁻¹ * #X := by
    intro v hv
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    unfold hits
    have h1 : ({u ∈ X | (⊤ : SimpleGraph V).Adj u v} : Finset V) = X := by
      refine Finset.filter_true_of_mem fun u hu => ?_
      rw [SimpleGraph.top_adj]
      rintro rfl
      exact Finset.mem_compl.1 hv hu
    rw [h1]
    simp_rw [SimpleGraph.complete_graph_degree]
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_sub hV, Nat.cast_one, mul_comm]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
    Nat.cast_sub (Finset.card_le_univ X)]
  unfold cutTop
  ring

/-! ### The comparison -/

/-- The expected sum of `g` over the times before the mutants have died out or taken over. -/
noncomputable def total (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (g : Finset V → ℝ)
    (X : Finset V) : ℝ := ∑' t, (bdOp G r)^[t] (inside g) X

section Regular

variable (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
include hreg hd

theorem loss_card [Nonempty V] {r : ℝ} (hr : 0 < r) (τ : ℕ → ℝ) {X : Finset V} {k : ℕ}
    (hk : #X = k + 1) :
    (∑ w, fitR r X w) * (τ #X - bdOp G r (fun Y => τ #Y) X) =
      edgeCut G X * ((1 + r) * τ (k + 1) - r * τ (k + 2) - τ k) := by
  have hd' : ∀ u, 0 < G.degree u := fun u => by rw [hreg.degree_eq u]; exact hd
  rw [sub_bdOp hd' hr (fun Y => τ #Y) X]
  have h1 : ∀ v ∈ Xᶜ, r * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      (τ #X - τ #(insert v X)) = r * (τ (k + 1) - τ (k + 2)) * hits G X v := by
    intro v hv
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv), hk]
    unfold hits
    ring
  have h2 : ∀ v ∈ X, (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      (τ #X - τ #(X.erase v)) = (τ (k + 1) - τ k) * hits G Xᶜ v := by
    intro v hv
    rw [Finset.card_erase_of_mem hv, hk, Nat.add_sub_cancel]
    unfold hits
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum]
  have h3 : ∑ v ∈ Xᶜ, hits G X v = edgeCut G X := rfl
  have h4 : ∑ v ∈ X, hits G Xᶜ v = edgeCut G X := by
    have := edgeCut_compl hreg hd X
    unfold edgeCut at this
    rw [compl_compl] at this
    exact this
  rw [h3, h4]
  ring

end Regular

theorem card_cases {X : Finset V} (h0 : X ≠ ∅) (h1 : X ≠ univ) :
    ∃ k, #X = k + 1 ∧ k + 1 < Fintype.card V := by
  have h2 : 0 < #X := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
  have h3 : #X < Fintype.card V := (Finset.card_le_univ X).lt_of_ne fun h =>
    h1 ((Finset.card_eq_iff_eq_univ X).1 h)
  exact ⟨#X - 1, by omega, by omega⟩

/-- **The test function.**  For every nonnegative `q` there are a function `τ` of the number of
mutants and a function `f` of the set of mutants which agree on single mutants, such that `τ` is the
expected sum of `q` on the complete graph and `f` loses at most `q` in a step on every connected
regular graph, less than `q` where `q` is positive and the boundary is smaller than on the complete
graph. -/
theorem exists_test {r : ℝ} (hr : 0 < r) (hV : 2 ≤ Fintype.card V) {q : ℕ → ℝ}
    (hq : ∀ k, 0 ≤ q k) :
    ∃ τ b : ℕ → ℝ, τ 0 = 0 ∧ τ (Fintype.card V) = 0 ∧ b 0 = 0 ∧ b (Fintype.card V) = 0 ∧
      (∀ X : Finset V, X ≠ ∅ → X ≠ univ →
        τ #X - bdOp (⊤ : SimpleGraph V) r (fun Y => τ #Y) X = q #X) ∧
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), G.IsRegularOfDegree d → 0 < d →
        ∀ X : Finset V, X ≠ ∅ → X ≠ univ →
          (τ #X + b #X * cutTop (Fintype.card V) #X - b #X * edgeCut G X) -
            bdOp G r (fun Y => τ #Y + b #Y * cutTop (Fintype.card V) #Y - b #Y * edgeCut G Y) X ≤
          q #X * (1 - (1 - edgeCut G X / cutTop (Fintype.card V) #X) ^ 2) := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  set N := Fintype.card V with hN
  have hS : ∀ k, k < N → 0 < (N : ℝ) + (r - 1) * k := by
    intro k hk
    have h1 : (k : ℝ) < N := by exact_mod_cast hk
    have h2 : 0 ≤ r * k := mul_nonneg hr.le (Nat.cast_nonneg k)
    linarith
  let W : ℕ → ℝ := fun k => if k < N then ((N : ℝ) + (r - 1) * k) * q k else 0
  have hW : ∀ k, 0 ≤ W k := by
    intro k
    simp only [W]
    split_ifs with hk
    · exact mul_nonneg (hS k hk).le (hq k)
    · exact le_rfl
  obtain ⟨τ, h0, h1, h2⟩ := exists_tau hr (fun k => W k / cutTop N k) (N := N) (by omega)
  obtain ⟨b, h3, h4, h5, h6⟩ := exists_weight hr hV (w := fun k => W k / cutTop N k ^ 2)
    (fun k => div_nonneg (hW k) (sq_nonneg _))
  refine ⟨τ, b, h0, h1, h4, h5, fun X hX hX' => ?_, fun G _ d hreg hd X hX hX' => ?_⟩
  · obtain ⟨k, hk, hk'⟩ := card_cases hX hX'
    have h7 : (⊤ : SimpleGraph V).IsRegularOfDegree (N - 1) := fun v =>
      SimpleGraph.complete_graph_degree v
    have h8 := loss_card h7 (by omega) hr τ hk
    have h9 := cutTop_pos (N := N) (Nat.succ_pos k) hk'
    have h10 := hS (k + 1) hk'
    have h11 : W (k + 1) = ((N : ℝ) + (r - 1) * (k + 1 : ℕ)) * q (k + 1) := ite_eq_left hk'
    rw [h2 k, edgeCut_top, ← hN, hk, mul_div_cancel₀ _ h9.ne', h11, sum_fitR, ← hN, hk] at h8
    rw [hk]
    exact mul_left_cancel₀ h10.ne' h8
  · obtain ⟨k, hk, hk'⟩ := card_cases hX hX'
    have h8 := loss_test hreg hd hr (fun k => τ k + b k * cutTop N k) b h3 hk hk'
    have h9 := cutTop_pos (N := N) (Nat.succ_pos k) hk'
    have h10 := hS (k + 1) hk'
    have h11 : W (k + 1) = ((N : ℝ) + (r - 1) * (k + 1 : ℕ)) * q (k + 1) := ite_eq_left hk'
    set c := edgeCut G X with hc
    set γ := cutTop N (k + 1) with hγ'
    have h12 : c * ((1 + r) * (τ (k + 1) + b (k + 1) * γ - b (k + 1) * c) -
        r * (τ (k + 2) + b (k + 2) * cutTop N (k + 2) -
          b (k + 2) * (1 + (1 - 2 / ((N : ℝ) - (k + 1))) * c)) -
        (τ k + b k * cutTop N k - b k * (1 + (1 - 2 / ((k : ℝ) + 1)) * c))) =
        W (k + 1) * (1 - (1 - c / γ) ^ 2) := by
      have h13 := h2 k
      have h14 := h6 k hk'
      beta_reduce at h13 h14
      rw [← hγ'] at h13 h14
      rw [cutTop_succ hk', cutTop_pred hk', ← hγ']
      have h15 : c * ((1 + r) * (τ (k + 1) + b (k + 1) * γ - b (k + 1) * c) -
          r * (τ (k + 2) + b (k + 2) * (1 + (1 - 2 / ((N : ℝ) - (k + 1))) * γ) -
            b (k + 2) * (1 + (1 - 2 / ((N : ℝ) - (k + 1))) * c)) -
          (τ k + b k * (1 + (1 - 2 / ((k : ℝ) + 1)) * γ) -
            b k * (1 + (1 - 2 / ((k : ℝ) + 1)) * c))) =
          c * (((1 + r) * τ (k + 1) - r * τ (k + 2) - τ k) + (γ - c) *
            ((1 + r) * b (k + 1) - r * (b (k + 2) * (1 - 2 / ((N : ℝ) - (k + 1)))) -
              b k * (1 - 2 / ((k : ℝ) + 1)))) := by ring
      rw [h15, h13, h14]
      field_simp
      ring
    rw [sum_fitR, ← hN, hk] at h8
    beta_reduce at h8
    rw [← hγ', h12, h11] at h8
    rw [hk, ← hγ']
    rw [mul_assoc] at h8
    exact le_of_mul_le_mul_left h8 h10

section Fix

variable (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r)
  (hreg : G.IsRegularOfDegree d)
include hG hV hr hreg

/-- The fixation probability is the same on every connected regular graph. -/
theorem fix_regular (X : Finset V) : fix G r X =
    (∑ j ∈ range #X, r⁻¹ ^ j) / ∑ j ∈ range (Fintype.card V), r⁻¹ ^ j := by
  have hne : Nonempty V := hG.nonempty
  have hd' := degree_pos_of_connected hG hV
  have hd : 0 < d := by
    obtain ⟨v⟩ := hne
    rw [← hreg.degree_eq v]
    exact hd' v
  set s : ℝ := ∑ j ∈ range (Fintype.card V), r⁻¹ ^ j with hs
  have hs0 : 0 < s := Finset.sum_pos (fun j _ => by positivity) (by
    rw [Finset.nonempty_range_iff]
    omega)
  let τ : ℕ → ℝ := fun k => (∑ j ∈ range k, r⁻¹ ^ j) / s
  have h1 : ∀ X : Finset V, X ≠ ∅ → X ≠ univ → bdOp G r (fun Y => τ #Y) X = τ #X := by
    intro X hX hX'
    obtain ⟨k, hk, -⟩ := card_cases hX hX'
    have h2 := loss_card hreg hd hr τ hk
    have h3 : (1 + r) * τ (k + 1) - r * τ (k + 2) - τ k = 0 := by
      simp only [τ]
      rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ k, pow_succ]
      field_simp
      ring
    rw [h3, mul_zero] at h2
    have h4 := (mul_eq_zero.1 h2).resolve_left (sum_fitR_pos hr X).ne'
    linarith
  have h0 : ∀ k, 0 ≤ τ k := fun k =>
    div_nonneg (Finset.sum_nonneg fun j _ => by positivity) hs0.le
  have h2 : τ #(univ : Finset V) = 1 := by
    rw [Finset.card_univ]
    exact div_self hs0.ne'
  exact le_antisymm
    (fix_le hd' hr (h := fun Y => τ #Y) (fun Y => h0 _) h2.ge (fun Y hY hY' => (h1 Y hY hY').le) X)
    (le_fix hG hV hr (h := fun Y => τ #Y) (by simp [τ]) h2.le (fun Y hY hY' => (h1 Y hY hY').ge) X)

end Fix

/-! ### The three mean times -/

/-- **The expected extinction time**: the mean number of steps until the mutants have died out or
have taken over, given that they die out. -/
noncomputable def extinctionTime (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ)
    (μ₀ : Measure (Finset V)) : ℝ≥0∞ :=
  ∫⁻ ω, hitTime {∅, univ} ω ∂(chain (bdStep G r) μ₀)[|reach ∅]

/-- The probability that the mutants have died out by time `t`. -/
noncomputable def lost (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (t : ℕ) (X : Finset V) :
    ℝ := (bdOp G r)^[t] (fun X => if X = ∅ then 1 else 0) X

section Times

variable (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r)
include hG hV hr

theorem sub_lost (t : ℕ) (X : Finset V) :
    1 - fix G r X - lost G r t X = (bdOp G r)^[t] (inside fun X => 1 - fix G r X) X := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have h1 : (fun _ : Finset V => (1 : ℝ)) + (-1 : ℝ) • fix G r =
      (fun X : Finset V => if X = ∅ then (1 : ℝ) else 0) + inside fun X => 1 - fix G r X := by
    funext Y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inside]
    by_cases h : Y = ∅
    · rw [ite_eq_left h, ite_eq_left (Or.inl h), h, fix_empty hd hr]
      ring
    · by_cases h2 : Y = univ
      · rw [ite_eq_right h, ite_eq_left (Or.inr h2), h2, fix_univ hd hr]
        ring
      · rw [ite_eq_right h, ite_eq_right (by tauto)]
        ring
  have h2 := congrFun (congrArg (bdOp G r)^[t] h1) X
  rw [iter_add, iter_add, iter_smul, Function.iterate_fixed (bdOp_fix hd hr) t] at h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  rw [iter_const hd hr] at h2
  unfold lost
  linarith

theorem tendsto_lost (X : Finset V) :
    Tendsto (fun t => lost G r t X) atTop (𝓝 (1 - fix G r X)) := by
  have h1 := (summable_iter hG hV hr (fun X => 1 - fix G r X) X).tendsto_atTop_zero
  have h2 : ∀ t, lost G r t X =
      1 - fix G r X - (bdOp G r)^[t] (inside fun X => 1 - fix G r X) X := fun t => by
    rw [← sub_lost hG hV hr]
    ring
  simp_rw [h2]
  simpa using h1.const_sub (1 - fix G r X)

variable (μ₀ : Measure (Finset V)) [IsProbabilityMeasure μ₀]

omit [IsProbabilityMeasure μ₀] in
theorem tsum_mean (g : Finset V → ℝ) :
    ∑' t, mean μ₀ ((bdOp G r)^[t] (inside g)) = mean μ₀ (total G r g) := by
  unfold mean total
  rw [Summable.tsum_finsetSum fun X _ => (summable_iter hG hV hr g X).mul_left _]
  exact Finset.sum_congr rfl fun X _ => tsum_mul_left

omit [IsProbabilityMeasure μ₀] in
theorem summable_mean (g : Finset V → ℝ) :
    Summable fun t => mean μ₀ ((bdOp G r)^[t] (inside g)) := by
  unfold mean
  exact summable_sum fun X _ => (summable_iter hG hV hr g X).mul_left _

theorem absorptionTime_eq_total :
    absorptionTime G r μ₀ = ENNReal.ofReal (mean μ₀ (total G r fun _ => 1)) := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  rw [absorptionTime_eq hr μ₀ hd, ← tsum_mean hG hV hr, ENNReal.ofReal_tsum_of_nonneg _
    (summable_mean hG hV hr μ₀ _)]
  · rfl
  · exact fun t => mean_nonneg fun X => alive_nonneg hr t X

theorem fixationTime_eq_total (h : 0 < mean μ₀ (fix G r)) :
    fixationTime G r μ₀ =
      ENNReal.ofReal (mean μ₀ (total G r (fix G r)) / mean μ₀ (fix G r)) := by
  rw [(fixationTime_eq_sum hG hV hr μ₀ h).2, tsum_mean hG hV hr]

theorem extinctionTime_eq_total (h : mean μ₀ (fix G r) < 1) :
    extinctionTime G r μ₀ = ENNReal.ofReal
      (mean μ₀ (total G r fun X => 1 - fix G r X) / (1 - mean μ₀ (fix G r))) := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have hκ := bdStep_isProbabilityMeasure hd hr
  set ρ : ℝ := 1 - mean μ₀ (fix G r) with hρ
  have hρ0 : 0 < ρ := sub_pos.2 h
  have h01 : ∀ X : Finset V, 0 ≤ (if X = ∅ then (1 : ℝ) else 0) := fun X => by
    split_ifs <;> norm_num
  have hl0 : ∀ t X, 0 ≤ lost G r t X := by
    intro t X
    rw [← iter_const hd hr t 0 X]
    exact iter_mono hr t h01 X
  have hle : ∀ t X, lost G r t X ≤ 1 - fix G r X := by
    intro t X
    have h1 := sub_lost hG hV hr t X
    have h2 : 0 ≤ (bdOp G r)^[t] (inside fun X => 1 - fix G r X) X := by
      rw [← iter_const hd hr t 0 X]
      refine iter_mono hr t (fun Y => ?_) X
      unfold inside
      split_ifs
      · exact le_rfl
      · exact sub_nonneg.2 (fix_le hd hr (h := fun _ => 1) (fun _ => zero_le_one) le_rfl
          (fun Z _ _ => (bdOp_const hd hr 1 Z).le) Y)
    linarith
  have hφ : ∀ t, chain (bdStep G r) μ₀ {ω | ω t ∈ ({∅} : Set (Finset V))} =
      ENNReal.ofReal (mean μ₀ (lost G r t)) := by
    intro t
    have h1 := lintegral_chain (μ₀ := μ₀) hκ t
      (fun X => ENNReal.ofReal (if X = ∅ then 1 else 0))
    rw [avg_iterate hd hr h01] at h1
    rw [← lintegral_eq_mean fun X => hl0 t X]
    refine Eq.trans ?_ h1
    rw [← lintegral_indicator_one (measurableSet_at t _)]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω t = ∅
    · rw [Set.indicator_of_mem (by exact h), h]
      simp
    · rw [Set.indicator_of_notMem (by exact h)]
      simp [h]
  have hmean : ∀ t, ρ - mean μ₀ (lost G r t) =
      mean μ₀ ((bdOp G r)^[t] (inside fun X => 1 - fix G r X)) := by
    intro t
    have h1 : ρ = mean μ₀ fun X => 1 - fix G r X := by
      rw [mean_sub, mean_const]
    rw [h1, ← mean_sub]
    unfold mean
    exact Finset.sum_congr rfl fun X _ => by beta_reduce; rw [sub_lost hG hV hr]
  have hlim : Tendsto (fun t => mean μ₀ (lost G r t)) atTop (𝓝 ρ) := by
    have h1 := (summable_mean hG hV hr μ₀ fun X => 1 - fix G r X).tendsto_atTop_zero
    simp_rw [← hmean] at h1
    have h2 := h1.const_sub ρ
    simpa using h2
  have hφρ : ∀ t, mean μ₀ (lost G r t) ≤ ρ := by
    intro t
    have h1 : ρ = mean μ₀ fun X => 1 - fix G r X := by
      rw [mean_sub, mean_const]
    rw [h1]
    exact mean_mono (hle t)
  have h2 : chain (bdStep G r) μ₀ (reach ∅) = ENNReal.ofReal ρ := by
    rw [measure_reach hκ (bdStep_absorbing hd hr ∅ (by simp))]
    simp_rw [hφ]
    apply le_antisymm
    · exact iSup_le fun t => ENNReal.ofReal_le_ofReal (hφρ t)
    · exact le_of_tendsto' (ENNReal.tendsto_ofReal hlim) fun t =>
        le_iSup (fun t => ENNReal.ofReal (mean μ₀ (lost G r t))) t
  unfold extinctionTime
  rw [ProbabilityTheory.cond, lintegral_smul_measure,
    setLIntegral_hitTime hκ (bdStep_absorbing hd hr) (by simp), h2, smul_eq_mul,
    ← ENNReal.ofReal_inv_of_pos hρ0]
  have h3 : ∀ t, ENNReal.ofReal ρ - chain (bdStep G r) μ₀ {ω | ω t ∈ ({∅} : Set (Finset V))} =
      ENNReal.ofReal (mean μ₀ ((bdOp G r)^[t] (inside fun X => 1 - fix G r X))) := by
    intro t
    rw [hφ, ← ENNReal.ofReal_sub _ (mean_nonneg (hl0 t)), hmean]
  simp_rw [h3]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by rw [← hmean]; linarith [hφρ t])
    (summable_mean hG hV hr μ₀ _), tsum_mean hG hV hr, ← ENNReal.ofReal_mul (by positivity),
    div_eq_inv_mul]

end Times

/-! ### The theorem -/

/-- `μ₀` is the law of a single mutant. -/
def SingleMutant (μ₀ : Measure (Finset V)) : Prop := ∀ X, #X ≠ 1 → μ₀.real {X} = 0

theorem mean_eq_of_single {μ₀ : Measure (Finset V)} [IsProbabilityMeasure μ₀]
    (h : SingleMutant μ₀) {f : Finset V → ℝ} {c : ℝ} (hf : ∀ v, f {v} = c) : mean μ₀ f = c := by
  rw [← mean_const (μ₀ := μ₀) c]
  unfold mean
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hX : #X = 1
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hX
    rw [hf]
  · rw [h X hX, zero_mul, zero_mul]

theorem lt_mean_of_single {μ₀ : Measure (Finset V)} [IsProbabilityMeasure μ₀]
    (h : SingleMutant μ₀) {f : Finset V → ℝ} {c : ℝ} (hf : ∀ v, c < f {v}) : c < mean μ₀ f := by
  have h1 : 0 < mean μ₀ (fun X => f X - c) := by
    unfold mean
    have h2 : ∀ X ∈ (univ : Finset (Finset V)), 0 ≤ μ₀.real {X} * (f X - c) := by
      intro X _
      by_cases hX : #X = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hX
        exact mul_nonneg measureReal_nonneg (sub_nonneg.2 (hf v).le)
      · rw [h X hX, zero_mul]
    refine Finset.sum_pos' h2 ?_
    by_contra h3
    push Not at h3
    have h4 : mean μ₀ (fun _ => (1 : ℝ)) = 0 := by
      unfold mean
      refine Finset.sum_eq_zero fun X hX => ?_
      by_cases hX1 : #X = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hX1
        have h5 := h3 _ hX
        have h6 : μ₀.real {({v} : Finset V)} ≤ 0 := by
          by_contra h7
          exact absurd h5 (not_le.2 (mul_pos (not_le.1 h7) (sub_pos.2 (hf v))))
        rw [le_antisymm h6 measureReal_nonneg, zero_mul]
      · rw [h X hX1, zero_mul]
    rw [mean_const] at h4
    exact one_ne_zero h4
  have h2 : mean μ₀ (fun X => f X - c) = mean μ₀ f - c := by
    rw [mean_sub, mean_const]
  linarith

theorem singleMutant_dirac (v : V) : SingleMutant (Measure.dirac ({v} : Finset V)) := by
  intro X hX
  have h : ({v} : Finset V) ≠ X := by
    rintro rfl
    exact hX (Finset.card_singleton v)
  simp [Measure.real, h]

theorem singleMutant_uniform : SingleMutant (uniformStart V) := by
  intro X hX
  have h1 : uniformStart V {X} = 0 := by
    unfold uniformStart
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    have h : ({v} : Finset V) ≠ X := by
      rintro rfl
      exact hX (Finset.card_singleton v)
    simp [h]
  rw [Measure.real, h1, ENNReal.toReal_zero]

/-- A regular graph of degree `N - 1` on `N` vertices is complete. -/
theorem eq_top_of_regular (hreg : G.IsRegularOfDegree d) (hd : Fintype.card V ≤ d + 1) : G = ⊤ := by
  ext v w
  rw [SimpleGraph.top_adj]
  refine ⟨fun h => h.ne, fun h => ?_⟩
  have h1 : G.neighborFinset v = univ.erase v := by
    refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_
    · rw [SimpleGraph.mem_neighborFinset] at hu
      exact Finset.mem_erase.2 ⟨hu.ne', mem_univ u⟩
    · rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v,
        Finset.card_erase_of_mem (mem_univ v), Finset.card_univ]
      omega
  rw [← SimpleGraph.mem_neighborFinset, h1]
  exact Finset.mem_erase.2 ⟨h.symm, mem_univ w⟩

/-- The comparison for a sum of an arbitrary function `q` of the number of mutants. -/
theorem total_regular (hG : G.Connected) (hreg : G.IsRegularOfDegree d) (hV : 3 ≤ Fintype.card V)
    (hne : G ≠ ⊤) {r : ℝ} (hr : 0 < r) {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k) (hq2 : 0 < q 2) :
    ∃ c : ℝ, (∀ v, total (⊤ : SimpleGraph V) r (fun X => q #X) {v} = c) ∧
      ∀ v, c < total G r (fun X => q #X) {v} := by
  have hn : Nonempty V := hG.nonempty
  have hV2 : 2 ≤ Fintype.card V := by omega
  have hd' := degree_pos_of_connected hG hV2
  have hd : 0 < d := by
    obtain ⟨v⟩ := hn
    rw [← hreg.degree_eq v]
    exact hd' v
  obtain ⟨τ, b, h0, h1, h2, h3, h4, h5⟩ := exists_test (V := V) hr hV2 hq
  have hN : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨τ 1, fun v => ?_, fun v => ?_⟩
  · have h6 := eq_total (G := (⊤ : SimpleGraph V)) SimpleGraph.connected_top hV2 hr
      (f := fun X => τ #X) (g := fun X => q #X) (by simpa using h0) (by simpa using h1) h4 {v}
    unfold total
    rw [h6, Finset.card_singleton]
  · set f : Finset V → ℝ := fun Y =>
      τ #Y + b #Y * cutTop (Fintype.card V) #Y - b #Y * edgeCut G Y with hf
    have h6 : ∀ X : Finset V, X ≠ ∅ → X ≠ univ → f X - bdOp G r f X ≤
        q #X * (1 - (1 - edgeCut G X / cutTop (Fintype.card V) #X) ^ 2) := h5 G d hreg hd
    have h7 : f {v} = τ 1 := by
      simp only [hf]
      rw [Finset.card_singleton, cutTop_one hV2, edgeCut_singleton hreg hd]
      ring
    obtain ⟨w, hw⟩ : ∃ w, G.Adj v w := by
      have h8 : 0 < #(G.neighborFinset v) := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact hd' v
      obtain ⟨w, hw⟩ := Finset.card_pos.1 h8
      exact ⟨w, (G.mem_neighborFinset v w).1 hw⟩
    have hwv : w ∉ ({v} : Finset V) := by
      rw [Finset.mem_singleton]
      exact hw.ne'
    have h8 : #(insert w ({v} : Finset V)) = 2 := by
      rw [Finset.card_insert_of_notMem hwv, Finset.card_singleton]
    have h9 : insert w ({v} : Finset V) ≠ univ := by
      intro h
      have := congrArg Finset.card h
      rw [h8, Finset.card_univ] at this
      omega
    rw [← h7]
    refine lt_total hG hV2 hr (f := f) (g := fun X => q #X) ?_ ?_ (fun X hX hX' => ?_) hw h9 ?_
    · simp only [hf, Finset.card_empty, h0, h2]
      simp
    · simp only [hf, Finset.card_univ, h1, h3]
      simp
    · refine (h6 X hX hX').trans (mul_le_of_le_one_right (hq _) ?_)
      linarith [sq_nonneg (1 - edgeCut G X / cutTop (Fintype.card V) #X)]
    · refine (h6 _ (Finset.insert_nonempty _ _).ne_empty h9).trans_lt ?_
      rw [h8]
      refine mul_lt_of_lt_one_right hq2 (sub_lt_self 1 (sq_pos_of_ne_zero ?_))
      have h10 : (1 : ℝ) - 1 / d < 1 - 1 / (Fintype.card V - 1) := by
        have h11 : d + 1 < Fintype.card V := by
          by_contra h
          exact hne (eq_top_of_regular hreg (not_lt.1 h))
        have h12 : (d : ℝ) + 1 < Fintype.card V := by exact_mod_cast h11
        have h13 : (0 : ℝ) < d := by exact_mod_cast hd
        exact sub_lt_sub_left (one_div_lt_one_div_of_lt h13 (by linarith)) 1
      have h11 : edgeCut G (insert w {v}) = 2 * (1 - 1 / d) := by
        rw [edgeCut_insert hreg hd hwv, edgeCut_singleton hreg hd]
        unfold hits
        rw [Finset.sum_filter, Finset.sum_singleton, ite_eq_left hw, hreg.degree_eq v]
        ring
      have h12 : cutTop (Fintype.card V) 2 = 2 * (1 - 1 / ((Fintype.card V : ℝ) - 1)) := by
        have h13 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
        have h14 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
        unfold cutTop
        push_cast
        field_simp
        ring
      have h13 := cutTop_pos (N := Fintype.card V) (k := 2) two_pos (by omega)
      have h14 : edgeCut G (insert w {v}) < cutTop (Fintype.card V) 2 := by
        rw [h11, h12]
        linarith
      have h15 := (div_lt_one h13).2 h14
      linarith

/-- **The complete graph is the fastest regular graph.**  Let `G` be a connected regular graph on
`N ≥ 3` vertices other than `K_N`.  Then for every fitness `r > 0` and every law of the position of
the first mutant, the mean time to absorption, the mean time given fixation and the mean time given
extinction are strictly larger on `G` than on `K_N`.  (After Haslegrave and Puljiz.) -/
theorem complete_fastest_of_single (hG : G.Connected) (hreg : G.IsRegularOfDegree d)
    (hV : 3 ≤ Fintype.card V) (hne : G ≠ ⊤) {r : ℝ} (hr : 0 < r) (μ₀ : Measure (Finset V))
    [IsProbabilityMeasure μ₀] (hμ : SingleMutant μ₀) :
    absorptionTime (⊤ : SimpleGraph V) r μ₀ < absorptionTime G r μ₀ ∧
    fixationTime (⊤ : SimpleGraph V) r μ₀ < fixationTime G r μ₀ ∧
    extinctionTime (⊤ : SimpleGraph V) r μ₀ < extinctionTime G r μ₀ := by
  have hn : Nonempty V := hG.nonempty
  have hV2 : 2 ≤ Fintype.card V := by omega
  have hN : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hG' : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  have hreg' : (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) := fun v =>
    SimpleGraph.complete_graph_degree v
  set S : ℕ → ℝ := fun k => ∑ j ∈ range k, r⁻¹ ^ j with hS
  have hS1 : S 1 = 1 := by simp [hS]
  have hSm : ∀ k, S k < S (k + 1) := fun k => by
    simp only [hS]
    rw [Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (by positivity)
  have hSmono : StrictMono S := strictMono_nat_of_lt_succ hSm
  have hS0 : S 0 = 0 := by simp [hS]
  have hSN : 0 < S (Fintype.card V) := by
    rw [← hS0]
    exact hSmono (by omega)
  -- the weights for the three times
  let q : ℕ → ℝ := fun k => S k / S (Fintype.card V)
  let q' : ℕ → ℝ := fun k => max 0 (1 - q k)
  have hq : ∀ k, 0 ≤ q k := fun k => div_nonneg (by rw [← hS0]; exact hSmono.monotone k.zero_le)
    hSN.le
  have hq1 : ∀ k, k < Fintype.card V → q k < 1 := fun k hk => (div_lt_one hSN).2 (hSmono hk)
  have hqle : ∀ k, k ≤ Fintype.card V → q k ≤ 1 := fun k hk =>
    (div_le_one hSN).2 (hSmono.monotone hk)
  have hq2 : 0 < q 2 := div_pos (by rw [← hS0]; exact hSmono two_pos) hSN
  have hq'2 : 0 < q' 2 := lt_max_of_lt_right (sub_pos.2 (hq1 2 (by omega)))
  have hfix : fix G r = fun X => q #X := funext fun X => fix_regular hG hV2 hr hreg X
  have hfix' : fix (⊤ : SimpleGraph V) r = fun X => q #X := funext fun X =>
    fix_regular hG' hV2 hr hreg' X
  have hq'eq : (fun X : Finset V => 1 - q #X) = fun X => q' #X := by
    funext X
    exact (max_eq_right (sub_nonneg.2 (hqle _ (Finset.card_le_univ X)))).symm
  have hmean : mean μ₀ (fun X => q #X) = q 1 :=
    mean_eq_of_single hμ fun v => by rw [Finset.card_singleton]
  have hq10 : 0 < q 1 := div_pos (by rw [hS1]; exact one_pos) hSN
  have hq11 : q 1 < 1 := hq1 1 (by omega)
  obtain ⟨c₁, h1, h1'⟩ := total_regular hG hreg hV hne hr (q := fun _ => 1)
    (fun _ => zero_le_one) one_pos
  obtain ⟨c₂, h2, h2'⟩ := total_regular hG hreg hV hne hr hq hq2
  obtain ⟨c₃, h3, h3'⟩ := total_regular hG hreg hV hne hr (q := q') (fun k => le_max_left _ _) hq'2
  have pos : ∀ {g : ℕ → ℝ} (_ : ∀ k, 0 ≤ g k) (v : V), 0 ≤ total (⊤ : SimpleGraph V) r
      (fun X => g #X) {v} := by
    intro g hg v
    refine tsum_nonneg fun t => ?_
    rw [← iter_const (G := (⊤ : SimpleGraph V)) (degree_pos_of_connected hG' hV2) hr t 0 {v}]
    refine iter_mono hr t (fun Y => ?_) _
    unfold inside
    split_ifs
    · exact le_rfl
    · exact hg _
  obtain ⟨v₀⟩ := hn
  have hc₁ : 0 ≤ c₁ := by rw [← h1 v₀]; exact pos (g := fun _ => 1) (fun _ => zero_le_one) v₀
  have hc₂ : 0 ≤ c₂ := by rw [← h2 v₀]; exact pos hq v₀
  have hc₃ : 0 ≤ c₃ := by rw [← h3 v₀]; exact pos (g := q') (fun k => le_max_left _ _) v₀
  refine ⟨?_, ?_, ?_⟩
  · rw [absorptionTime_eq_total hG' hV2 hr μ₀, absorptionTime_eq_total hG hV2 hr μ₀,
      mean_eq_of_single hμ h1]
    have h := lt_mean_of_single hμ h1'
    exact (ENNReal.ofReal_lt_ofReal_iff (hc₁.trans_lt h)).2 h
  · rw [fixationTime_eq_total hG' hV2 hr μ₀ (by rw [hfix', hmean]; exact hq10),
      fixationTime_eq_total hG hV2 hr μ₀ (by rw [hfix, hmean]; exact hq10), hfix, hfix', hmean,
      mean_eq_of_single hμ h2]
    have h := lt_mean_of_single hμ h2'
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (hc₂.trans_lt h) hq10)).2
      (div_lt_div_of_pos_right h hq10)
  · rw [extinctionTime_eq_total hG' hV2 hr μ₀ (by rw [hfix', hmean]; exact hq11),
      extinctionTime_eq_total hG hV2 hr μ₀ (by rw [hfix, hmean]; exact hq11), hfix, hfix', hmean,
      hq'eq, mean_eq_of_single hμ h3]
    have h := lt_mean_of_single hμ h3'
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (hc₃.trans_lt h) (sub_pos.2 hq11))).2
      (div_lt_div_of_pos_right h (sub_pos.2 hq11))

/-- The same for a mutant at a given vertex. -/
theorem complete_fastest (hG : G.Connected) (hreg : G.IsRegularOfDegree d)
    (hV : 3 ≤ Fintype.card V) (hne : G ≠ ⊤) {r : ℝ} (hr : 0 < r) (v : V) :
    absorptionTime (⊤ : SimpleGraph V) r (Measure.dirac {v}) <
      absorptionTime G r (Measure.dirac {v}) ∧
    fixationTime (⊤ : SimpleGraph V) r (Measure.dirac {v}) <
      fixationTime G r (Measure.dirac {v}) ∧
    extinctionTime (⊤ : SimpleGraph V) r (Measure.dirac {v}) <
      extinctionTime G r (Measure.dirac {v}) :=
  complete_fastest_of_single hG hreg hV hne hr _ (singleMutant_dirac v)

/-- The same for a mutant at a uniformly random vertex. -/
theorem complete_fastest_uniform (hG : G.Connected) (hreg : G.IsRegularOfDegree d)
    (hV : 3 ≤ Fintype.card V) (hne : G ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    absorptionTime (⊤ : SimpleGraph V) r (uniformStart V) < absorptionTime G r (uniformStart V) ∧
    fixationTime (⊤ : SimpleGraph V) r (uniformStart V) < fixationTime G r (uniformStart V) ∧
    extinctionTime (⊤ : SimpleGraph V) r (uniformStart V) < extinctionTime G r (uniformStart V) :=
  have : Nonempty V := hG.nonempty
  complete_fastest_of_single hG hreg hV hne hr _ singleMutant_uniform

/-- Coalescing walks: one lineage starts at every vertex.  Each step picks a uniformly random vertex
`u` and a random neighbour `v` of `u`, and the lineage at `v`, if there is one, moves to `u`.  On a
connected regular graph other than `K_N` the mean number of steps until one lineage is left is larger
than `(N - 1) ^ 2`, its value on `K_N`.  (Steps in which no lineage is at `v` count too.) -/
theorem lt_mergeMean_univ (hG : G.Connected) (hreg : G.IsRegularOfDegree d)
    (hV : 3 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    ((Fintype.card V : ℝ) - 1) ^ 2 < mergeMean G univ := by
  have h := (complete_fastest_uniform hG hreg hV hne one_pos).2.1
  have : Nonempty V := hG.nonempty
  rw [top_uniform (by omega), fixationTime_eq_mergeMean hG (by omega)] at h
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).1 h

end Fixation

import Fixation.Regular

/-!
A lower bound for the time to fixation, given fixation, on the complete graph: at a fixed fitness
`1 + s` it is at least of order `N log N / s`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

set_option linter.unusedSectionVars false

/-- One step, with plain numbers. -/
theorem top_step {s P w D N m : ℝ} (hs : 0 < s) (hD : 0 < D) (hm : 0 < m) (hmN : m ≤ N - 1)
    (hw : 0 ≤ w) (hwP : m * w ≤ P) (hP : 0 ≤ P) (h1 : 1 ≤ s * (D + 1)) (h2 : 1 ≤ s * (N - 1)) :
    m * D / (N - 1) * (((1 + s) * P + w) * (N / (4 * s) / D) -
      (P - w) * (N / (4 * s) / (D + 1))) ≤ N * P := by
  have hN1 : 0 < N - 1 := by linarith
  have hN : 0 < N := by linarith
  have h3 : (P - w) / (D + 1) ≤ s * P := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right h1 hP
    linarith
  have h4 : m * D / (N - 1) * (((1 + s) * P + w) * (N / (4 * s) / D) -
      (P - w) * (N / (4 * s) / (D + 1))) =
      N / (4 * s * (N - 1)) * (m * (s * P) + 2 * (m * w) + m * ((P - w) / (D + 1))) := by
    have : D + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [h4]
  have hsP : 0 ≤ s * P := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 hm.le
  have h6 := mul_le_mul_of_nonneg_right hmN hsP
  have h7 : m * (s * P) + 2 * (m * w) + m * ((P - w) / (D + 1)) ≤ 4 * s * (N - 1) * P := by
    have := mul_le_mul_of_nonneg_right h2 hP
    linarith
  calc _ ≤ N / (4 * s * (N - 1)) * (4 * s * (N - 1) * P) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = N * P := by field_simp

/-- The steps of the test function. -/
noncomputable def topGap (s : ℝ) (N M : ℕ) (j : ℕ) : ℝ :=
  if j + M < N then (N : ℝ) / (4 * s) / ((N : ℝ) - j) else 0

theorem topGap_nonneg {s : ℝ} (hs : 0 < s) (N M j : ℕ) : 0 ≤ topGap s N M j := by
  unfold topGap
  split_ifs with h
  · have : (j : ℝ) < N := by exact_mod_cast (by omega : j < N)
    exact div_nonneg (by positivity) (by linarith)
  · exact le_rfl

/-- The harmonic sum in the test function is at least a logarithm. -/
theorem log_le_sum_topGap {s : ℝ} (hs : 0 < s) {N M : ℕ} (hMN : M + 1 ≤ N) :
    (N : ℝ) / (4 * s) * Real.log (N / (M + 1)) ≤
      ∑ j ∈ range N, topGap s N M j - ∑ j ∈ range 1, topGap s N M j := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h : ∀ K : ℕ, K + 1 + M ≤ N → (N : ℝ) / (4 * s) * Real.log (N / (N - K)) ≤
      ∑ j ∈ range (K + 1), topGap s N M j - ∑ j ∈ range 1, topGap s N M j := by
    intro K
    induction K with
    | zero =>
      intro _
      rw [Nat.cast_zero, sub_zero, div_self hN.ne', Real.log_one, mul_zero, zero_add, sub_self]
    | succ K ih =>
      intro hK
      have h1 := ih (by omega)
      have h2 : ((K + 1 : ℕ) : ℝ) < N := by exact_mod_cast (by omega : K + 1 < N)
      push_cast at h2
      rw [Finset.sum_range_succ]
      have h3 : topGap s N M (K + 1) = (N : ℝ) / (4 * s) / ((N : ℝ) - (K + 1)) := by
        unfold topGap
        rw [ite_eq_left (by omega)]
        push_cast
        ring
      rw [h3]
      have h4 : Real.log (N / (N - ((K + 1 : ℕ) : ℝ))) ≤
          Real.log (N / (N - K)) + 1 / ((N : ℝ) - (K + 1)) := by
        push_cast
        have h5 : (0 : ℝ) < N - (K + 1) := by linarith
        have h6 : (0 : ℝ) < N - K := by linarith
        have h7 := Real.log_le_sub_one_of_pos (div_pos h6 h5)
        rw [Real.log_div h6.ne' h5.ne'] at h7
        rw [Real.log_div hN.ne' h5.ne', Real.log_div hN.ne' h6.ne']
        have h8 : ((N : ℝ) - K) / (N - (K + 1)) - 1 = 1 / (N - (K + 1)) := by
          field_simp
          ring
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (N : ℝ) / (4 * s))
      have h6 : (N : ℝ) / (4 * s) * (1 / ((N : ℝ) - (K + 1))) =
          (N : ℝ) / (4 * s) / ((N : ℝ) - (K + 1)) := by ring
      linarith
  have h1 := h (N - 1 - M) (by omega)
  have h2 : (N : ℝ) - ((N - 1 - M : ℕ) : ℝ) = M + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h2] at h1
  refine h1.trans (sub_le_sub_right ?_ _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun j _ _ => topGap_nonneg hs N M j

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The complete graph is not faster than order `N log N / s`**, from one mutant. -/
theorem le_fixationTime_top {s : ℝ} (hs : 0 < s) (hV : 2 ≤ Fintype.card V)
    (hN : 1 ≤ s * ((Fintype.card V : ℝ) - 1)) {M : ℕ} (hM : 1 ≤ s * (M + 1))
    (hMN : M + 1 ≤ Fintype.card V) {μ₀ : Measure (Finset V)} [IsProbabilityMeasure μ₀]
    (hμ : SingleMutant μ₀) :
    ENNReal.ofReal ((Fintype.card V : ℝ) / (4 * s) * Real.log (Fintype.card V / (M + 1))) ≤
      fixationTime (⊤ : SimpleGraph V) (1 + s) μ₀ := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hr : 0 < 1 + s := by linarith
  have hG : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  have hreg : (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) :=
    SimpleGraph.IsRegularOfDegree.top
  have hd : 0 < Fintype.card V - 1 := by omega
  have hfix := fix_regular hG hV hr hreg
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  set N := Fintype.card V with hNdef
  set ϱ : ℝ := (1 + s)⁻¹ with hϱ
  have hϱ0 : 0 < ϱ := inv_pos.2 hr
  have hϱ1 : ϱ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hrϱ : (1 + s) * ϱ = 1 := mul_inv_cancel₀ hr.ne'
  set P : ℕ → ℝ := fun k => ∑ j ∈ range k, ϱ ^ j with hP
  have hP0 : ∀ k, 0 ≤ P k := fun k => Finset.sum_nonneg fun j _ => by positivity
  set S : ℝ := P N with hS
  have hS0 : 0 < S := Finset.sum_pos (fun j _ => by positivity) (by
    rw [Finset.nonempty_range_iff]
    omega)
  set g : ℕ → ℝ := fun k => ∑ j ∈ range N, topGap s N M j - ∑ j ∈ range k, topGap s N M j with hg
  have hfix' : ∀ X : Finset V, fix (⊤ : SimpleGraph V) (1 + s) X = P #X / S := hfix
  have hg1 := log_le_sum_topGap hs hMN
  have hg1' : 0 ≤ g 1 := le_trans (mul_nonneg (by positivity) (Real.log_nonneg (by
    rw [one_le_div (by positivity)]
    exact_mod_cast hMN))) hg1
  have hP1 : P 1 = 1 := by simp [hP]
  have hm1 : mean μ₀ (fix (⊤ : SimpleGraph V) (1 + s)) = P 1 / S :=
    mean_eq_of_single hμ fun v => by rw [hfix', Finset.card_singleton]
  have hm2 : mean μ₀ (fun X : Finset V => P #X * g #X / S) = P 1 * g 1 / S :=
    mean_eq_of_single hμ fun v => by rw [Finset.card_singleton]
  have key := le_fixationTime hG hV hr μ₀ (hlo := fix (⊤ : SimpleGraph V) (1 + s))
    (hhi := fix (⊤ : SimpleGraph V) (1 + s)) (f := fun X : Finset V => P #X * g #X / S)
    (by rw [hfix']; simp [hP]) (by rw [hfix', Finset.card_univ]; exact (div_self hS0.ne').le)
    (fun X _ _ => by rw [bdOp_fix (fun u => by rw [hreg.degree_eq u]; exact hd) hr])
    (fun X => by rw [hfix']; exact div_nonneg (hP0 _) hS0.le)
    (by rw [hfix', Finset.card_univ]; exact (div_self hS0.ne').ge)
    (fun X _ _ => by rw [bdOp_fix (fun u => by rw [hreg.degree_eq u]; exact hd) hr])
    (by simp [hP]) (by simp [hg, ← hNdef]) ?_
    (by rw [hm1, hP1]; positivity) (by rw [hm2, hP1]; positivity)
  · rw [hm1, hm2, hP1, one_mul, div_div_div_cancel_right₀ hS0.ne', div_one] at key
    exact (ENNReal.ofReal_le_ofReal hg1).trans key
  · intro X hX hX'
    obtain ⟨k, hk, hkN⟩ := card_cases hX hX'
    rw [← hNdef] at hkN
    have hSf := sum_fitR_pos (V := V) hr X
    have h1 := loss_card hreg hd hr (fun j => P j * g j / S) hk
    rw [edgeCut_top, ← hNdef, hk] at h1
    have e1 : P (k + 1) = P k + ϱ ^ k := Finset.sum_range_succ _ _
    have e2 : (1 + s) * P (k + 2) = (1 + s) * P (k + 1) + ϱ ^ k := by
      have : P (k + 2) = P (k + 1) + ϱ ^ (k + 1) := Finset.sum_range_succ _ _
      rw [this, pow_succ]
      linear_combination ϱ ^ k * hrϱ
    have e3 : g (k + 1) = g k - topGap s N M k := by
      simp only [hg]
      rw [Finset.sum_range_succ]
      ring
    have e4 : g (k + 2) = g (k + 1) - topGap s N M (k + 1) := by
      simp only [hg]
      rw [Finset.sum_range_succ _ (k + 1)]
      ring
    have e5 : (1 + (1 + s)) * (P (k + 1) * g (k + 1) / S) - (1 + s) * (P (k + 2) * g (k + 2) / S) -
        P k * g k / S = (((1 + s) * P (k + 1) + ϱ ^ k) * topGap s N M (k + 1) -
          (P (k + 1) - ϱ ^ k) * topGap s N M k) / S := by
      have h2 : (1 + s) * (P (k + 2) * g (k + 2) / S) =
          ((1 + s) * P (k + 1) + ϱ ^ k) * g (k + 2) / S := by rw [← e2]; ring
      have h3 : g k = g (k + 1) + topGap s N M k := by linarith
      have h4 : P k = P (k + 1) - ϱ ^ k := by linarith
      rw [h2, e4, h3, h4]
      ring
    rw [e5] at h1
    have hkN' : ((k : ℝ) + 1) < N := by exact_mod_cast hkN
    have hN1 : (0 : ℝ) < N - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : cutTop N (k + 1) * (((1 + s) * P (k + 1) + ϱ ^ k) * topGap s N M (k + 1) -
        (P (k + 1) - ϱ ^ k) * topGap s N M k) ≤ N * P (k + 1) := by
      have hpk : 0 ≤ ϱ ^ k := by positivity
      have hPk : 0 ≤ P (k + 1) - ϱ ^ k := by linarith [hP0 k]
      by_cases h3 : k + 1 + M < N
      · have t1 : topGap s N M (k + 1) = (N : ℝ) / (4 * s) / ((N : ℝ) - (k + 1)) := by
          unfold topGap
          rw [ite_eq_left h3]
          push_cast
          ring
        have t2 : topGap s N M k = (N : ℝ) / (4 * s) / ((N : ℝ) - (k + 1) + 1) := by
          unfold topGap
          rw [ite_eq_left (by omega)]
          ring
        rw [t1, t2]
        unfold cutTop
        push_cast
        have h4 : ((k : ℝ) + 1) * ϱ ^ k ≤ P (k + 1) := by
          have h5 : ∑ _j ∈ range (k + 1), ϱ ^ k ≤ P (k + 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            exact pow_le_pow_of_le_one hϱ0.le hϱ1 (by have := Finset.mem_range.1 hj; omega)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h5
          push_cast at h5
          exact h5
        have h6 : (k : ℝ) + 1 ≤ N - 1 := by
          have : ((k + 1 + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hkN
          push_cast at this
          linarith
        refine top_step hs (by linarith) (by positivity) h6 hpk h4 (hP0 _) ?_ hN
        have h5 : (M : ℝ) + 1 ≤ N - (k + 1) + 1 := by
          have : ((k + 1 + M : ℕ) : ℝ) < N := by exact_mod_cast h3
          push_cast at this
          linarith
        exact hM.trans (mul_le_mul_of_nonneg_left h5 hs.le)
      · have t1 : topGap s N M (k + 1) = 0 := ite_eq_right h3
        rw [t1, mul_zero, zero_sub]
        have h4 := mul_nonneg hPk (topGap_nonneg hs N M k)
        have h5 := (cutTop_pos (N := N) (k := k + 1) (by omega) hkN).le
        have h6 := mul_nonneg h5 h4
        have h7 := mul_nonneg hN0.le (hP0 (k + 1))
        linarith
    have h3 : (N : ℝ) ≤ ∑ w, fitR (1 + s) X w := by
      rw [sum_fitR, ← hNdef]
      have : (0 : ℝ) ≤ #X := by positivity
      nlinarith
    have h4 : (∑ w, fitR (1 + s) X w) * (P (k + 1) * g (k + 1) / S -
        bdOp (⊤ : SimpleGraph V) (1 + s) (fun Y => P #Y * g #Y / S) X) ≤
        (∑ w, fitR (1 + s) X w) * (P (k + 1) / S) := by
      rw [h1, ← mul_div_assoc, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right (h2.trans ?_) hS0.le
      exact mul_le_mul_of_nonneg_right h3 (hP0 _)
    have h5 := le_of_mul_le_mul_left h4 hSf
    rw [hfix', hk]
    linarith

end Fixation

import Fixation.Conditional
import Fixation.Root
import Fixation.Slope

/-!
An upper bound for the time to fixation, given fixation, at a fitness a little above 1.

The graph has a root `R` whose vertices all have the same degree and which is well connected in
itself.  Outside the root a weight `h` drifts away.  One function adds up four effects:
* no mutant in the root: mutants die out, and the factor `log (1 / ρ)` pays for that;
* a minority of mutants in the root: their number grows, a function of the number pays;
* a majority: the residents, weighted with `h / H`, become fewer;
* only mutants in the root: the residents outside die out.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Flows that count offspring -/

theorem inn_mono {A B : Finset V} (h : A ⊆ B) (v : V) :
    ∑ u ∈ A with G.Adj u v, (G.degree u : ℝ)⁻¹ ≤ ∑ u ∈ B with G.Adj u v, (G.degree u : ℝ)⁻¹ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h)
    fun _ _ _ => by positivity

theorem inn_union (A B : Finset V) (v : V) :
    ∑ u ∈ A ∪ B with G.Adj u v, (G.degree u : ℝ)⁻¹ ≤
      ∑ u ∈ A with G.Adj u v, (G.degree u : ℝ)⁻¹ + ∑ u ∈ B with G.Adj u v, (G.degree u : ℝ)⁻¹ := by
  rw [Finset.filter_union, ← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem flow_mono_left {h : V → ℝ} (hh : ∀ v, 0 ≤ h v) {A B : Finset V} (hAB : A ⊆ B)
    (C : Finset V) : flow G h A C ≤ flow G h B C :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (inn_mono hAB v) (hh v)

theorem flow_mono_right {h : V → ℝ} (hh : ∀ v, 0 ≤ h v) (C : Finset V) {A B : Finset V}
    (hAB : A ⊆ B) : flow G h C A ≤ flow G h C B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun v _ _ =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (hh v)

/-- Between sets of vertices of equal degree the two flows are the same. -/
theorem flow_swap {A B : Finset V} (h : ∀ u ∈ A, ∀ v ∈ B, G.degree u = G.degree v) :
    flow G (fun _ => 1) A B = flow G (fun _ => 1) B A := by
  unfold flow
  simp_rw [mul_one, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  rw [h u hu v hv]
  exact if_congr (G.adj_comm u v) rfl rfl

/-- A function of the number of mutants in `R`: what it loses in one step. -/
theorem loss_count [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (R : Finset V)
    (Δ : ℕ → ℝ) (c : ℝ) (X : Finset V) :
    (∑ w, fitR r X w) * ((c - ∑ j ∈ range #(R ∩ X), Δ j) -
      bdOp G r (fun Y => c - ∑ j ∈ range #(R ∩ Y), Δ j) X) =
      r * flow G (fun _ => 1) X (R \ X) * Δ #(R ∩ X) -
        flow G (fun _ => 1) Xᶜ (R ∩ X) * Δ (#(R ∩ X) - 1) := by
  rw [sub_bdOp hd hr (fun Y => c - ∑ j ∈ range #(R ∩ Y), Δ j) X]
  have h1 : ∀ v ∈ Xᶜ, r * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      ((c - ∑ j ∈ range #(R ∩ X), Δ j) - (c - ∑ j ∈ range #(R ∩ insert v X), Δ j)) =
      if v ∈ R then r * Δ #(R ∩ X) * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) else 0 := by
    intro v hv
    have hv := Finset.mem_compl.1 hv
    split_ifs with hR
    · rw [Finset.inter_insert_of_mem hR, Finset.card_insert_of_notMem
        (fun h => hv (Finset.mem_inter.1 h).2), Finset.sum_range_succ]
      ring
    · rw [Finset.inter_insert_of_notMem hR]
      ring
  have h2 : ∀ v ∈ X, (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      ((c - ∑ j ∈ range #(R ∩ X), Δ j) - (c - ∑ j ∈ range #(R ∩ X.erase v), Δ j)) =
      if v ∈ R then -Δ (#(R ∩ X) - 1) * (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹)
        else 0 := by
    intro v hv
    split_ifs with hR
    · have h3 : R ∩ X.erase v = (R ∩ X).erase v := Finset.inter_erase v R X
      have h4 : v ∈ R ∩ X := Finset.mem_inter.2 ⟨hR, hv⟩
      obtain ⟨k, hk⟩ : ∃ k, #(R ∩ X) = k + 1 :=
        ⟨#(R ∩ X) - 1, by have := Finset.card_pos.2 ⟨v, h4⟩; omega⟩
      rw [h3, Finset.card_erase_of_mem h4, hk, Finset.sum_range_succ, Nat.add_sub_cancel]
      ring
    · have h3 : R ∩ X.erase v = R ∩ X := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun h5 => hR (h5 ▸ h.1), h.2⟩⟩
      rw [h3]
      ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have h3 : ({v ∈ Xᶜ | v ∈ R} : Finset V) = R \ X := by
    ext v
    simp [and_comm]
  have h4 : ({v ∈ X | v ∈ R} : Finset V) = R ∩ X := by
    ext v
    simp [and_comm]
  rw [h3, h4]
  unfold flow
  simp_rw [mul_one]
  ring

/-! ### The conditions -/

variable (G) in
/-- The conditions on the root `R` and the weight `h`; the fitness is `1 + s`. -/
structure Core (s ι κ δ : ℝ) (R : Finset V) (h : V → ℝ) (H : ℝ) : Prop where
  nonempty : R.Nonempty
  one_le : ∀ v, 1 ≤ h v
  le_top : ∀ v, h v ≤ H
  root : ∀ v ∈ R, h v = H
  outside : ∀ v ∉ R, 2 * nbrMean G h v + κ * h v ≤ temp G v * h v
  inside : ∀ v ∈ R, nbrMean G h v ≤ temp G v * H + ι * s / 8 * H
  degree : ∀ u ∈ R, ∀ v ∈ R, G.degree u = G.degree v
  spread : ∀ X : Finset V, ι * min (#(R ∩ X) : ℝ) #(R \ X) ≤ flow G (fun _ => 1) (R ∩ X) (R \ X)
  inflow : ∀ v ∈ R, ∑ u ∈ Rᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹ ≤ δ

namespace Core

variable {s ι κ δ : ℝ} {R : Finset V} {h : V → ℝ} {H : ℝ} (hC : Core G s ι κ δ R h H)
include hC

theorem top_pos : 0 < H := by
  obtain ⟨v, hv⟩ := hC.nonempty
  linarith [hC.one_le v, hC.le_top v]

theorem pos (v : V) : 0 ≤ h v := zero_le_one.trans (hC.one_le v)

theorem weight_nonneg (Z : Finset V) : 0 ≤ ∑ v ∈ Z, h v := Finset.sum_nonneg fun v _ => hC.pos v

/-- The weight of a set, split into its parts outside and inside the root. -/
theorem weight_split (Z : Finset V) : ∑ v ∈ Z, h v = ∑ v ∈ Z \ R, h v + H * #(Z ∩ R) := by
  rw [← Finset.sum_inter_add_sum_sdiff Z R, add_comm]
  congr 1
  rw [Finset.sum_congr rfl fun v hv => hC.root v (Finset.mem_inter.1 hv).2, Finset.sum_const,
    nsmul_eq_mul, mul_comm]

/-- What a function of the number of mutants in the root loses. -/
theorem count [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hs : 0 < s) {Δ : ℕ → ℝ}
    (hΔ : ∀ k, 0 ≤ Δ k) (c : ℝ) (X : Finset V) :
    (1 + s) * flow G (fun _ => 1) (R ∩ X) (R \ X) * Δ #(R ∩ X) -
      (flow G (fun _ => 1) (R ∩ X) (R \ X) + δ * #(R ∩ X)) * Δ (#(R ∩ X) - 1) ≤
      (∑ w, fitR (1 + s) X w) * ((c - ∑ j ∈ range #(R ∩ X), Δ j) -
        bdOp G (1 + s) (fun Y => c - ∑ j ∈ range #(R ∩ Y), Δ j) X) := by
  rw [loss_count hd (by linarith)]
  have h1 : flow G (fun _ => 1) (R ∩ X) (R \ X) ≤ flow G (fun _ => 1) X (R \ X) :=
    flow_mono_left (fun _ => zero_le_one) Finset.inter_subset_right _
  have h2 : flow G (fun _ => 1) Xᶜ (R ∩ X) ≤
      flow G (fun _ => 1) (R ∩ X) (R \ X) + δ * #(R ∩ X) := by
    rw [flow_swap fun u hu v hv =>
      hC.degree u (Finset.mem_inter.1 hu).1 v (Finset.mem_sdiff.1 hv).1]
    unfold flow
    simp_rw [mul_one]
    rw [mul_comm δ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have h3 : Xᶜ ⊆ (R \ X) ∪ Rᶜ := by
      intro u hu
      by_cases h4 : u ∈ R
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h4, Finset.mem_compl.1 hu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_compl.2 h4)
    exact (inn_mono h3 v).trans ((inn_union _ _ v).trans
      (by gcongr; exact hC.inflow v (Finset.mem_inter.1 hv).1))
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + s))
    (hΔ #(R ∩ X))
  have h4 := mul_le_mul_of_nonneg_right h2 (hΔ (#(R ∩ X) - 1))
  linarith

/-- What the weight of the residents loses. -/
theorem residents [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hs : 0 < s) (X : Finset V) :
    κ * ∑ v ∈ Xᶜ \ R, h v + s * H * flow G (fun _ => 1) (R ∩ X) (R \ X) -
      ι * s / 8 * H * #(R \ X) ≤
      (∑ w, fitR (1 + s) X w) * (∑ v ∈ Xᶜ, h v - bdOp G (1 + s) (fun Y => ∑ v ∈ Yᶜ, h v) X) := by
  rw [loss_sum_compl hd (by linarith)]
  have h1 : flow G h X Xᶜ + flow G h Xᶜ Xᶜ = ∑ v ∈ Xᶜ, temp G v * h v := by
    rw [flow_left, flow_univ_left]
  have h2 : flow G h Xᶜ X + flow G h Xᶜ Xᶜ = ∑ v ∈ Xᶜ, nbrMean G h v := by
    rw [flow_right, flow_univ_right]
  have h3 : κ * ∑ v ∈ Xᶜ \ R, h v - ι * s / 8 * H * #(R \ X) ≤
      ∑ v ∈ Xᶜ, (temp G v * h v - nbrMean G h v) := by
    rw [← Finset.sum_inter_add_sum_sdiff Xᶜ R]
    have h4 : Xᶜ ∩ R = R \ X := by
      ext v
      simp [and_comm]
    have h5 : -(ι * s / 8 * H * #(R \ X)) ≤ ∑ v ∈ Xᶜ ∩ R, (temp G v * h v - nbrMean G h v) := by
      rw [h4]
      have h6 : -(ι * s / 8 * H * #(R \ X)) = ∑ _v ∈ R \ X, -(ι * s / 8 * H) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [h6]
      refine Finset.sum_le_sum fun v hv => ?_
      have h7 := (Finset.mem_sdiff.1 hv).1
      rw [hC.root v h7]
      linarith [hC.inside v h7]
    have h6 : κ * ∑ v ∈ Xᶜ \ R, h v ≤ ∑ v ∈ Xᶜ \ R, (temp G v * h v - nbrMean G h v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have h7 := hC.outside v (Finset.mem_sdiff.1 hv).2
      have h8 : 0 ≤ nbrMean G h v :=
        mul_nonneg (Finset.sum_nonneg fun u _ => hC.pos u) (by positivity)
      linarith
    linarith
  rw [Finset.sum_sub_distrib, ← h1, ← h2] at h3
  have h4 : H * flow G (fun _ => 1) (R ∩ X) (R \ X) ≤ flow G h X Xᶜ := by
    have h5 : H * flow G (fun _ => 1) (R ∩ X) (R \ X) = flow G h (R ∩ X) (R \ X) := by
      unfold flow
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hC.root v (Finset.mem_sdiff.1 hv).1]
      ring
    rw [h5]
    refine (flow_mono_left hC.pos Finset.inter_subset_right _).trans
      (flow_mono_right hC.pos _ fun v hv => ?_)
    exact Finset.mem_compl.2 (Finset.mem_sdiff.1 hv).2
  have h5 := mul_le_mul_of_nonneg_left h4 hs.le
  linarith

/-- What the weight of the mutants loses. -/
theorem mutants [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hs : 0 < s) (hs1 : s ≤ 1) (hι : ι ≤ 1)
    (X : Finset V) :
    κ * ∑ v ∈ X \ R, h v - 3 / 2 * s * (H * #(X ∩ R)) ≤
      (∑ w, fitR (1 + s) X w) * (∑ v ∈ X, h v - bdOp G (1 + s) (fun Y => ∑ v ∈ Y, h v) X) := by
  refine le_trans ?_ (le_loss_sum hd (r := 1 + s) (r₀ := 1 + s) (by linarith) le_rfl hC.pos X)
  rw [← Finset.sum_inter_add_sum_sdiff X R]
  have hH := hC.top_pos
  have h5 : -(3 / 2 * s * (H * #(X ∩ R))) ≤
      ∑ v ∈ X ∩ R, (temp G v * h v - (1 + s) * nbrMean G h v) := by
    have h6 : -(3 / 2 * s * (H * #(X ∩ R))) = ∑ _v ∈ X ∩ R, -(3 / 2 * s * H) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h6]
    refine Finset.sum_le_sum fun v hv => ?_
    have h7 := (Finset.mem_inter.1 hv).2
    have h8 := nbrMean_le hd hC.le_top v
    rw [hC.root v h7]
    have h9 := hC.inside v h7
    have h10 := mul_le_mul_of_nonneg_left h8 hs.le
    have h11 : ι * s / 8 * H ≤ 1 / 8 * (s * H) := by
      have := mul_le_mul_of_nonneg_right hι (mul_pos hs hH).le
      linarith
    have h12 := mul_pos hs hH
    linarith
  have h6 : κ * ∑ v ∈ X \ R, h v ≤
      ∑ v ∈ X \ R, (temp G v * h v - (1 + s) * nbrMean G h v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have h7 := hC.outside v (Finset.mem_sdiff.1 hv).2
    have h8 : 0 ≤ nbrMean G h v :=
      mul_nonneg (Finset.sum_nonneg fun u _ => hC.pos u) (by positivity)
    nlinarith
  linarith

/-! ### The logarithms -/

/-- The loss of the logarithm of the weight of the residents, measured in units of `1 / c`. -/
theorem loss_log [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hs : 0 < s) {c : ℝ} (hc : 0 < c)
    (X : Finset V) :
    (κ * ∑ v ∈ Xᶜ \ R, h v + s * H * flow G (fun _ => 1) (R ∩ X) (R \ X) -
      ι * s / 8 * H * #(R \ X)) / (c + ∑ v ∈ Xᶜ, h v) ≤
      (∑ w, fitR (1 + s) X w) * (Real.log (1 + (∑ v ∈ Xᶜ, h v) / c) -
        bdOp G (1 + s) (fun Y => Real.log (1 + (∑ v ∈ Yᶜ, h v) / c)) X) := by
  have hr : 0 < 1 + s := by linarith
  have hS := sum_fitR_pos (V := V) hr X
  have h1 := le_loss_log (G := G) hd hr (f := fun Y => Real.log (1 + (∑ v ∈ Yᶜ, h v) / c))
    (q := fun Y => (∑ v ∈ Yᶜ, h v) / c) (fun Y => div_nonneg (hC.weight_nonneg _) hc.le)
    (fun Y => le_rfl) (X := X) rfl
  have h2 := mul_le_mul_of_nonneg_left h1 hS.le
  refine le_trans ?_ h2
  have h3 := hC.residents hd hs X
  have h4 : bdOp G (1 + s) (fun Y => (∑ v ∈ Yᶜ, h v) / c) X =
      bdOp G (1 + s) (fun Y => ∑ v ∈ Yᶜ, h v) X / c := by
    have h5 : (fun Y : Finset V => (∑ v ∈ Yᶜ, h v) / c) = c⁻¹ • fun Y => ∑ v ∈ Yᶜ, h v := by
      funext Y
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h5, bdOp_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h4]
  have h5 : 0 < c + ∑ v ∈ Xᶜ, h v := by linarith [hC.weight_nonneg Xᶜ]
  have h6 : (∑ w, fitR (1 + s) X w) * (((∑ v ∈ Xᶜ, h v) / c -
      bdOp G (1 + s) (fun Y => ∑ v ∈ Yᶜ, h v) X / c) / (1 + (∑ v ∈ Xᶜ, h v) / c)) =
      ((∑ w, fitR (1 + s) X w) * (∑ v ∈ Xᶜ, h v - bdOp G (1 + s) (fun Y => ∑ v ∈ Yᶜ, h v) X)) /
        (c + ∑ v ∈ Xᶜ, h v) := by
    field_simp
  rw [h6]
  exact div_le_div_of_nonneg_right h3 h5.le

/-- The fixation probability is at most the weight of the mutants, in units of `H`. -/
theorem fix_le_weight [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hs : 0 < s) (hs1 : s ≤ 1)
    (hι : ι ≤ 1) (hκ : 0 ≤ κ) (X : Finset V) : fix G (1 + s) X ≤ (∑ v ∈ X, h v) / H := by
  have hr : 0 < 1 + s := by linarith
  have hH := hC.top_pos
  have hS := fun X => sum_fitR_pos (V := V) hr X
  have hroot : ∀ X : Finset V, (R ∩ X).Nonempty → 1 ≤ (∑ v ∈ X, h v) / H := by
    intro X hX
    obtain ⟨v, hv⟩ := hX
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hv
    rw [le_div_iff₀ hH, one_mul, ← hC.root v h1]
    exact Finset.single_le_sum (f := h) (fun w _ => hC.pos w) h2
  refine (fix_le (G := G) hd hr (h := fun Y => min 1 ((∑ v ∈ Y, h v) / H)) (fun Y =>
    le_min zero_le_one (div_nonneg (hC.weight_nonneg _) hH.le)) ?_ ?_ X).trans (min_le_right _ _)
  · refine le_min le_rfl (hroot _ ?_)
    rw [Finset.inter_univ]
    exact hC.nonempty
  · intro Y hY hY'
    have h1 : bdOp G (1 + s) (fun Y => min 1 ((∑ v ∈ Y, h v) / H)) Y ≤ 1 :=
      (bdOp_mono (G := G) hr (g := fun _ => (1 : ℝ)) (fun Z => min_le_left _ _) Y).trans_eq
        (bdOp_const hd hr 1 Y)
    rcases le_total 1 ((∑ v ∈ Y, h v) / H) with h2 | h2
    · rw [min_eq_left h2]
      exact h1
    · by_cases hR : (R ∩ Y).Nonempty
      · rw [min_eq_left (hroot Y hR)]
        exact h1
      · have h3 : #(Y ∩ R) = 0 := by
          rw [Finset.inter_comm, Finset.card_eq_zero]
          exact Finset.not_nonempty_iff_eq_empty.1 hR
        have h4 := hC.mutants hd hs hs1 hι Y
        rw [h3, Nat.cast_zero, mul_zero, mul_zero, sub_zero] at h4
        have h5 : 0 ≤ ∑ v ∈ Y, h v - bdOp G (1 + s) (fun Y => ∑ v ∈ Y, h v) Y :=
          nonneg_of_mul_nonneg_right ((mul_nonneg hκ (hC.weight_nonneg _)).trans h4) (hS Y)
        have h6 := bdOp_mono (G := G) hr (f := fun Y => min 1 ((∑ v ∈ Y, h v) / H))
          (g := H⁻¹ • fun Y => ∑ v ∈ Y, h v) (fun Z => by
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [inv_mul_eq_div]
            exact min_le_right _ _) Y
        rw [bdOp_smul] at h6
        simp only [Pi.smul_apply, smul_eq_mul] at h6
        rw [min_eq_right h2, div_eq_inv_mul]
        have h7 : 0 ≤ H⁻¹ := by positivity
        nlinarith [mul_nonneg h7 h5]

end Core

/-! ### The five cases, with plain numbers -/

/-- `Λ` is the loss of the weight of the residents. -/
theorem cases_arith {s ι κ H a b x y e dA dB dT dP : ℝ} (hs : 0 < s) (hι : 0 < ι) (hι1 : ι ≤ 1)
    (hκ : 12 * s ≤ κ) (hH : 1 ≤ H) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : ι * min x y ≤ e)
    (hdA : (κ * a + s * H * e - ι * s / 8 * H * y) / (H + (a + H * y)) ≤ dA)
    (hdB : (κ * a + s * H * e - ι * s / 8 * H * y) / (1 + (a + H * y)) ≤ dB)
    (hdP : (κ * b - 3 / 2 * s * (H * x)) / (b + H * x) ≤ dP) (hbx : 0 < b + H * x)
    (h : (x = 0 ∧ 0 ≤ dT) ∨ (x ≤ y ∧ 2 ≤ dT) ∨ (y ≤ x ∧ 1 ≤ y ∧ -(1 / 2) ≤ dT) ∨
      (y = 0 ∧ 1 ≤ a ∧ -(1 / 2) ≤ dT)) :
    1 ≤ 4 / (ι * s) * dA + 4 / κ * dB + dT + 2 / κ * dP := by
  have hκ0 : 0 < κ := by linarith
  have hιs : 0 < ι * s := by positivity
  have hH0 : 0 < H := by linarith
  have he0 : 0 ≤ e := (mul_nonneg hι.le (le_min hx hy)).trans he
  have hHy : 0 ≤ H * y := by positivity
  have hHx : 0 ≤ H * x := by positivity
  have hsHe : 0 ≤ s * H * e := by positivity
  have hκa : 0 ≤ κ * a := by positivity
  -- the coefficients
  have c1 : 4 / (ι * s) * (ι * s / 8) = 1 / 2 := by field_simp; norm_num
  have c2 : 4 / κ * (ι * s / 8) ≤ 1 / 24 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ0]
    nlinarith
  have c3 : 2 / κ * (3 / 2 * s) ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ0]
    linarith
  have c4 : 0 ≤ 4 / (ι * s) := by positivity
  have c5 : 0 ≤ 4 / κ := by positivity
  have c6 : 0 ≤ 2 / κ := by positivity
  -- lower bounds that always hold
  have gA : -(ι * s / 8) ≤ dA := by
    refine le_trans ?_ hdA
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hιs.le ha, mul_nonneg hιs.le hH0.le]
  have gB : -(ι * s / 8) ≤ dB := by
    refine le_trans ?_ hdB
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hιs.le ha]
  have gP : -(3 / 2 * s) ≤ dP := by
    refine le_trans ?_ hdP
    rw [le_div_iff₀ hbx]
    nlinarith [mul_nonneg hκ0.le hb, mul_nonneg hs.le hb]
  have kA := mul_le_mul_of_nonneg_left gA c4
  have kB := mul_le_mul_of_nonneg_left gB c5
  have kP := mul_le_mul_of_nonneg_left gP c6
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- no mutant in the root
    have h3 : κ ≤ dP := by
      refine le_trans ?_ hdP
      rw [le_div_iff₀ hbx, h1]
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 c6
    have h5 : 2 / κ * κ = 2 := by field_simp
    linarith
  · -- a minority
    linarith
  · -- a majority
    rw [min_eq_right h1] at he
    have h4 : κ * a + 7 / 8 * (ι * s) * (H * y) ≤ κ * a + s * H * e - ι * s / 8 * H * y := by
      have h5 := mul_le_mul_of_nonneg_left he (mul_pos hs hH0).le
      linarith
    have h5 : 7 / 16 * (ι * s) ≤ dA := by
      refine le_trans ?_ hdA
      rw [le_div_iff₀ (by linarith)]
      refine le_trans ?_ h4
      have h6 : H ≤ H * y := by nlinarith
      have h7 : 7 / 16 * (ι * s) * a ≤ κ * a := by
        refine mul_le_mul_of_nonneg_right ?_ ha
        nlinarith
      have h8 := mul_le_mul_of_nonneg_left h6 hιs.le
      linarith
    have h6 : 0 ≤ dB := by
      refine le_trans ?_ hdB
      refine div_nonneg (le_trans ?_ h4) (by linarith)
      have := mul_nonneg hιs.le hHy
      linarith
    have h7 := mul_le_mul_of_nonneg_left h5 c4
    have h8 := mul_nonneg c5 h6
    have h9 : 4 / (ι * s) * (7 / 16 * (ι * s)) = 7 / 4 := by field_simp; norm_num
    linarith
  · -- only mutants in the root
    have h4 : 0 ≤ dA := by
      refine le_trans ?_ hdA
      refine div_nonneg ?_ (by linarith)
      rw [h1]
      linarith
    have h5 : κ / 2 ≤ dB := by
      refine le_trans ?_ hdB
      rw [le_div_iff₀ (by linarith), h1]
      nlinarith
    have h6 := mul_nonneg c4 h4
    have h7 := mul_le_mul_of_nonneg_left h5 c5
    have h8 : 4 / κ * (κ / 2) = 2 := by field_simp; norm_num
    linarith

/-! ### The bound -/

/-- From one mutant the fixation probability is at least `1 / N²`. -/
theorem inv_sq_le_fix (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 1 ≤ r) (v : V) :
    ((Fintype.card V : ℝ) ^ 2)⁻¹ ≤ fix G r {v} := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 := fix_mul_value hG hV (r := r) (by linarith) {v}
  have h2 : 0 ≤ (r - 1) * ∑' t, (bdOp G r)^[t] (gain G r) {v} :=
    mul_nonneg (by linarith) (tsum_nonneg fun t => iter_gain_nonneg (by linarith) t _)
  have h3 : ∀ u, (1 : ℝ) ≤ G.degree u := fun u => by exact_mod_cast hd u
  have h4 : (Fintype.card V : ℝ)⁻¹ ≤ value G {v} := by
    unfold value
    rw [Finset.sum_singleton]
    exact inv_anti₀ (by linarith [h3 v]) (by exact_mod_cast (G.degree_lt_card_verts v).le)
  have h5 : value G univ ≤ Fintype.card V := by
    unfold value
    calc ∑ v, (G.degree v : ℝ)⁻¹ ≤ ∑ _v : V, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ => inv_le_one_of_one_le₀ (h3 u)
      _ = Fintype.card V := by simp
  have h6 : 0 ≤ fix G r {v} := fix_nonneg hd (by linarith) _
  have h7 := mul_le_mul_of_nonneg_left h5 h6
  rw [pow_two, mul_inv, ← div_eq_mul_inv, div_le_iff₀ hN]
  linarith

theorem bdOp_div_const {r : ℝ} (f : Finset V → ℝ) (c : ℝ) (X : Finset V) :
    bdOp G r (fun Y => f Y / c) X = bdOp G r f X / c := by
  have h5 : (fun Y : Finset V => f Y / c) = c⁻¹ • f := by
    funext Y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h5, bdOp_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

namespace Core

variable {s ι κ δ : ℝ} {R : Finset V} {h : V → ℝ} {H : ℝ} (hC : Core G s ι κ δ R h H)
include hC

/-- What the count of the mutants in the root loses, in the four cases. -/
theorem count_cases [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hs : 0 < s) (hι : 0 < ι)
    {Δ : ℕ → ℝ} (hΔ : ∀ k, 0 ≤ Δ k) (h1 : ∀ k, Δ k ≤ (1 + s) * Δ (k + 1))
    (h2 : ∀ k, 2 * (k + 1) ≤ #R → 2 ≤ (k + 1) * (ι * ((1 + s) * Δ (k + 1) - Δ k) - δ * Δ k))
    (h3 : ∀ k, #R < 2 * (k + 1) → k + 1 ≤ #R → δ * (k + 1) * Δ k ≤ 1 / 2)
    {X : Finset V} (hX : X ≠ univ) {dT : ℝ}
    (hdT : (1 + s) * flow G (fun _ => 1) (R ∩ X) (R \ X) * Δ #(R ∩ X) -
      (flow G (fun _ => 1) (R ∩ X) (R \ X) + δ * #(R ∩ X)) * Δ (#(R ∩ X) - 1) ≤ dT) :
    ((#(R ∩ X) : ℝ) = 0 ∧ 0 ≤ dT) ∨ ((#(R ∩ X) : ℝ) ≤ #(R \ X) ∧ 2 ≤ dT) ∨
      ((#(R \ X) : ℝ) ≤ #(R ∩ X) ∧ (1 : ℝ) ≤ #(R \ X) ∧ -(1 / 2) ≤ dT) ∨
      ((#(R \ X) : ℝ) = 0 ∧ 1 ≤ ∑ v ∈ Xᶜ \ R, h v ∧ -(1 / 2) ≤ dT) := by
  have hxy : #(R ∩ X) + #(R \ X) = #R := Finset.card_inter_add_card_sdiff R X
  have he := hC.spread X
  have he0 : 0 ≤ flow G (fun _ => 1) (R ∩ X) (R \ X) := flow_nonneg (fun _ => zero_le_one) _ _
  rcases Nat.eq_zero_or_pos #(R ∩ X) with hx | hx
  · left
    have h4 : R ∩ X = ∅ := Finset.card_eq_zero.1 hx
    have h5 : flow G (fun _ => 1) (R ∩ X) (R \ X) = 0 := by
      rw [h4]
      unfold flow
      simp
    rw [hx, h5, Nat.cast_zero] at hdT
    refine ⟨by exact_mod_cast hx, ?_⟩
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, #(R ∩ X) = k + 1 := ⟨#(R ∩ X) - 1, by omega⟩
    set e := flow G (fun _ => 1) (R ∩ X) (R \ X) with hedef
    have h7 : 0 ≤ (1 + s) * Δ (k + 1) - Δ k := by linarith [h1 k]
    have h8 : e * ((1 + s) * Δ (k + 1) - Δ k) - δ * (k + 1) * Δ k ≤ dT := by
      refine le_trans (le_of_eq ?_) hdT
      rw [hk, Nat.add_sub_cancel]
      push_cast
      ring
    have h9 := mul_nonneg he0 h7
    by_cases h4 : 2 * (k + 1) ≤ #R
    · right; left
      have h5 : #(R ∩ X) ≤ #(R \ X) := by omega
      have h6 : (#(R ∩ X) : ℝ) ≤ #(R \ X) := by exact_mod_cast h5
      refine ⟨h6, ?_⟩
      rw [min_eq_left h6, hk] at he
      push_cast at he
      have h10 := mul_le_mul_of_nonneg_right he h7
      linarith [h2 k h4]
    · right; right
      have h5 : δ * (k + 1) * Δ k ≤ 1 / 2 := h3 k (by omega) (by omega)
      have h6 : -(1 / 2) ≤ dT := by linarith
      rcases Nat.eq_zero_or_pos #(R \ X) with hy | hy
      · right
        refine ⟨by exact_mod_cast hy, ?_, h6⟩
        have h10 : R ⊆ X := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hy)
        obtain ⟨w, hw⟩ : ∃ w, w ∉ X := by
          by_contra h11
          push Not at h11
          exact hX (Finset.eq_univ_iff_forall.2 h11)
        have h11 : w ∈ Xᶜ \ R :=
          Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 hw, fun h12 => hw (h10 h12)⟩
        exact (hC.one_le w).trans (Finset.single_le_sum (f := h) (fun w _ => hC.pos w) h11)
      · left
        exact ⟨by exact_mod_cast (by omega : #(R \ X) ≤ #(R ∩ X)), by exact_mod_cast hy, h6⟩

/-- **The time to fixation from every starting vertex.** -/
theorem fixationTime_le (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (hs : 0 < s) (hs1 : s ≤ 1)
    (hι : 0 < ι) (hι1 : ι ≤ 1) (hκ : 12 * s ≤ κ) {Δ : ℕ → ℝ} (hΔ : ∀ k, 0 ≤ Δ k)
    (h1 : ∀ k, Δ k ≤ (1 + s) * Δ (k + 1))
    (h2 : ∀ k, 2 * (k + 1) ≤ #R → 2 ≤ (k + 1) * (ι * ((1 + s) * Δ (k + 1) - Δ k) - δ * Δ k))
    (h3 : ∀ k, #R < 2 * (k + 1) → k + 1 ≤ #R → δ * (k + 1) * Δ k ≤ 1 / 2) (v : V) :
    fixationTime G (1 + s) (Measure.dirac {v}) ≤ ENNReal.ofReal
      (2 * Fintype.card V * (4 / (ι * s) * Real.log (1 + (∑ w, h w) / H) +
        4 / κ * Real.log (1 + ∑ w, h w) + ∑ j ∈ range #R, Δ j +
        4 / κ * Real.log (Fintype.card V))) := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have hr : 0 < 1 + s := by linarith
  have hκ0 : 0 < κ := by linarith
  have hH := hC.top_pos
  have hH1 : 1 ≤ H := by
    obtain ⟨w, hw⟩ := hC.nonempty
    exact (hC.one_le w).trans_eq (hC.root w hw)
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set A : Finset V → ℝ := fun X => Real.log (1 + (∑ w ∈ Xᶜ, h w) / H) with hA
  set B : Finset V → ℝ := fun X => Real.log (1 + (∑ w ∈ Xᶜ, h w) / 1) with hB
  set T : Finset V → ℝ := fun X => ∑ j ∈ range #R, Δ j - ∑ j ∈ range #(R ∩ X), Δ j with hT
  set F : Finset V → ℝ := fun X => A X * (2 * N * (4 / (ι * s))) + B X * (2 * N * (4 / κ)) +
    T X * (2 * N) + 0 with hF
  have hlog : ∀ c : ℝ, 0 < c → ∀ Y : Finset V, 0 ≤ Real.log (1 + (∑ w ∈ Y, h w) / c) :=
    fun c hc Y => Real.log_nonneg (by linarith [div_nonneg (hC.weight_nonneg Y) hc.le])
  have hlogm : ∀ c : ℝ, 0 < c → ∀ Y Z : Finset V, Y ⊆ Z →
      Real.log (1 + (∑ w ∈ Y, h w) / c) ≤ Real.log (1 + (∑ w ∈ Z, h w) / c) := by
    intro c hc Y Z hYZ
    have h4 := div_nonneg (hC.weight_nonneg Y) hc.le
    have h5 : ∑ w ∈ Y, h w ≤ ∑ w ∈ Z, h w :=
      Finset.sum_le_sum_of_subset_of_nonneg hYZ fun w _ _ => hC.pos w
    refine Real.log_le_log (by linarith) ?_
    gcongr
  have hTm : ∀ a b : ℕ, a ≤ b → ∑ j ∈ range a, Δ j ≤ ∑ j ∈ range b, Δ j := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hab) fun j _ _ => hΔ j
  have hT0 : ∀ X, 0 ≤ T X := fun X =>
    sub_nonneg.2 (hTm _ _ (Finset.card_le_card Finset.inter_subset_left))
  have cA : 0 ≤ 2 * N * (4 / (ι * s)) := by positivity
  have cB : 0 ≤ 2 * N * (4 / κ) := by positivity
  have hmain := conditional_le (G := G) hG hV (r := 1 + s) (by linarith) (F := F)
    (Ψ := fun X => (∑ w ∈ X, h w) / H) (c := 2 * N * (2 / κ)) (by positivity) ?_ ?_
    (hC.fix_le_weight hd hs hs1 hι1 hκ0.le) ?_ v
  · refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
    -- the start
    have e1 : A {v} ≤ Real.log (1 + (∑ w, h w) / H) := hlogm H hH _ _ (Finset.subset_univ _)
    have e2 : B {v} ≤ Real.log (1 + ∑ w, h w) := by
      have := hlogm 1 one_pos ({v}ᶜ : Finset V) univ (Finset.subset_univ _)
      simpa only [hB, div_one] using this
    have e3 : T {v} ≤ ∑ j ∈ range #R, Δ j :=
      sub_le_self _ (Finset.sum_nonneg fun j _ => hΔ j)
    have e4 : Real.log ((∑ w ∈ ({v} : Finset V), h w) / H / fix G (1 + s) {v}) ≤
        2 * Real.log N := by
      have h4 := inv_sq_le_fix hG hV (r := 1 + s) (by linarith) v
      rw [← hNdef] at h4
      have h5 : 0 < (N ^ 2)⁻¹ := by positivity
      have h6 : 0 < fix G (1 + s) {v} := h5.trans_le h4
      rw [Finset.sum_singleton]
      have h7 : 0 < h v := by linarith [hC.one_le v]
      have h8 : h v / H ≤ 1 := (div_le_one hH).2 (hC.le_top v)
      rw [← Real.log_rpow hN]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ h6]
      refine h8.trans ?_
      have h9 : (N ^ (2 : ℝ)) = N ^ 2 := by norm_cast
      rw [h9]
      calc (1 : ℝ) = N ^ 2 * (N ^ 2)⁻¹ := by field_simp
        _ ≤ _ := by gcongr
    have k1 := mul_le_mul_of_nonneg_right e1 cA
    have k2 := mul_le_mul_of_nonneg_right e2 cB
    have k3 := mul_le_mul_of_nonneg_right e3 (by positivity : 0 ≤ 2 * N)
    have k4 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ 2 * N * (2 / κ))
    simp only [hF]
    refine (add_le_add (add_le_add (add_le_add (add_le_add k1 k2) k3) le_rfl) k4).trans_eq ?_
    ring
  · intro X
    simp only [hF]
    have := mul_nonneg (hlog H hH Xᶜ) cA
    have := mul_nonneg (hlog 1 one_pos Xᶜ) cB
    have := mul_nonneg (hT0 X) (by positivity : 0 ≤ 2 * N)
    linarith
  · intro X w
    have h4 : (insert w X)ᶜ ⊆ Xᶜ := Finset.compl_subset_compl.2 (Finset.subset_insert w X)
    have k1 := mul_le_mul_of_nonneg_right (hlogm H hH _ _ h4) cA
    have k2 := mul_le_mul_of_nonneg_right (hlogm 1 one_pos _ _ h4) cB
    have h5 : T (insert w X) ≤ T X := sub_le_sub_left (hTm _ _ (Finset.card_le_card
      (Finset.inter_subset_inter_left (Finset.subset_insert w X)))) _
    have k3 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2 * N)
    simp only [hF]
    linarith
  · -- the loss
    intro X hX hX'
    have hS := sum_fitR_pos (V := V) hr X
    set S := ∑ w, fitR (1 + s) X w with hSdef
    have hS2 : S ≤ 2 * N := by
      rw [hSdef, sum_fitR]
      have h4 : (#X : ℝ) ≤ N := by
        rw [hNdef]
        exact_mod_cast Finset.card_le_univ X
      have h5 : (0 : ℝ) ≤ #X := by positivity
      nlinarith
    have hXpos : 0 < ∑ w ∈ X, h w := by
      obtain ⟨w, hw⟩ := Finset.ne_empty_iff_nonempty.1 hX
      have := Finset.single_le_sum (f := h) (fun w _ => hC.pos w) hw
      linarith [hC.one_le w]
    have hsplit : ∑ w ∈ Xᶜ, h w = ∑ w ∈ Xᶜ \ R, h w + H * #(R \ X) := by
      have h4 : Xᶜ ∩ R = R \ X := by
        ext w
        simp [and_comm]
      rw [hC.weight_split Xᶜ, h4]
    have hsplit' : ∑ w ∈ X, h w = ∑ w ∈ X \ R, h w + H * #(R ∩ X) := by
      rw [hC.weight_split X, Finset.inter_comm]
    have lA : (κ * ∑ w ∈ Xᶜ \ R, h w + s * H * flow G (fun _ => 1) (R ∩ X) (R \ X) -
        ι * s / 8 * H * #(R \ X)) / (H + (∑ w ∈ Xᶜ \ R, h w + H * #(R \ X))) ≤
        S * (A X - bdOp G (1 + s) A X) := by
      rw [← hsplit]
      exact hC.loss_log hd hs hH X
    have lB : (κ * ∑ w ∈ Xᶜ \ R, h w + s * H * flow G (fun _ => 1) (R ∩ X) (R \ X) -
        ι * s / 8 * H * #(R \ X)) / (1 + (∑ w ∈ Xᶜ \ R, h w + H * #(R \ X))) ≤
        S * (B X - bdOp G (1 + s) B X) := by
      rw [← hsplit]
      exact hC.loss_log hd hs one_pos X
    have lT := hC.count hd hs hΔ (∑ j ∈ range #R, Δ j) X
    have lP : (κ * ∑ w ∈ X \ R, h w - 3 / 2 * s * (H * #(R ∩ X))) /
        (∑ w ∈ X \ R, h w + H * #(R ∩ X)) ≤
        S * (1 - bdOp G (1 + s) (fun Y => (∑ w ∈ Y, h w) / H) X / ((∑ w ∈ X, h w) / H)) := by
      have h4 := hC.mutants hd hs hs1 hι1 X
      rw [Finset.inter_comm] at h4
      rw [bdOp_div_const (fun Y => ∑ w ∈ Y, h w) H X, ← hsplit', div_le_iff₀ hXpos]
      refine h4.trans_eq ?_
      rw [div_div_div_cancel_right₀ hH.ne', mul_assoc, sub_mul, one_mul,
        div_mul_cancel₀ _ hXpos.ne']
    have key := cases_arith hs hι hι1 hκ hH1 (hC.weight_nonneg (Xᶜ \ R)) (hC.weight_nonneg (X \ R))
      (Nat.cast_nonneg #(R ∩ X)) (Nat.cast_nonneg #(R \ X)) (hC.spread X) lA lB lP
      (by rw [← hsplit']; exact hXpos)
      (hC.count_cases hd hs hι hΔ h1 h2 h3 hX' lT)
    rw [hF, bdOp_combine hd hr A B T]
    set b : ℝ := 4 / (ι * s) * (A X - bdOp G (1 + s) A X) + 4 / κ * (B X - bdOp G (1 + s) B X) +
      (T X - bdOp G (1 + s) T X) + 2 / κ * (1 - bdOp G (1 + s) (fun Y => (∑ w ∈ Y, h w) / H) X /
        ((∑ w ∈ X, h w) / H)) with hb
    have h4 : 1 ≤ S * b := by
      refine key.trans_eq ?_
      rw [hb]
      ring
    have h5 : 0 < b := pos_of_mul_pos_right (one_pos.trans_le h4) hS.le
    have h6 := h4.trans (mul_le_mul_of_nonneg_right hS2 h5.le)
    refine h6.trans_eq ?_
    rw [hb]
    ring

end Core

end Fixation

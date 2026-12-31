import Fixation.Layers
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
An upper bound for the absorption time from one potential function.

Let `R` be a set of vertices (the root) and `h ≥ 1` a function on the vertices that is largest on
`R`.  Suppose that outside `R` a mutant loses more `h` by being replaced than it gains by having
offspring, even at fitness `r₀`.  Then mutants that have not reached `R` die out quickly, and so do
residents when all of `R` is mutant.  While `R` is mixed, the square of the sum of the reproductive
values `1 / deg v` grows.  The potential adds these two effects.
-/

open Finset

namespace Fixation

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Flows -/

/-- The rate at which offspring of `A` lands on `B`, each landing place `v` counted `h v` times. -/
noncomputable def flow (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → ℝ) (A B : Finset V) : ℝ :=
  ∑ v ∈ B, (∑ u ∈ A with G.Adj u v, (G.degree u : ℝ)⁻¹) * h v

/-- The rate at which `v` is replaced when all fitnesses are 1 (times the number of vertices). -/
noncomputable def temp (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℝ :=
  ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)⁻¹

/-- The mean of `h` over the neighbours of `v`. -/
noncomputable def nbrMean (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → ℝ) (v : V) : ℝ :=
  (∑ u ∈ G.neighborFinset v, h u) * (G.degree v : ℝ)⁻¹

theorem flow_nonneg {h : V → ℝ} (hh : ∀ v, 0 ≤ h v) (A B : Finset V) : 0 ≤ flow G h A B :=
  Finset.sum_nonneg fun v _ => mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (hh v)

theorem flow_left (h : V → ℝ) (X B : Finset V) :
    flow G h X B + flow G h Xᶜ B = flow G h univ B := by
  unfold flow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← add_mul]
  congr 1
  simp_rw [Finset.sum_filter]
  exact Finset.sum_add_sum_compl X _

theorem flow_right (h : V → ℝ) (A X : Finset V) :
    flow G h A X + flow G h A Xᶜ = flow G h A univ :=
  Finset.sum_add_sum_compl X _

theorem flow_univ_left (h : V → ℝ) (B : Finset V) :
    flow G h univ B = ∑ v ∈ B, temp G v * h v := by
  unfold flow temp
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp [G.adj_comm]

theorem flow_univ_right (h : V → ℝ) (A : Finset V) :
    flow G h A univ = ∑ v ∈ A, nbrMean G h v := by
  unfold flow nbrMean
  simp_rw [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : G.neighborFinset u = ({v | G.Adj u v} : Finset V) := by
    ext v
    simp
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · ring
  · ring

/-! ### Linear functions -/

/-- What `∑ v ∈ X, h v` loses in one step. -/
theorem loss_sum [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (h : V → ℝ)
    (X : Finset V) :
    (∑ w, fitR r X w) * (∑ v ∈ X, h v - bdOp G r (fun Y => ∑ v ∈ Y, h v) X) =
      flow G h Xᶜ X - r * flow G h X Xᶜ := by
  rw [sub_bdOp hd hr (fun Y => ∑ v ∈ Y, h v) X]
  unfold flow
  have h1 : ∀ v ∈ Xᶜ, r * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      (∑ v ∈ X, h v - ∑ w ∈ insert v X, h w) =
      -(r * ((∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) * h v)) := by
    intro v hv
    rw [Finset.sum_insert (Finset.mem_compl.1 hv)]
    ring
  have h2 : ∀ v ∈ X, (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      (∑ v ∈ X, h v - ∑ w ∈ X.erase v, h w) =
      (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) * h v := by
    intro v hv
    rw [← Finset.add_sum_erase X h hv]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- What `∑ v ∈ Xᶜ, h v` loses in one step. -/
theorem loss_sum_compl [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (h : V → ℝ)
    (X : Finset V) :
    (∑ w, fitR r X w) * (∑ v ∈ Xᶜ, h v - bdOp G r (fun Y => ∑ v ∈ Yᶜ, h v) X) =
      r * flow G h X Xᶜ - flow G h Xᶜ X := by
  have e : (fun Y : Finset V => ∑ v ∈ Yᶜ, h v) =
      (fun _ => ∑ v, h v) + (-1 : ℝ) • fun Y => ∑ v ∈ Y, h v := by
    funext Y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [Finset.sum_add_sum_compl Y h]
  rw [e, bdOp_add, bdOp_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [bdOp_const hd hr]
  linear_combination (∑ w, fitR r X w) * Finset.sum_add_sum_compl X h - loss_sum hd hr h X

/-- The loss is at least what the vertices of `X` lose by being replaced, minus what they gain by
offspring at fitness `r₀`. -/
theorem le_loss_sum [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r r₀ : ℝ} (hr : 1 ≤ r) (hr0 : r ≤ r₀)
    {h : V → ℝ} (hh : ∀ v, 0 ≤ h v) (X : Finset V) :
    ∑ v ∈ X, (temp G v * h v - r₀ * nbrMean G h v) ≤
      (∑ w, fitR r X w) * (∑ v ∈ X, h v - bdOp G r (fun Y => ∑ v ∈ Y, h v) X) := by
  rw [loss_sum hd (by linarith), Finset.sum_sub_distrib, ← Finset.mul_sum, ← flow_univ_left,
    ← flow_univ_right, ← flow_left h X X, ← flow_right h X X]
  have h1 := flow_nonneg (G := G) hh X X
  have h2 := flow_nonneg (G := G) hh X Xᶜ
  nlinarith [mul_nonneg (sub_nonneg.2 hr0) h2, mul_nonneg (sub_nonneg.2 (hr.trans hr0)) h1]

/-- The same for the residents. -/
theorem le_loss_sum_compl [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r r₀ : ℝ} (hr : 1 ≤ r)
    (hr0 : r ≤ r₀) {h : V → ℝ} (hh : ∀ v, 0 ≤ h v) (X : Finset V) :
    ∑ v ∈ Xᶜ, (temp G v * h v - r₀ * nbrMean G h v) ≤
      (∑ w, fitR r X w) * (∑ v ∈ Xᶜ, h v - bdOp G r (fun Y => ∑ v ∈ Yᶜ, h v) X) := by
  rw [loss_sum_compl hd (by linarith), Finset.sum_sub_distrib, ← Finset.mul_sum, ← flow_univ_left,
    ← flow_univ_right, ← flow_left h X Xᶜ, ← flow_right h Xᶜ X]
  have h1 := flow_nonneg (G := G) hh X Xᶜ
  have h2 := flow_nonneg (G := G) hh Xᶜ Xᶜ
  have h3 := flow_nonneg (G := G) hh Xᶜ X
  nlinarith [mul_nonneg (sub_nonneg.2 hr) h1, mul_nonneg (sub_nonneg.2 (hr.trans hr0)) h2,
    mul_nonneg (sub_nonneg.2 (hr.trans hr0)) h3]

/-! ### The sum of the reproductive values -/

/-- The sum of `1 / deg v` over `X`. -/
noncomputable def value (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℝ :=
  ∑ v ∈ X, (G.degree v : ℝ)⁻¹

theorem value_nonneg (X : Finset V) : 0 ≤ value G X := Finset.sum_nonneg fun _ _ => by positivity

theorem value_le (X : Finset V) : value G X ≤ value G univ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun _ _ _ => by positivity

/-- As much value flows from `X` to the complement as back. -/
theorem flow_value_comm (X Y : Finset V) :
    flow G (fun v => (G.degree v : ℝ)⁻¹) X Y = flow G (fun v => (G.degree v : ℝ)⁻¹) Y X := by
  unfold flow
  simp_rw [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm u v]
  split_ifs <;> ring

/-- The square of the value grows, on average, by at least the part that comes from one edge
between a mutant and a resident. -/
theorem gain_value_sq [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 1 ≤ r) (X : Finset V)
    (c : ℝ) : (∑ v ∈ Xᶜ, r * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) * (G.degree v : ℝ)⁻¹ ^ 2 +
      ∑ v ∈ X, (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) * (G.degree v : ℝ)⁻¹ ^ 2) ≤
      (∑ w, fitR r X w) * ((c - value G X ^ 2) - bdOp G r (fun Y => c - value G Y ^ 2) X) := by
  rw [sub_bdOp hd (by linarith) (fun Y => c - value G Y ^ 2) X]
  have h1 : ∀ v ∈ Xᶜ, r * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      ((c - value G X ^ 2) - (c - value G (insert v X) ^ 2)) =
      2 * value G X * (r * ((∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) * (G.degree v : ℝ)⁻¹)) +
      r * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) * (G.degree v : ℝ)⁻¹ ^ 2 := by
    intro v hv
    unfold value
    rw [Finset.sum_insert (Finset.mem_compl.1 hv)]
    ring
  have h2 : ∀ v ∈ X, (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      ((c - value G X ^ 2) - (c - value G (X.erase v) ^ 2)) =
      -(2 * value G X) * ((∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) * (G.degree v : ℝ)⁻¹) +
      (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) * (G.degree v : ℝ)⁻¹ ^ 2 := by
    intro v hv
    have h3 : value G X = (G.degree v : ℝ)⁻¹ + value G (X.erase v) :=
      (Finset.add_sum_erase X (fun v => (G.degree v : ℝ)⁻¹) hv).symm
    rw [h3]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h3 := flow_value_comm (G := G) X Xᶜ
  have h4 := flow_nonneg (G := G) (h := fun v => (G.degree v : ℝ)⁻¹) (fun v => by positivity) X Xᶜ
  unfold flow at h3 h4
  rw [← h3]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hr) h4) (value_nonneg (G := G) X)]

/-- The square of the value never decreases on average. -/
theorem gain_value_nonneg [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 1 ≤ r)
    (X : Finset V) (c : ℝ) :
    0 ≤ (∑ w, fitR r X w) * ((c - value G X ^ 2) - bdOp G r (fun Y => c - value G Y ^ 2) X) := by
  refine le_trans (add_nonneg ?_ ?_) (gain_value_sq hd hr X c)
  · exact Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (by linarith)
      (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
  · exact Finset.sum_nonneg fun v _ => mul_nonneg
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

/-- With an edge between a mutant and a resident of degrees at most `D`. -/
theorem gain_value_edge [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 1 ≤ r) {X : Finset V}
    (c : ℝ) {u v : V} (hu : u ∈ X) (hv : v ∉ X) (huv : G.Adj u v) {D : ℝ}
    (hDu : (G.degree u : ℝ) ≤ D) (hDv : (G.degree v : ℝ) ≤ D) :
    2 * D⁻¹ ^ 3 ≤
      (∑ w, fitR r X w) * ((c - value G X ^ 2) - bdOp G r (fun Y => c - value G Y ^ 2) X) := by
  refine le_trans ?_ (gain_value_sq hd hr X c)
  have hu0 : (0 : ℝ) < G.degree u := by exact_mod_cast hd u
  have hv0 : (0 : ℝ) < G.degree v := by exact_mod_cast hd v
  have hD : 0 < D := hu0.trans_le hDu
  have iu : D⁻¹ ≤ (G.degree u : ℝ)⁻¹ := inv_anti₀ hu0 hDu
  have iv : D⁻¹ ≤ (G.degree v : ℝ)⁻¹ := inv_anti₀ hv0 hDv
  have iD : 0 ≤ D⁻¹ := by positivity
  have h1 : D⁻¹ ^ 3 ≤ ∑ v ∈ Xᶜ, r * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      (G.degree v : ℝ)⁻¹ ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun v => r * (∑ u ∈ X with G.Adj u v,
      (G.degree u : ℝ)⁻¹) * (G.degree v : ℝ)⁻¹ ^ 2) (fun w _ => mul_nonneg (mul_nonneg (by linarith)
        (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)) (Finset.mem_compl.2 hv))
    have h2 : (G.degree u : ℝ)⁻¹ ≤ ∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹ :=
      Finset.single_le_sum (f := fun u => (G.degree u : ℝ)⁻¹) (fun _ _ => by positivity)
        (Finset.mem_filter.2 ⟨hu, huv⟩)
    calc D⁻¹ ^ 3 = 1 * D⁻¹ * D⁻¹ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact iu.trans h2
  have h3 : D⁻¹ ^ 3 ≤ ∑ v ∈ X, (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) *
      (G.degree v : ℝ)⁻¹ ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun v => (∑ u ∈ Xᶜ with G.Adj u v,
      (G.degree u : ℝ)⁻¹) * (G.degree v : ℝ)⁻¹ ^ 2) (fun w _ => mul_nonneg
        (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hu)
    have h2 : (G.degree v : ℝ)⁻¹ ≤ ∑ w ∈ Xᶜ with G.Adj w u, (G.degree w : ℝ)⁻¹ :=
      Finset.single_le_sum (f := fun u => (G.degree u : ℝ)⁻¹) (fun _ _ => by positivity)
        (Finset.mem_filter.2 ⟨Finset.mem_compl.2 hv, huv.symm⟩)
    calc D⁻¹ ^ 3 = D⁻¹ * D⁻¹ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact iv.trans h2
  linarith

/-! ### The potential -/

section potential

variable (G) in
/-- A set `R` of vertices, the root, and a function `h` on the vertices as described at the top. -/
structure Root (r₀ : ℝ) (R : Finset V) (h : V → ℝ) (H κ D : ℝ) : Prop where
  nonempty : R.Nonempty
  one_le : ∀ v, 1 ≤ h v
  le_top : ∀ v, h v ≤ H
  root : ∀ v ∈ R, h v = H
  drift : ∀ v ∉ R, r₀ * nbrMean G h v + κ * h v ≤ temp G v * h v
  half : ∑ v ∈ Rᶜ, h v ≤ ∑ v ∈ R, h v
  edge : ∀ X : Finset V, (∃ v ∈ R, v ∈ X) → (∃ v ∈ R, v ∉ X) →
    ∃ u ∈ X, ∃ v ∉ X, G.Adj u v ∧ (G.degree u : ℝ) ≤ D ∧ (G.degree v : ℝ) ≤ D

variable {r₀ : ℝ} {R : Finset V} {h : V → ℝ} {H κ D : ℝ}

/-- The total weight of `h` on the smaller of the two sides, on a logarithmic scale. -/
noncomputable def side (h : V → ℝ) (X : Finset V) : ℝ :=
  Real.log (1 + min (∑ v ∈ X, h v) (∑ v ∈ Xᶜ, h v))

theorem side_nonneg (hh : ∀ v, 1 ≤ h v) (X : Finset V) : 0 ≤ side h X := by
  apply Real.log_nonneg
  have h1 : ∀ Y : Finset V, 0 ≤ ∑ v ∈ Y, h v :=
    fun Y => Finset.sum_nonneg fun v _ => zero_le_one.trans (hh v)
  linarith [le_min (h1 X) (h1 Xᶜ)]

/-- The logarithm lies below its tangents, so its loss is at least the relative loss. -/
theorem le_loss_log [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r)
    {f q : Finset V → ℝ} (hq : ∀ X, 0 ≤ q X) (hf : ∀ X, f X ≤ Real.log (1 + q X)) {X : Finset V}
    (hX : f X = Real.log (1 + q X)) :
    (q X - bdOp G r q X) / (1 + q X) ≤ f X - bdOp G r f X := by
  have h0 : 0 < 1 + q X := by linarith [hq X]
  have h1 : ∀ Y, f Y ≤ ((fun _ => Real.log (1 + q X) - q X / (1 + q X) : Finset V → ℝ) +
      (1 + q X)⁻¹ • q) Y := by
    intro Y
    have h2 : 0 < 1 + q Y := by linarith [hq Y]
    have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h0)
    rw [Real.log_div h2.ne' h0.ne'] at h3
    have h4 : (1 + q Y) / (1 + q X) - 1 = (1 + q X)⁻¹ * q Y - q X / (1 + q X) := by
      field_simp
      ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hf Y]
  have h2 := bdOp_mono (G := G) hr h1 X
  rw [bdOp_add, bdOp_smul] at h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  rw [bdOp_const hd hr] at h2
  rw [hX]
  have h3 : (q X - bdOp G r q X) / (1 + q X) = q X / (1 + q X) - (1 + q X)⁻¹ * bdOp G r q X := by
    field_simp
  rw [h3]
  linarith

/-- The part of the potential that pays for the time with a mixed root. -/
noncomputable def escape (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → ℝ) (H : ℝ)
    (X : Finset V) : ℝ :=
  min (value G univ ^ 2 / H * ∑ v ∈ X, h v) (value G univ ^ 2 - value G X ^ 2)

theorem escape_nonneg (hh : ∀ v, 1 ≤ h v) (hH : 0 < H) (X : Finset V) : 0 ≤ escape G h H X := by
  refine le_min (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun v _ => zero_le_one.trans (hh v))) ?_
  nlinarith [value_le (G := G) X, value_nonneg (G := G) X]

theorem nbrMean_le (hd : ∀ u, 0 < G.degree u) (hh : ∀ v, h v ≤ H) (v : V) : nbrMean G h v ≤ H := by
  have h0 : (0 : ℝ) < G.degree v := by exact_mod_cast hd v
  unfold nbrMean
  rw [mul_inv_le_iff₀ h0]
  refine (Finset.sum_le_sum fun u _ => hh u).trans_eq ?_
  rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]

theorem temp_nonneg (v : V) : 0 ≤ temp G v := Finset.sum_nonneg fun _ _ => by positivity

namespace Root

variable (hR : Root G r₀ R h H κ D)
include hR

theorem top_pos : 0 < H := by
  obtain ⟨v, hv⟩ := hR.nonempty
  linarith [hR.one_le v, hR.le_top v]

/-- A side that does not meet the root loses at least `κ` times its weight. -/
theorem side_pure {Z : Finset V} (hZ : ∀ v ∈ R, v ∉ Z) :
    κ * ∑ v ∈ Z, h v ≤ ∑ v ∈ Z, (temp G v * h v - r₀ * nbrMean G h v) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv => by linarith [hR.drift v fun h => hZ v h hv]

/-- A side gains at most `r₀` times its weight. -/
theorem side_any (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ r₀) (hκ : 0 ≤ κ) (Z : Finset V) :
    -(r₀ * ∑ v ∈ Z, h v) ≤ ∑ v ∈ Z, (temp G v * h v - r₀ * nbrMean G h v) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 : 0 ≤ h v := zero_le_one.trans (hR.one_le v)
  by_cases hv : v ∈ R
  · have h2 := mul_le_mul_of_nonneg_left (nbrMean_le hd hR.le_top v) h0
    rw [hR.root v hv]
    nlinarith [mul_nonneg (temp_nonneg (G := G) v) hR.top_pos.le]
  · nlinarith [hR.drift v hv, mul_nonneg h0 h1, mul_nonneg hκ h1]

theorem weight_nonneg (Z : Finset V) : 0 ≤ ∑ v ∈ Z, h v :=
  Finset.sum_nonneg fun v _ => zero_le_one.trans (hR.one_le v)

theorem one_le_weight {Z : Finset V} (hZ : Z.Nonempty) : 1 ≤ ∑ v ∈ Z, h v := by
  obtain ⟨v, hv⟩ := hZ
  exact (hR.one_le v).trans (Finset.single_le_sum (f := h)
    (fun w _ => zero_le_one.trans (hR.one_le w)) hv)

/-- A set that does not meet the root weighs at most as much as its complement. -/
theorem weight_le {Z W : Finset V} (hZ : ∀ v ∈ R, v ∉ Z) (hW : ∀ v ∈ R, v ∈ W) :
    ∑ v ∈ Z, h v ≤ ∑ v ∈ W, h v := by
  have h0 : ∀ v, 0 ≤ h v := fun v => zero_le_one.trans (hR.one_le v)
  calc ∑ v ∈ Z, h v ≤ ∑ v ∈ Rᶜ, h v :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun v hv => Finset.mem_compl.2 fun hv2 => hZ v hv2 hv) fun v _ _ => h0 v
    _ ≤ ∑ v ∈ R, h v := hR.half
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => hW v hv) fun v _ _ => h0 v

/-- The loss of `side` when the smaller side does not meet the root. -/
theorem loss_side_pure [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hκ : 0 ≤ κ) {r : ℝ} (hr : 0 < r)
    {X Z : Finset V} {q : Finset V → ℝ} (hq : ∀ Y, 0 ≤ q Y)
    (hs : ∀ Y, side h Y ≤ Real.log (1 + q Y))
    (hX : side h X = Real.log (1 + q X)) (hqX : q X = ∑ v ∈ Z, h v) (hZ : ∀ v ∈ R, v ∉ Z)
    (hZ0 : Z.Nonempty) {S : ℝ} (hS : 0 < S)
    (hl : ∑ v ∈ Z, (temp G v * h v - r₀ * nbrMean G h v) ≤ S * (q X - bdOp G r q X)) :
    κ / 2 ≤ S * (side h X - bdOp G r (side h) X) := by
  have h1 := le_loss_log hd hr hq hs hX
  have h2 := hR.one_le_weight hZ0
  have h3 := (hR.side_pure hZ).trans hl
  rw [← hqX] at h2 h3
  have h4 : 0 < 1 + q X := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hS.le)
  rw [← mul_div_assoc, div_le_div_iff₀ two_pos h4]
  nlinarith

/-- The loss of `side` in general. -/
theorem loss_side_any [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ r₀) (hκ : 0 ≤ κ) {r : ℝ}
    (hr : 0 < r) {X Z : Finset V} {q : Finset V → ℝ} (hq : ∀ Y, 0 ≤ q Y)
    (hs : ∀ Y, side h Y ≤ Real.log (1 + q Y)) (hX : side h X = Real.log (1 + q X))
    (hqX : q X = ∑ v ∈ Z, h v) {S : ℝ} (hS : 0 < S)
    (hl : ∑ v ∈ Z, (temp G v * h v - r₀ * nbrMean G h v) ≤ S * (q X - bdOp G r q X)) :
    -r₀ ≤ S * (side h X - bdOp G r (side h) X) := by
  have h1 := le_loss_log hd hr hq hs hX
  have h3 := (hR.side_any hd h0 hκ Z).trans hl
  rw [← hqX] at h3
  have h4 : 0 < 1 + q X := by linarith [hq X]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hS.le)
  rw [← mul_div_assoc, le_div_iff₀ h4]
  nlinarith

/-- The loss of `escape` is at least the gain of the squared value as soon as a mutant is in the
root. -/
theorem loss_escape_root [Nonempty V] {r : ℝ} (hr : 0 < r) {X : Finset V}
    (hX : ∃ v ∈ R, v ∈ X) :
    (value G univ ^ 2 - value G X ^ 2) -
      bdOp G r (fun Y => value G univ ^ 2 - value G Y ^ 2) X ≤
      escape G h H X - bdOp G r (escape G h H) X := by
  obtain ⟨v, hv, hvX⟩ := hX
  have hH := hR.top_pos
  have h1 : H ≤ ∑ v ∈ X, h v := by
    rw [← hR.root v hv]
    exact Finset.single_le_sum (f := h) (fun w _ => zero_le_one.trans (hR.one_le w)) hvX
  have h2 : escape G h H X = value G univ ^ 2 - value G X ^ 2 := by
    refine min_eq_right ?_
    have h3 : value G univ ^ 2 ≤ value G univ ^ 2 / H * ∑ v ∈ X, h v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hH]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    linarith [sq_nonneg (value G X)]
  rw [h2]
  have h4 := bdOp_mono (G := G) hr (f := escape G h H)
    (g := fun Y => value G univ ^ 2 - value G Y ^ 2) (fun Y => min_le_right _ _) X
  linarith

/-- The loss of `escape` is never negative. -/
theorem loss_escape_nonneg [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hκ : 0 ≤ κ) {r : ℝ}
    (hr : 1 ≤ r) (hr0 : r ≤ r₀) (X : Finset V) :
    0 ≤ escape G h H X - bdOp G r (escape G h H) X := by
  have hr1 : 0 < r := by linarith
  have hS : 0 < ∑ w, fitR r X w := Finset.sum_pos (fun w _ => fitR_pos hr1 X w) univ_nonempty
  have h1 : 0 ≤ (value G univ ^ 2 - value G X ^ 2) -
      bdOp G r (fun Y => value G univ ^ 2 - value G Y ^ 2) X :=
    nonneg_of_mul_nonneg_right (gain_value_nonneg hd hr X _) hS
  by_cases hX : ∃ v ∈ R, v ∈ X
  · exact h1.trans (hR.loss_escape_root hr1 hX)
  · have hX : ∀ v ∈ R, v ∉ X := fun v hv hvX => hX ⟨v, hv, hvX⟩
    rcases le_total (value G univ ^ 2 / H * ∑ v ∈ X, h v) (value G univ ^ 2 - value G X ^ 2)
      with h2 | h2
    · have h3 := (hR.side_pure hX).trans
        (le_loss_sum hd hr hr0 (fun v => zero_le_one.trans (hR.one_le v)) X)
      have h4 : 0 ≤ ∑ v ∈ X, h v - bdOp G r (fun Y => ∑ v ∈ Y, h v) X :=
        nonneg_of_mul_nonneg_right ((mul_nonneg hκ (hR.weight_nonneg X)).trans h3) hS
      have h5 : escape G h H X = value G univ ^ 2 / H * ∑ v ∈ X, h v := min_eq_left h2
      have h6 := bdOp_mono (G := G) hr1 (f := escape G h H)
        (g := (value G univ ^ 2 / H) • fun Y => ∑ v ∈ Y, h v) (fun Y => min_le_left _ _) X
      rw [bdOp_smul] at h6
      simp only [Pi.smul_apply, smul_eq_mul] at h6
      rw [h5]
      have h7 : 0 ≤ value G univ ^ 2 / H := div_nonneg (sq_nonneg _) hR.top_pos.le
      nlinarith [mul_nonneg h7 h4]
    · have h5 : escape G h H X = value G univ ^ 2 - value G X ^ 2 := min_eq_right h2
      have h4 := bdOp_mono (G := G) hr1 (f := escape G h H)
        (g := fun Y => value G univ ^ 2 - value G Y ^ 2) (fun Y => min_le_right _ _) X
      rw [h5]
      linarith

/-- The potential loses at least 1 in each step. -/
theorem potential_step [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hκ : 0 < κ) (hD : 0 < D) {r : ℝ}
    (hr : 1 ≤ r) (hr0 : r ≤ r₀) {X : Finset V} (hX0 : X ≠ ∅) (hX1 : X ≠ univ) :
    1 ≤ Fintype.card V * (2 * r₀ / κ * (side h X - bdOp G r (side h) X) +
      (2 * r₀ / κ + 1) * r₀ * D ^ 3 / 2 * (escape G h H X - bdOp G r (escape G h H) X)) := by
  have hr1 : 0 < r := by linarith
  have h00 : 0 < r₀ := by linarith
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hS : 0 < ∑ w, fitR r X w := Finset.sum_pos (fun w _ => fitR_pos hr1 X w) univ_nonempty
  have hSr : ∑ w, fitR r X w ≤ r₀ * Fintype.card V := by
    rw [sum_fitR]
    have h1 : (#X : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ X
    nlinarith
  have hh0 : ∀ v, 0 ≤ h v := fun v => zero_le_one.trans (hR.one_le v)
  have hγ : 0 ≤ (2 * r₀ / κ + 1) * r₀ * D ^ 3 / 2 := by positivity
  have hβ : 0 ≤ 2 * r₀ / κ := by positivity
  have hE := hR.loss_escape_nonneg hd hκ.le hr hr0 X
  -- the two linear functions
  have q0 : ∀ Y : Finset V, 0 ≤ ∑ v ∈ Y, h v := hR.weight_nonneg
  have q1 : ∀ Y : Finset V, 0 ≤ ∑ v ∈ Yᶜ, h v := fun Y => hR.weight_nonneg Yᶜ
  have s0 : ∀ Y, side h Y ≤ Real.log (1 + ∑ v ∈ Y, h v) := fun Y => by
    have h1 := le_min (q0 Y) (q1 Y)
    have h2 := min_le_left (∑ v ∈ Y, h v) (∑ v ∈ Yᶜ, h v)
    exact Real.log_le_log (by linarith) (by linarith)
  have s1 : ∀ Y, side h Y ≤ Real.log (1 + ∑ v ∈ Yᶜ, h v) := fun Y => by
    have h1 := le_min (q0 Y) (q1 Y)
    have h2 := min_le_right (∑ v ∈ Y, h v) (∑ v ∈ Yᶜ, h v)
    exact Real.log_le_log (by linarith) (by linarith)
  have l0 := le_loss_sum hd hr hr0 hh0 X
  have l1 := le_loss_sum_compl hd hr hr0 hh0 X
  -- it is enough that the rate of loss is `r₀`, because the total fitness is at most `r₀ N`
  suffices key : r₀ ≤ (∑ w, fitR r X w) * (2 * r₀ / κ * (side h X - bdOp G r (side h) X) +
      (2 * r₀ / κ + 1) * r₀ * D ^ 3 / 2 * (escape G h H X - bdOp G r (escape G h H) X)) by
    have h1 := pos_of_mul_pos_right (h00.trans_le key) hS.le
    have h2 := key.trans (mul_le_mul_of_nonneg_right hSr h1.le)
    rw [mul_assoc] at h2
    exact le_of_mul_le_mul_left ((mul_one r₀).trans_le h2) h00
  rw [mul_add]
  -- a pure root
  have pure : κ / 2 ≤ (∑ w, fitR r X w) * (side h X - bdOp G r (side h) X) →
      r₀ ≤ (∑ w, fitR r X w) * (2 * r₀ / κ * (side h X - bdOp G r (side h) X)) +
        (∑ w, fitR r X w) * ((2 * r₀ / κ + 1) * r₀ * D ^ 3 / 2 *
          (escape G h H X - bdOp G r (escape G h H) X)) := by
    intro h1
    have h2 : r₀ ≤ (∑ w, fitR r X w) * (2 * r₀ / κ * (side h X - bdOp G r (side h) X)) := by
      calc r₀ = 2 * r₀ / κ * (κ / 2) := by field_simp
        _ ≤ 2 * r₀ / κ * ((∑ w, fitR r X w) * (side h X - bdOp G r (side h) X)) :=
            mul_le_mul_of_nonneg_left h1 hβ
        _ = _ := by ring
    linarith [mul_nonneg hS.le (mul_nonneg hγ hE)]
  by_cases h1 : ∃ v ∈ R, v ∈ X
  · by_cases h2 : ∃ v ∈ R, v ∉ X
    · -- a mixed root
      obtain ⟨u, hu, v, hv, huv, hDu, hDv⟩ := hR.edge X h1 h2
      have h3 := gain_value_edge hd hr (value G univ ^ 2) hu hv huv hDu hDv
      have h4 := h3.trans (mul_le_mul_of_nonneg_left (hR.loss_escape_root hr1 h1) hS.le)
      have h5 : -r₀ ≤ (∑ w, fitR r X w) * (side h X - bdOp G r (side h) X) := by
        rcases le_total (∑ v ∈ X, h v) (∑ v ∈ Xᶜ, h v) with h6 | h6
        · exact hR.loss_side_any hd h00.le hκ.le hr1 (Z := X) q0 s0
            (by unfold side; rw [min_eq_left h6]) rfl hS l0
        · exact hR.loss_side_any hd h00.le hκ.le hr1 (Z := Xᶜ) q1 s1
            (by unfold side; rw [min_eq_right h6]) rfl hS l1
      calc r₀ = 2 * r₀ / κ * -r₀ + (2 * r₀ / κ + 1) * r₀ * D ^ 3 / 2 * (2 * D⁻¹ ^ 3) := by
            field_simp
            ring
        _ ≤ 2 * r₀ / κ * ((∑ w, fitR r X w) * (side h X - bdOp G r (side h) X)) +
            (2 * r₀ / κ + 1) * r₀ * D ^ 3 / 2 * ((∑ w, fitR r X w) *
              (escape G h H X - bdOp G r (escape G h H) X)) :=
            add_le_add (mul_le_mul_of_nonneg_left h5 hβ) (mul_le_mul_of_nonneg_left h4 hγ)
        _ = _ := by ring
    · -- the root contains only mutants
      have h2 : ∀ v ∈ R, v ∈ X := fun v hv => by
        by_contra h3
        exact h2 ⟨v, hv, h3⟩
      have h3 : ∀ v ∈ R, v ∉ Xᶜ := fun v hv h4 => (Finset.mem_compl.1 h4) (h2 v hv)
      refine pure (hR.loss_side_pure hd hκ.le hr1 (Z := Xᶜ) q1 s1 ?_ rfl h3 ?_ hS l1)
      · unfold side
        rw [min_eq_right (hR.weight_le h3 h2)]
      · rw [← Finset.ne_empty_iff_nonempty]
        exact fun h4 => hX1 (Finset.compl_eq_empty_iff X |>.1 h4)
  · -- the root contains no mutant
    have h3 : ∀ v ∈ R, v ∉ X := fun v hv hvX => h1 ⟨v, hv, hvX⟩
    refine pure (hR.loss_side_pure hd hκ.le hr1 (Z := X) q0 s0 ?_ rfl h3
      (Finset.ne_empty_iff_nonempty.1 hX0) hS l0)
    unfold side
    rw [min_eq_left (hR.weight_le h3 fun v hv => Finset.mem_compl.2 (h3 v hv))]

/-- **The absorption time of a graph with a root**, for a uniform random start and every fitness
from 1 to `r₀`. -/
theorem absorptionTime_le (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (hκ : 0 < κ) (hD : 0 < D)
    {r : ℝ} (hr : 1 ≤ r) (hr0 : r ≤ r₀) :
    absorptionTime G r (uniformStart V) ≤ ENNReal.ofReal
      (2 * r₀ / κ * ∑ v, Real.log (1 + h v) + (2 * r₀ / κ + 1) * r₀ * D ^ 3 / 2 *
        (value G univ ^ 2 / H * ∑ v, h v)) := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have hr1 : 0 < r := by linarith
  have h00 : 0 < r₀ := by linarith
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set β : ℝ := 2 * r₀ / κ with hβ
  set γ : ℝ := (2 * r₀ / κ + 1) * r₀ * D ^ 3 / 2 with hγ
  have hβ0 : 0 ≤ β := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  set f : Finset V → ℝ := (Fintype.card V * β : ℝ) • side h + (Fintype.card V * γ : ℝ) •
    escape G h H with hf
  have hfX : ∀ X, f X = Fintype.card V * (β * side h X + γ * escape G h H X) := by
    intro X
    simp only [hf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : ∀ X, 0 ≤ f X := by
    intro X
    rw [hfX]
    exact mul_nonneg hN.le (add_nonneg (mul_nonneg hβ0 (side_nonneg hR.one_le X))
      (mul_nonneg hγ0 (escape_nonneg hR.one_le hR.top_pos X)))
  have h2 : ∀ X, X ≠ ∅ → X ≠ univ → bdOp G r f X + 1 ≤ f X := by
    intro X hX0 hX1
    have h3 := hR.potential_step hd hκ hD hr hr0 hX0 hX1
    rw [← hβ, ← hγ] at h3
    rw [hf, bdOp_add, bdOp_smul, bdOp_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  refine (Fixation.absorptionTime_le hG hV hr1 (uniformStart V) h1 h2).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mean_uniform, inv_mul_le_iff₀ hN]
  have h3 : ∀ v, f {v} ≤ Fintype.card V * (β * Real.log (1 + h v) +
      γ * (value G univ ^ 2 / H * h v)) := by
    intro v
    rw [hfX]
    have h4 : side h {v} ≤ Real.log (1 + h v) := by
      unfold side
      refine Real.log_le_log ?_ ?_
      · linarith [le_min (hR.weight_nonneg {v}) (hR.weight_nonneg ({v}ᶜ : Finset V))]
      · have h5 := min_le_left (∑ w ∈ ({v} : Finset V), h w) (∑ w ∈ ({v}ᶜ : Finset V), h w)
        rw [Finset.sum_singleton] at h5 ⊢
        linarith
    have h5 : escape G h H {v} ≤ value G univ ^ 2 / H * h v := by
      refine (min_le_left _ _).trans_eq ?_
      rw [Finset.sum_singleton]
    gcongr
  refine (Finset.sum_le_sum fun v _ => h3 v).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]

end Root

end potential

end Fixation

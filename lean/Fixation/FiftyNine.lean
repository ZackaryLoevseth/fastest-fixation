import Fixation.Compare
import Fixation.G59.Step
import Fixation.G59.PassHP
import Fixation.G59.PassHM
import Fixation.G59.PassTP
import Fixation.G59.PassUP
import Fixation.G59.Values
import Fixation.K59.Bounds

/-!
**The graph on 59 vertices is faster than the complete graph**, in all three means and for every
fitness from 1 to 1.01.
-/

set_option maxRecDepth 4000

open Finset MeasureTheory
open scoped ENNReal

namespace Fixation

-- The sum over all 2 ^ 59 states must never be evaluated.
attribute [local irreducible] mean

theorem bdOp_div {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r a : ℝ) (f : Finset V → ℝ) (X : Finset V) :
    bdOp G r (fun Y => f Y / a) X = bdOp G r f X / a := by
  have h : (fun Y => f Y / a) = a⁻¹ • f := by
    funext Y
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [h, bdOp_smul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-! ### The graph `G59` -/

namespace G59

/-- Lower bound for the fixation probability. -/
noncomputable def lo (y : ℝ) (X : Finset (Fin 59)) : ℝ :=
  onLayers (mix y (look hm0) (look hm1) (look hm2)) X / 2 ^ 31

/-- Upper bound for the fixation probability. -/
noncomputable def hi (y : ℝ) (X : Finset (Fin 59)) : ℝ :=
  onLayers (mix y (look hp0) (look hp1) (look hp2)) X / 2 ^ 31

/-- Upper bound for the mean of the time on the event of fixation. -/
noncomputable def tu (y : ℝ) (X : Finset (Fin 59)) : ℝ :=
  onLayers (mix y (look tp0) (look tp1) (look tp2)) X / 2 ^ 20

/-- Upper bound for the mean absorption time. -/
noncomputable def au (y : ℝ) (X : Finset (Fin 59)) : ℝ :=
  onLayers (mix' y (look up0) (look up1)) X / 2 ^ 20

variable {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1)
include hy hy1

theorem lo_step (X : Finset (Fin 59)) : lo y X ≤ bdOp G59 (1 + y / 100) (lo y) X := by
  have h := sub_step hm_ok hy hy1 X
  unfold lo
  rw [bdOp_div]
  gcongr

theorem hi_step {X : Finset (Fin 59)} (h : X ≠ ∅) (h' : X ≠ univ) :
    bdOp G59 (1 + y / 100) (hi y) X ≤ hi y X := by
  have h2 := super_step hp_ok hy hy1 h h'
  have h3 : onLayers (mix y zero5 zero5 zero5) X = 0 := by simp [onLayers, mix, zero5]
  rw [h3, Nat.cast_one, one_mul, one_mul, add_zero] at h2
  unfold hi
  rw [bdOp_div]
  gcongr

theorem tu_step {X : Finset (Fin 59)} (h : X ≠ ∅) (h' : X ≠ univ) :
    bdOp G59 (1 + y / 100) (tu y) X + hi y X ≤ tu y X := by
  have h2 := super_step tp_ok hy hy1 h h'
  unfold tu hi
  rw [bdOp_div]
  push_cast at h2
  rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith

theorem au_step {X : Finset (Fin 59)} (h : X ≠ ∅) (h' : X ≠ univ) :
    bdOp G59 (1 + y / 100) (au y) X + 1 ≤ au y X := by
  have h2 := super_step' up_ok hy hy1 h h'
  unfold au
  rw [bdOp_div]
  push_cast at h2
  rw [div_add_one (by norm_num), div_le_div_iff_of_pos_right (by norm_num)]
  linarith

omit hy hy1 in
theorem onLayers_empty (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : onLayers f ∅ = f 0 0 0 0 0 := rfl

omit hy hy1 in
theorem onLayers_univ (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : onLayers f univ = f 1 4 7 15 32 := by
  unfold onLayers
  rw [classes.size, classes.size, classes.size, classes.size, classes.size]
  rfl

omit hy hy1 in
theorem ends : (look hm0 0 0 0 0 0 = 0 ∧ look hm1 0 0 0 0 0 = 0 ∧ look hm2 0 0 0 0 0 = 0) ∧
    (look hm0 1 4 7 15 32 ≤ 2 ^ 31 ∧ look hm1 1 4 7 15 32 ≤ 2 ^ 31 ∧
      look hm2 1 4 7 15 32 ≤ 2 ^ 31) ∧
    2 ^ 31 ≤ look hp0 1 4 7 15 32 ∧ 2 ^ 31 ≤ look hp1 1 4 7 15 32 ∧
      2 ^ 31 ≤ look hp2 1 4 7 15 32 := by
  decide +kernel

omit hy hy1 in
theorem lo_empty : lo y ∅ = 0 := by
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := ends
  unfold lo
  rw [onLayers_empty, mix, h0, h1, h2]
  norm_num

theorem lo_univ : lo y univ ≤ 1 := by
  obtain ⟨-, ⟨h0, h1, h2⟩, -⟩ := ends
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have h3 : ((look hm0 1 4 7 15 32 : ℕ) : ℝ) ≤ 2 ^ 31 := by exact_mod_cast h0
  have h4 : ((look hm1 1 4 7 15 32 : ℕ) : ℝ) ≤ 2 ^ 31 := by exact_mod_cast h1
  have h5 : ((look hm2 1 4 7 15 32 : ℕ) : ℝ) ≤ 2 ^ 31 := by exact_mod_cast h2
  unfold lo
  rw [onLayers_univ, mix, div_le_one (by norm_num)]
  calc _ ≤ (1 - y) ^ 2 * 2 ^ 31 + 2 * y * (1 - y) * 2 ^ 31 + y ^ 2 * 2 ^ 31 := by gcongr
    _ = 2 ^ 31 := by ring

theorem hi_nonneg (X : Finset (Fin 59)) : 0 ≤ hi y X :=
  div_nonneg (mix_nonneg hy hy1 ..) (by norm_num)

theorem hi_univ : 1 ≤ hi y univ := by
  obtain ⟨-, -, h0, h1, h2⟩ := ends
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have h3 : (2 : ℝ) ^ 31 ≤ (look hp0 1 4 7 15 32 : ℕ) := by exact_mod_cast h0
  have h4 : (2 : ℝ) ^ 31 ≤ (look hp1 1 4 7 15 32 : ℕ) := by exact_mod_cast h1
  have h5 : (2 : ℝ) ^ 31 ≤ (look hp2 1 4 7 15 32 : ℕ) := by exact_mod_cast h2
  unfold hi
  rw [onLayers_univ, mix, one_le_div (by norm_num)]
  calc (2 : ℝ) ^ 31 = (1 - y) ^ 2 * 2 ^ 31 + 2 * y * (1 - y) * 2 ^ 31 + y ^ 2 * 2 ^ 31 := by ring
    _ ≤ _ := by gcongr

theorem tu_nonneg (X : Finset (Fin 59)) : 0 ≤ tu y X :=
  div_nonneg (mix_nonneg hy hy1 ..) (by norm_num)

theorem au_nonneg (X : Finset (Fin 59)) : 0 ≤ au y X :=
  div_nonneg (mix'_nonneg hy hy1 ..) (by norm_num)

/-- **The conditional fixation time on `G59` from above**, for any initial law. -/
theorem time_le (μ₀ : Measure (Finset (Fin 59))) [IsProbabilityMeasure μ₀]
    (h : 0 < mean μ₀ (lo y)) :
    fixationTime G59 (1 + y / 100) μ₀ ≤ ENNReal.ofReal (mean μ₀ (tu y) / mean μ₀ (lo y)) := by
  have hV : 2 ≤ Fintype.card (Fin 59) := by simp
  have hr : 0 < 1 + y / 100 := by positivity
  exact fixationTime_le (hlo := lo y) (hhi := hi y) (f := tu y) connected hV hr μ₀ lo_empty.le
    (lo_univ hy hy1)
    (fun X _ _ => lo_step hy hy1 X) (hi_nonneg hy hy1) (hi_univ hy hy1)
    (fun _ h h' => hi_step hy hy1 h h') (tu_nonneg hy hy1) (fun _ h h' => tu_step hy hy1 h h') h

/-- **The absorption time on `G59` from above**, for any initial law. -/
theorem absorption_le (μ₀ : Measure (Finset (Fin 59))) [IsProbabilityMeasure μ₀] :
    absorptionTime G59 (1 + y / 100) μ₀ ≤ ENNReal.ofReal (mean μ₀ (au y)) := by
  have hV : 2 ≤ Fintype.card (Fin 59) := by simp
  have hr : 0 < 1 + y / 100 := by positivity
  exact absorptionTime_le (f := au y) connected hV hr μ₀ (au_nonneg hy hy1)
    (fun _ h h' => au_step hy hy1 h h')

omit hy hy1

/-- The values of a function for a single mutant in each of the layers. -/
def single (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : Fin 5 → ℝ :=
  ![f 1 0 0 0 0, f 0 1 0 0 0, f 0 0 1 0 0, f 0 0 0 1 0, f 0 0 0 0 1]

theorem onLayers_single (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (v : Fin 59) :
    onLayers f {v} = single f (layer v) := by
  have h : ∀ j, cnt layer {v} j = if layer v = j then 1 else 0 := by
    intro j
    unfold cnt
    rw [Finset.filter_singleton]
    split_ifs <;> rfl
  unfold onLayers
  simp only [h]
  generalize layer v = j
  fin_cases j <;> rfl

theorem sum_single (g : Fin 5 → ℝ) :
    ∑ v, g (layer v) = g 0 + 4 * g 1 + 7 * g 2 + 15 * g 3 + 32 * g 4 := by
  rw [sum_class (ℓ := layer) univ g, Fin.sum_univ_five]
  simp only [classes.size]
  simp [sizes]

theorem sum_lo : ∑ v : Fin 59, lo y {v} =
    (2146870508 * (1 - y) ^ 2 + 4758841696 * y * (1 - y) + 2646610732 * y ^ 2) / 2 ^ 31 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hm_start
  unfold lo
  rw [← Finset.sum_div]
  simp_rw [onLayers_single]
  rw [sum_single]
  congr 1
  change mix y _ _ _ 1 0 0 0 0 + 4 * mix y _ _ _ 0 1 0 0 0 + 7 * mix y _ _ _ 0 0 1 0 0 +
    15 * mix y _ _ _ 0 0 0 1 0 + 32 * mix y _ _ _ 0 0 0 0 1 = _
  unfold mix
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  push_cast
  ring

theorem sum_tu : ∑ v : Fin 59, tu y {v} =
    (3417776882 * (1 - y) ^ 2 + 7567761002 * y * (1 - y) + 4196294289 * y ^ 2) / 2 ^ 20 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := tp_start
  unfold tu
  rw [← Finset.sum_div]
  simp_rw [onLayers_single]
  rw [sum_single]
  congr 1
  change mix y _ _ _ 1 0 0 0 0 + 4 * mix y _ _ _ 0 1 0 0 0 + 7 * mix y _ _ _ 0 0 1 0 0 +
    15 * mix y _ _ _ 0 0 0 1 0 + 32 * mix y _ _ _ 0 0 0 0 1 = _
  unfold mix
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  push_cast
  ring

theorem sum_au : ∑ v : Fin 59, au y {v} =
    (16529914760 * (1 - y) + 17298919177 * y) / 2 ^ 20 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := up_start
  unfold au
  rw [← Finset.sum_div]
  simp_rw [onLayers_single]
  rw [sum_single]
  congr 1
  change mix' y _ _ 1 0 0 0 0 + 4 * mix' y _ _ 0 1 0 0 0 + 7 * mix' y _ _ 0 0 1 0 0 +
    15 * mix' y _ _ 0 0 0 1 0 + 32 * mix' y _ _ 0 0 0 0 1 = _
  unfold mix'
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  push_cast
  ring

/-- Bounds for the conditional time from a vertex of layer `j`, in units of 1024 steps. -/
noncomputable def bound (y : ℝ) : Fin 5 → ℝ :=
  ![(294236 * (1 - y) + 291858 * y) / 100000, (302155 * (1 - y) + 300387 * y) / 100000,
    (313551 * (1 - y) + 311978 * y) / 100000, (329483 * (1 - y) + 328024 * y) / 100000,
    (335580 * (1 - y) + 333989 * y) / 100000]

theorem sum_bound : ∑ v : Fin 59, bound y (layer v) =
    (19378518 * (1 - y) + 19285260 * y) / 100000 := by
  rw [sum_single]
  simp [bound]
  ring

include hy hy1

theorem lo_pos (v : Fin 59) : 0 < lo y {v} := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hm_start
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  unfold lo
  rw [onLayers_single]
  refine div_pos ?_ (by norm_num)
  have h : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      0 < (1 - y) ^ 2 * (a : ℝ) + 2 * y * (1 - y) * b + y ^ 2 * c := by
    intro a b c ha hb hc
    have ha' : (0 : ℝ) < a := Nat.cast_pos.2 ha
    have hb' : (0 : ℝ) < b := Nat.cast_pos.2 hb
    have hc' : (0 : ℝ) < c := Nat.cast_pos.2 hc
    rcases hy.eq_or_lt with rfl | hy
    · simpa using ha'
    · positivity
  generalize layer v = j
  fin_cases j
  · exact h _ _ _ (by rw [h0]; norm_num) (by rw [h5]; norm_num) (by rw [h10]; norm_num)
  · exact h _ _ _ (by rw [h1]; norm_num) (by rw [h6]; norm_num) (by rw [h11]; norm_num)
  · exact h _ _ _ (by rw [h2]; norm_num) (by rw [h7]; norm_num) (by rw [h12]; norm_num)
  · exact h _ _ _ (by rw [h3]; norm_num) (by rw [h8]; norm_num) (by rw [h13]; norm_num)
  · exact h _ _ _ (by rw [h4]; norm_num) (by rw [h9]; norm_num) (by rw [h14]; norm_num)

/-- The conditional time from a single vertex. -/
theorem time_single_le (v : Fin 59) : fixationTime G59 (1 + y / 100) (Measure.dirac {v}) ≤
    ENNReal.ofReal (1024 * bound y (layer v)) := by
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have hyz : y + (1 - y) = 1 := by ring
  have hl := lo_pos hy hy1 v
  refine (time_le hy hy1 (Measure.dirac {v}) (by rwa [mean_dirac])).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mean_dirac, mean_dirac, div_le_iff₀ hl]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hm_start
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14⟩ := tp_start
  unfold tu lo
  rw [onLayers_single, onLayers_single]
  generalize layer v = j
  fin_cases j
  · change mix y _ _ _ 1 0 0 0 0 / _ ≤ 1024 * (_ / _) * (mix y _ _ _ 1 0 0 0 0 / _)
    unfold mix
    rw [h0, h5, h10, t0, t5, t10]
    push_cast
    linarith [site0_le hy hz hyz]
  · change mix y _ _ _ 0 1 0 0 0 / _ ≤ 1024 * (_ / _) * (mix y _ _ _ 0 1 0 0 0 / _)
    unfold mix
    rw [h1, h6, h11, t1, t6, t11]
    push_cast
    linarith [site1_le hy hz hyz]
  · change mix y _ _ _ 0 0 1 0 0 / _ ≤ 1024 * (_ / _) * (mix y _ _ _ 0 0 1 0 0 / _)
    unfold mix
    rw [h2, h7, h12, t2, t7, t12]
    push_cast
    linarith [site2_le hy hz hyz]
  · change mix y _ _ _ 0 0 0 1 0 / _ ≤ 1024 * (_ / _) * (mix y _ _ _ 0 0 0 1 0 / _)
    unfold mix
    rw [h3, h8, h13, t3, t8, t13]
    push_cast
    linarith [site3_le hy hz hyz]
  · change mix y _ _ _ 0 0 0 0 1 / _ ≤ 1024 * (_ / _) * (mix y _ _ _ 0 0 0 0 1 / _)
    unfold mix
    rw [h4, h9, h14, t4, t9, t14]
    push_cast
    linarith [site4_le hy hz hyz]

end G59

/-! ### The complete graph on 59 vertices -/

namespace K59

open Eval

/-- Lower bound for the fixation probability. -/
noncomputable def lo (y : ℝ) (X : Finset (Fin 59)) : ℝ :=
  onCard (mix y (nth km0) (nth km1) (nth km2) (nth km3)) X / 2 ^ 60

/-- Upper bound for the fixation probability. -/
noncomputable def hi (y : ℝ) (X : Finset (Fin 59)) : ℝ :=
  onCard (mix y (nth kp0) (nth kp1) (nth kp2) (nth kp3)) X / 2 ^ 60

/-- Lower bound for the mean of the time on the event of fixation. -/
noncomputable def tl (y : ℝ) (X : Finset (Fin 59)) : ℝ :=
  onCard (mix y (nth kt0) (nth kt1) (nth kt2) (nth kt3)) X / 2 ^ 50

/-- Lower bound for the mean absorption time. -/
noncomputable def al (y : ℝ) (X : Finset (Fin 59)) : ℝ :=
  onCard (mix y (nth ku0) (nth ku1) (nth ku2) (nth ku3)) X / 2 ^ 50

theorem ends : (nth km0 0 = 0 ∧ nth km1 0 = 0 ∧ nth km2 0 = 0 ∧ nth km3 0 = 0) ∧
    (nth km0 59 ≤ 2 ^ 60 ∧ nth km1 59 ≤ 2 ^ 60 ∧ nth km2 59 ≤ 2 ^ 60 ∧ nth km3 59 ≤ 2 ^ 60) ∧
    (2 ^ 60 ≤ nth kp0 59 ∧ 2 ^ 60 ≤ nth kp1 59 ∧ 2 ^ 60 ≤ nth kp2 59 ∧ 2 ^ 60 ≤ nth kp3 59) ∧
    (nth kt0 0 = 0 ∧ nth kt1 0 = 0 ∧ nth kt2 0 = 0 ∧ nth kt3 0 = 0) ∧
    (nth kt0 59 = 0 ∧ nth kt1 59 = 0 ∧ nth kt2 59 = 0 ∧ nth kt3 59 = 0) ∧
    (nth ku0 0 = 0 ∧ nth ku1 0 = 0 ∧ nth ku2 0 = 0 ∧ nth ku3 0 = 0) ∧
    (nth ku0 59 = 0 ∧ nth ku1 59 = 0 ∧ nth ku2 59 = 0 ∧ nth ku3 59 = 0) := by
  decide +kernel

theorem starts :
    (nth km0 1 = 19540823116664880 ∧ 0 < nth km1 1 ∧ 0 < nth km2 1 ∧ 0 < nth km3 1) ∧
    (nth kp0 1 = 19541632584273614 ∧ nth kp1 1 = 21430113853827998 ∧
      nth kp2 1 = 23490106379861066 ∧ nth kp3 1 = 25707560390046067) ∧
    (nth kt0 1 = 64193722102249279 ∧ nth kt1 1 = 70397082987949814 ∧
      nth kt2 1 = 77060435663908214 ∧ nth kt3 1 = 84042256103676906) ∧
    (nth ku0 1 = 303409572372733803 ∧ nth ku1 1 = 308925215275613646 ∧
      nth ku2 1 = 314384252114799209 ∧ nth ku3 1 = 319703649108756618) := by
  decide +kernel

attribute [local irreducible] nth

theorem onCard_empty (f : ℕ → ℝ) : onCard f ∅ = f 0 := rfl

theorem onCard_univ (f : ℕ → ℝ) : onCard f univ = f 59 := by
  unfold onCard
  rw [Finset.card_univ, Fintype.card_fin]

theorem onCard_single (f : ℕ → ℝ) (v : Fin 59) : onCard f {v} = f 1 := by
  unfold onCard
  rw [Finset.card_singleton]

theorem mix_zero (y : ℝ) {F0 F1 F2 F3 : ℕ → ℕ} {k : ℕ}
    (h : F0 k = 0 ∧ F1 k = 0 ∧ F2 k = 0 ∧ F3 k = 0) : mix y F0 F1 F2 F3 k = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [mix, h0, h1, h2, h3]
  norm_num

variable {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1)
include hy hy1

theorem lo_step {X : Finset (Fin 59)} (h : X ≠ ∅) (h' : X ≠ univ) :
    lo y X ≤ bdOp ⊤ (1 + y / 100) (lo y) X := by
  have h2 := lower_step km_ok hy hy1 h h'
  have h3 : onCard (mix y (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)) X = 0 := by
    simp [onCard, mix]
  rw [h3, Nat.cast_one, one_mul, one_mul, add_zero] at h2
  unfold lo
  rw [bdOp_div]
  gcongr

theorem hi_step (X : Finset (Fin 59)) : bdOp ⊤ (1 + y / 100) (hi y) X ≤ hi y X := by
  have h2 := upper_step kp_ok hy hy1 X
  unfold hi
  rw [bdOp_div]
  gcongr

theorem tl_step {X : Finset (Fin 59)} (h : X ≠ ∅) (h' : X ≠ univ) :
    tl y X ≤ bdOp ⊤ (1 + y / 100) (tl y) X + lo y X := by
  have h2 := lower_step kt_ok hy hy1 h h'
  unfold tl lo
  rw [bdOp_div]
  push_cast at h2
  rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith

theorem al_step {X : Finset (Fin 59)} (h : X ≠ ∅) (h' : X ≠ univ) :
    al y X ≤ bdOp ⊤ (1 + y / 100) (al y) X + 1 := by
  have h2 := lower_step ku_ok hy hy1 h h'
  have h3 : onCard (mix y (fun _ => 2 ^ 50) (fun _ => 2 ^ 50) (fun _ => 2 ^ 50)
      (fun _ => 2 ^ 50)) X = 2 ^ 50 := by
    simp only [onCard, mix]
    push_cast
    ring
  rw [h3, Nat.cast_one, one_mul, one_mul] at h2
  unfold al
  rw [bdOp_div, div_add_one (by norm_num), div_le_div_iff_of_pos_right (by norm_num)]
  exact h2

omit hy hy1 in
theorem lo_empty : lo y ∅ = 0 := by
  unfold lo
  rw [onCard_empty, mix_zero y ends.1, zero_div]

theorem lo_univ : lo y univ ≤ 1 := by
  obtain ⟨-, ⟨h0, h1, h2, h3⟩, -⟩ := ends
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have h4 : ((nth km0 59 : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h0
  have h5 : ((nth km1 59 : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h1
  have h6 : ((nth km2 59 : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h2
  have h7 : ((nth km3 59 : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h3
  unfold lo
  rw [onCard_univ, mix, div_le_one (by norm_num)]
  calc _ ≤ (1 - y) ^ 3 * 2 ^ 60 + 3 * y * (1 - y) ^ 2 * 2 ^ 60 + 3 * y ^ 2 * (1 - y) * 2 ^ 60 +
        y ^ 3 * 2 ^ 60 := by gcongr
    _ = 2 ^ 60 := by ring

theorem hi_nonneg (X : Finset (Fin 59)) : 0 ≤ hi y X :=
  div_nonneg (mix_nonneg hy hy1 ..) (by norm_num)

theorem hi_univ : 1 ≤ hi y univ := by
  obtain ⟨-, -, ⟨h0, h1, h2, h3⟩, -⟩ := ends
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have h4 : (2 : ℝ) ^ 60 ≤ (nth kp0 59 : ℕ) := by exact_mod_cast h0
  have h5 : (2 : ℝ) ^ 60 ≤ (nth kp1 59 : ℕ) := by exact_mod_cast h1
  have h6 : (2 : ℝ) ^ 60 ≤ (nth kp2 59 : ℕ) := by exact_mod_cast h2
  have h7 : (2 : ℝ) ^ 60 ≤ (nth kp3 59 : ℕ) := by exact_mod_cast h3
  unfold hi
  rw [onCard_univ, mix, one_le_div (by norm_num)]
  calc (2 : ℝ) ^ 60 = (1 - y) ^ 3 * 2 ^ 60 + 3 * y * (1 - y) ^ 2 * 2 ^ 60 +
        3 * y ^ 2 * (1 - y) * 2 ^ 60 + y ^ 3 * 2 ^ 60 := by ring
    _ ≤ _ := by gcongr

theorem lo_pos (v : Fin 59) : 0 < lo y {v} := by
  obtain ⟨⟨h0, h1, h2, h3⟩, -⟩ := starts
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have h1' : (0 : ℝ) < (nth km1 1 : ℕ) := Nat.cast_pos.2 h1
  have h2' : (0 : ℝ) < (nth km2 1 : ℕ) := Nat.cast_pos.2 h2
  have h3' : (0 : ℝ) < (nth km3 1 : ℕ) := Nat.cast_pos.2 h3
  unfold lo
  rw [onCard_single, mix, h0]
  refine div_pos ?_ (by norm_num)
  rcases hy.eq_or_lt with rfl | hy
  · norm_num
  · positivity

theorem hi_pos (v : Fin 59) : 0 < hi y {v} := by
  have h := fix_le (G := (⊤ : SimpleGraph (Fin 59))) (r := 1 + y / 100)
    (fun u => by simp) (by positivity) (hi_nonneg hy hy1) (hi_univ hy hy1)
    (fun X _ _ => hi_step hy hy1 X) {v}
  have h2 := le_fix (G := (⊤ : SimpleGraph (Fin 59))) (r := 1 + y / 100) connected (by simp)
    (by positivity) (lo_empty (y := y)).le (lo_univ hy hy1)
    (fun X h h' => lo_step hy hy1 h h') {v}
  exact (lo_pos hy hy1 v).trans_le (h2.trans h)

/-- **The conditional fixation time on `K₅₉` from below**, for any initial law. -/
theorem le_time (μ₀ : Measure (Finset (Fin 59))) [IsProbabilityMeasure μ₀]
    (h : 0 < mean μ₀ (lo y)) :
    ENNReal.ofReal (mean μ₀ (tl y) / mean μ₀ (hi y)) ≤ fixationTime ⊤ (1 + y / 100) μ₀ := by
  have hV : 2 ≤ Fintype.card (Fin 59) := by simp
  have hr : 0 < 1 + y / 100 := by positivity
  refine le_fixationTime (hlo := lo y) (hhi := hi y) (f := tl y) connected hV hr μ₀ lo_empty.le
    (lo_univ hy hy1) (fun _ h h' => lo_step hy hy1 h h') (hi_nonneg hy hy1) (hi_univ hy hy1)
    (fun X _ _ => hi_step hy hy1 X) ?_ ?_ (fun _ h h' => tl_step hy hy1 h h') ?_ ?_
  · unfold tl
    rw [onCard_empty, mix_zero y ends.2.2.2.1, zero_div]
  · unfold tl
    rw [onCard_univ, mix_zero y ends.2.2.2.2.1, zero_div]
  · exact h.trans_le (mean_mono (le_fix connected hV hr lo_empty.le (lo_univ hy hy1)
      (fun _ h h' => lo_step hy hy1 h h')))
  · exact mean_nonneg fun X => div_nonneg (mix_nonneg hy hy1 ..) (by norm_num)

/-- **The absorption time on `K₅₉` from below**, for any initial law. -/
theorem le_absorption (μ₀ : Measure (Finset (Fin 59))) [IsProbabilityMeasure μ₀] :
    ENNReal.ofReal (mean μ₀ (al y)) ≤ absorptionTime ⊤ (1 + y / 100) μ₀ := by
  have hV : 2 ≤ Fintype.card (Fin 59) := by simp
  have hr : 0 < 1 + y / 100 := by positivity
  refine le_absorptionTime (f := al y) connected hV hr μ₀ ?_ ?_ (fun _ h h' => al_step hy hy1 h h')
  · unfold al
    rw [onCard_empty, mix_zero y ends.2.2.2.2.2.1, zero_div]
  · unfold al
    rw [onCard_univ, mix_zero y ends.2.2.2.2.2.2, zero_div]

end K59

/-! ### The comparison -/

section compare

attribute [local irreducible] Eval.nth G59.look K59.lo K59.hi G59.lo

variable {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1)
include hy hy1

omit hy hy1 in
theorem mean_uniform_59 (f : Finset (Fin 59) → ℝ) :
    mean (uniformStart (Fin 59)) f = (∑ v, f {v}) / 59 := by
  rw [mean_uniform, Fintype.card_fin, div_eq_inv_mul]
  norm_num

omit hy hy1 in
theorem K59.mean_uniform_card (f : ℕ → ℝ) (a : ℝ) :
    mean (uniformStart (Fin 59)) (fun X => K59.onCard f X / a) = f 1 / a := by
  rw [mean_uniform_59]
  simp_rw [K59.onCard_single]
  simp

/-- The pooled conditional time, `E[T; fixation] / P(fixation)` for a uniform random start. -/
theorem pooled : fixationTime G59 (1 + y / 100) (uniformStart (Fin 59)) <
    fixationTime ⊤ (1 + y / 100) (uniformStart (Fin 59)) := by
  have : Nonempty (Fin 59) := ⟨0⟩
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have hyz : y + (1 - y) = 1 := by ring
  have hl : 0 < mean (uniformStart (Fin 59)) (G59.lo y) := by
    rw [mean_uniform_59]
    exact div_pos (Finset.sum_pos (fun v _ => G59.lo_pos hy hy1 v) univ_nonempty) (by norm_num)
  have hk : 0 < mean (uniformStart (Fin 59)) (K59.lo y) := by
    rw [mean_uniform_59]
    exact div_pos (Finset.sum_pos (fun v _ => K59.lo_pos hy hy1 v) univ_nonempty) (by norm_num)
  have hh : 0 < mean (uniformStart (Fin 59)) (K59.hi y) := by
    rw [mean_uniform_59]
    exact div_pos (Finset.sum_pos (fun v _ => K59.hi_pos hy hy1 v) univ_nonempty) (by norm_num)
  refine (G59.time_le hy hy1 _ hl).trans_lt (lt_of_lt_of_le ?_ (K59.le_time hy hy1 _ hk))
  have h : mean (uniformStart (Fin 59)) (G59.tu y) / mean (uniformStart (Fin 59)) (G59.lo y) <
      mean (uniformStart (Fin 59)) (K59.tl y) / mean (uniformStart (Fin 59)) (K59.hi y) := by
    rw [div_lt_div_iff₀ hl hh, mean_uniform_59 (G59.tu y), mean_uniform_59 (G59.lo y),
      G59.sum_tu, G59.sum_lo]
    unfold K59.tl K59.hi
    rw [K59.mean_uniform_card, K59.mean_uniform_card]
    obtain ⟨-, ⟨h0, h1, h2, h3⟩, ⟨h4, h5, h6, h7⟩, -⟩ := K59.starts
    unfold K59.mix
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    push_cast
    linarith [G59.pooled_lt hy hz hyz]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg (mean_nonneg (G59.tu_nonneg hy hy1))
    hl.le)).2 h

/-- The sum over all starting vertices of the conditional time from this vertex. -/
theorem sites : ∑ v, fixationTime G59 (1 + y / 100) (Measure.dirac {v}) <
    ∑ v, fixationTime (⊤ : SimpleGraph (Fin 59)) (1 + y / 100) (Measure.dirac {v}) := by
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have hyz : y + (1 - y) = 1 := by ring
  have hb : ∀ j, 0 ≤ G59.bound y j := by
    intro j
    unfold G59.bound
    fin_cases j
    · change 0 ≤ (294236 * (1 - y) + 291858 * y) / 100000
      positivity
    · change 0 ≤ (302155 * (1 - y) + 300387 * y) / 100000
      positivity
    · change 0 ≤ (313551 * (1 - y) + 311978 * y) / 100000
      positivity
    · change 0 ≤ (329483 * (1 - y) + 328024 * y) / 100000
      positivity
    · change 0 ≤ (335580 * (1 - y) + 333989 * y) / 100000
      positivity
  have h1 : ∑ v, fixationTime G59 (1 + y / 100) (Measure.dirac {v}) ≤
      ENNReal.ofReal (1024 * ((19378518 * (1 - y) + 19285260 * y) / 100000)) := by
    refine (Finset.sum_le_sum fun v _ => G59.time_single_le hy hy1 v).trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (by norm_num) (hb _),
      ← Finset.mul_sum, G59.sum_bound]
  set q : ℝ := K59.mix y (Eval.nth K59.kt0) (Eval.nth K59.kt1) (Eval.nth K59.kt2)
    (Eval.nth K59.kt3) 1 / 2 ^ 50 / (K59.mix y (Eval.nth K59.kp0) (Eval.nth K59.kp1)
      (Eval.nth K59.kp2) (Eval.nth K59.kp3) 1 / 2 ^ 60) with hq
  have hq0 : 0 ≤ q := div_nonneg (div_nonneg (K59.mix_nonneg hy hy1 ..) (by norm_num))
    (div_nonneg (K59.mix_nonneg hy hy1 ..) (by norm_num))
  have h2 : ENNReal.ofReal (59 * q) ≤
      ∑ v, fixationTime (⊤ : SimpleGraph (Fin 59)) (1 + y / 100) (Measure.dirac {v}) := by
    have h3 : ENNReal.ofReal (59 * q) = ∑ _v : Fin 59, ENNReal.ofReal q := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [h3]
    refine Finset.sum_le_sum fun v _ => ?_
    have h4 := K59.le_time hy hy1 (Measure.dirac {v})
      (by rw [mean_dirac]; exact K59.lo_pos hy hy1 v)
    rw [mean_dirac, mean_dirac] at h4
    unfold K59.tl K59.hi at h4
    rwa [K59.onCard_single, K59.onCard_single] at h4
  refine h1.trans_lt (lt_of_lt_of_le ?_ h2)
  have hh := K59.hi_pos hy hy1 (0 : Fin 59)
  unfold K59.hi at hh
  rw [K59.onCard_single] at hh
  have h5 : 1024 * ((19378518 * (1 - y) + 19285260 * y) / 100000) < 59 * q := by
    rw [hq, mul_comm (59 : ℝ), div_mul_eq_mul_div, lt_div_iff₀ hh]
    obtain ⟨-, ⟨h0, h1, h2, h3⟩, ⟨h4, h5, h6, h7⟩, -⟩ := K59.starts
    unfold K59.mix
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    push_cast
    linarith [G59.sites_lt hy hz hyz]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 h5

/-- The absorption time for a uniform random start. -/
theorem absorption : absorptionTime G59 (1 + y / 100) (uniformStart (Fin 59)) <
    absorptionTime ⊤ (1 + y / 100) (uniformStart (Fin 59)) := by
  have : Nonempty (Fin 59) := ⟨0⟩
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have hyz : y + (1 - y) = 1 := by ring
  refine (G59.absorption_le hy hy1 _).trans_lt (lt_of_lt_of_le ?_ (K59.le_absorption hy hy1 _))
  have h : mean (uniformStart (Fin 59)) (G59.au y) < mean (uniformStart (Fin 59)) (K59.al y) := by
    rw [mean_uniform_59 (G59.au y), G59.sum_au]
    unfold K59.al
    rw [K59.mean_uniform_card]
    obtain ⟨-, -, -, ⟨h4, h5, h6, h7⟩⟩ := K59.starts
    unfold K59.mix
    rw [h4, h5, h6, h7]
    push_cast
    linarith [G59.absorption_lt hy hz hyz]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mean_nonneg (G59.au_nonneg hy hy1))).2 h

end compare

/-- **A graph with 59 vertices that is faster than the complete graph.**  `G59` has layers of 1, 4,
7, 15 and 32 vertices; consecutive layers are completely joined and the layer of 32 vertices is a
clique.  For every fitness `r` from 1 to 1.01 three mean times are strictly smaller on `G59` than on
the complete graph with 59 vertices:
* the conditional fixation time for a uniform random start,
* the average over the starting vertices of the conditional fixation time from this vertex,
* the absorption time for a uniform random start. -/
theorem fifty_nine {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 1.01) : G59.Connected ∧
    fixationTime G59 r (uniformStart (Fin 59)) < fixationTime ⊤ r (uniformStart (Fin 59)) ∧
    (∑ v, fixationTime G59 r (Measure.dirac {v})) / 59 <
      (∑ v, fixationTime (⊤ : SimpleGraph (Fin 59)) r (Measure.dirac {v})) / 59 ∧
    absorptionTime G59 r (uniformStart (Fin 59)) < absorptionTime ⊤ r (uniformStart (Fin 59)) := by
  have hy : 0 ≤ 100 * (r - 1) := by linarith
  have hy1 : 100 * (r - 1) ≤ 1 := by linarith
  have e : 1 + 100 * (r - 1) / 100 = r := by ring
  have h3 := pooled hy hy1
  have h4 := sites hy hy1
  have h5 := absorption hy hy1
  rw [e] at h3 h4 h5
  exact ⟨G59.connected, h3, ENNReal.div_lt_div_right (by norm_num) (by norm_num) h4, h5⟩

end Fixation

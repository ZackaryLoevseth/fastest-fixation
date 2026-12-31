import Fixation.Layers
import Fixation.Evaluate
import Fixation.K59.Tables

/-!
The complete graph on 59 vertices: number tables that bound its fixation probability from both sides
and its two mean times from below, for every fitness from 1 to 1.01.
-/

open Finset

namespace Fixation.K59

open Eval

/-- All vertices form one class. -/
theorem classes : Classes (⊤ : SimpleGraph (Fin 59)) (fun _ => (0 : Fin 1)) (fun _ _ => true)
    (fun _ => 59) (fun _ => 58) where
  adj u v := by simp
  size := by decide
  deg u := by simp
  pos _ := by norm_num

theorem connected : (⊤ : SimpleGraph (Fin 59)).Connected := by
  have : Nonempty (Fin 59) := ⟨0⟩
  exact SimpleGraph.connected_top

theorem cnt_eq (X : Finset (Fin 59)) : cnt (fun _ => (0 : Fin 1)) X 0 = #X := by
  unfold cnt
  simp

theorem card_le (X : Finset (Fin 59)) : #X ≤ 59 := by
  simpa using Finset.card_le_univ X

/-- A real function of the number of mutants, as a function of the state. -/
def onCard (f : ℕ → ℝ) (X : Finset (Fin 59)) : ℝ := f #X

/-- The mean of a function after a step. -/
theorem step {r : ℝ} (hr : 0 < r) (f : ℕ → ℝ) (X : Finset (Fin 59)) {k : ℕ} (hk : #X = k) :
    58 * ((59 + (r - 1) * k) * (f k - bdOp ⊤ r (onCard f) X)) =
      (k * (59 - k) : ℕ) * ((r + 1) * f k - r * f (k + 1) - f (k - 1)) := by
  have h := classes.sub_bdOp hr (fun x : Fin 1 → ℕ => f (x 0)) X
  have e : (Fintype.card (Fin 59) : ℝ) = 59 := by simp
  have hl : k ≤ 59 := hk ▸ card_le X
  have e2 : bdOp ⊤ r (fun Y => f (cnt (fun _ => (0 : Fin 1)) Y 0)) X = bdOp ⊤ r (onCard f) X := by
    congr 1
    funext Y
    rw [cnt_eq]
    rfl
  rw [e, e2] at h
  simp only [Fin.sum_univ_one, inc, dec, Function.update_self, cnt_eq, hk, ↓reduceIte] at h
  rw [h]
  push_cast [Nat.cast_sub hl]
  ring

/-- `(1-y)³ F0 + 3 y (1-y)² F1 + 3 y² (1-y) F2 + y³ F3`. -/
noncomputable def mix (y : ℝ) (F0 F1 F2 F3 : ℕ → ℕ) (k : ℕ) : ℝ :=
  (1 - y) ^ 3 * F0 k + 3 * y * (1 - y) ^ 2 * F1 k + 3 * y ^ 2 * (1 - y) * F2 k + y ^ 3 * F3 k

theorem mix_nonneg {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (F0 F1 F2 F3 : ℕ → ℕ) (k : ℕ) :
    0 ≤ mix y F0 F1 F2 F3 k := by
  have h : 0 ≤ 1 - y := sub_nonneg.2 hy1
  unfold mix
  positivity

/-- What the kernel checks for a lower solution with source `(g0, g1, g2, g3)`. -/
def Lower (m : ℕ) (F0 F1 F2 F3 g0 g1 g2 g3 : ℕ → ℕ) (k : ℕ) : Prop :=
  k = 0 ∨ k = 59 ∨
  (m * (k * (59 - k)) * (2 * F0 k) ≤
    m * (k * (59 - k)) * (F0 (k + 1) + F0 (k - 1)) + 3422 * g0 k) ∧
  (300 * (m * (k * (59 - k)) * (2 * F1 k)) + m * (k * (59 - k)) * (201 * F0 k) ≤
    300 * (m * (k * (59 - k)) * (F1 (k + 1) + F1 (k - 1)) + 3422 * g1 k) +
      (m * (k * (59 - k)) * (101 * F0 (k + 1) + 100 * F0 (k - 1)) + 58 * (5900 + k) * g0 k)) ∧
  (300 * (m * (k * (59 - k)) * (2 * F2 k)) + 3 * (m * (k * (59 - k)) * (201 * F1 k)) ≤
    300 * (m * (k * (59 - k)) * (F2 (k + 1) + F2 (k - 1)) + 3422 * g2 k) +
      3 * (m * (k * (59 - k)) * (101 * F1 (k + 1) + 100 * F1 (k - 1)) + 58 * (5900 + k) * g1 k)) ∧
  (100 * (m * (k * (59 - k)) * (2 * F3 k)) + 3 * (m * (k * (59 - k)) * (201 * F2 k)) ≤
    100 * (m * (k * (59 - k)) * (F3 (k + 1) + F3 (k - 1)) + 3422 * g3 k) +
      3 * (m * (k * (59 - k)) * (101 * F2 (k + 1) + 100 * F2 (k - 1)) + 58 * (5900 + k) * g2 k)) ∧
  (m * (k * (59 - k)) * (201 * F3 k) ≤
    m * (k * (59 - k)) * (101 * F3 (k + 1) + 100 * F3 (k - 1)) + 58 * (5900 + k) * g3 k)

/-- What the kernel checks for an upper solution without source. -/
def Upper (F0 F1 F2 F3 : ℕ → ℕ) (k : ℕ) : Prop :=
  (k * (59 - k) * (F0 (k + 1) + F0 (k - 1)) ≤ k * (59 - k) * (2 * F0 k)) ∧
  (300 * (k * (59 - k) * (F1 (k + 1) + F1 (k - 1))) +
      k * (59 - k) * (101 * F0 (k + 1) + 100 * F0 (k - 1)) ≤
    300 * (k * (59 - k) * (2 * F1 k)) + k * (59 - k) * (201 * F0 k)) ∧
  (300 * (k * (59 - k) * (F2 (k + 1) + F2 (k - 1))) +
      3 * (k * (59 - k) * (101 * F1 (k + 1) + 100 * F1 (k - 1))) ≤
    300 * (k * (59 - k) * (2 * F2 k)) + 3 * (k * (59 - k) * (201 * F1 k))) ∧
  (100 * (k * (59 - k) * (F3 (k + 1) + F3 (k - 1))) +
      3 * (k * (59 - k) * (101 * F2 (k + 1) + 100 * F2 (k - 1))) ≤
    100 * (k * (59 - k) * (2 * F3 k)) + 3 * (k * (59 - k) * (201 * F2 k))) ∧
  (k * (59 - k) * (101 * F3 (k + 1) + 100 * F3 (k - 1)) ≤ k * (59 - k) * (201 * F3 k))

instance (m : ℕ) (F0 F1 F2 F3 g0 g1 g2 g3 : ℕ → ℕ) (k : ℕ) :
    Decidable (Lower m F0 F1 F2 F3 g0 g1 g2 g3 k) := by
  unfold Lower
  infer_instance

instance (F0 F1 F2 F3 : ℕ → ℕ) (k : ℕ) : Decidable (Upper F0 F1 F2 F3 k) := by
  unfold Upper
  infer_instance

theorem kp_ok : ∀ k < 60, Upper (nth kp0) (nth kp1) (nth kp2) (nth kp3) k := by decide +kernel

theorem km_ok : ∀ k < 60, Lower 1 (nth km0) (nth km1) (nth km2) (nth km3)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) k := by decide +kernel

theorem kt_ok : ∀ k < 60, Lower 1024 (nth kt0) (nth kt1) (nth kt2) (nth kt3)
    (nth km0) (nth km1) (nth km2) (nth km3) k := by decide +kernel

theorem ku_ok : ∀ k < 60, Lower 1 (nth ku0) (nth ku1) (nth ku2) (nth ku3)
    (fun _ => 2 ^ 50) (fun _ => 2 ^ 50) (fun _ => 2 ^ 50) (fun _ => 2 ^ 50) k := by decide +kernel

theorem card_ne {X : Finset (Fin 59)} (h : X ≠ ∅) (h' : X ≠ univ) : #X ≠ 0 ∧ #X ≠ 59 := by
  refine ⟨fun h2 => h (Finset.card_eq_zero.1 h2), fun h2 => h' ?_⟩
  rw [← Finset.card_eq_iff_eq_univ, h2]
  simp

/-- The mean of `mix` after a step. -/
theorem step_mix {y : ℝ} (hy : 0 ≤ y) (F0 F1 F2 F3 : ℕ → ℕ) (X : Finset (Fin 59)) :
    58 * ((5900 + y * #X) *
        (mix y F0 F1 F2 F3 #X - bdOp ⊤ (1 + y / 100) (onCard (mix y F0 F1 F2 F3)) X)) =
      (#X * (59 - #X) : ℕ) * ((200 + y) * mix y F0 F1 F2 F3 #X -
        (100 + y) * mix y F0 F1 F2 F3 (#X + 1) - 100 * mix y F0 F1 F2 F3 (#X - 1)) := by
  have h := step (r := 1 + y / 100) (by positivity) (mix y F0 F1 F2 F3) X rfl
  have e : ∀ w : ℝ, 58 * ((5900 + y * #X) * w) =
      100 * (58 * ((59 + (1 + y / 100 - 1) * #X) * w)) := fun w => by ring
  rw [e, h]
  ring

/-- **A table that passes `Lower` is a lower solution**, for every fitness from 1 to 1.01. -/
theorem lower_step {m : ℕ} {F0 F1 F2 F3 g0 g1 g2 g3 : ℕ → ℕ}
    (hp : ∀ k < 60, Lower m F0 F1 F2 F3 g0 g1 g2 g3 k)
    {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) {X : Finset (Fin 59)} (hX : X ≠ ∅) (hX' : X ≠ univ) :
    m * onCard (mix y F0 F1 F2 F3) X ≤
      m * bdOp ⊤ (1 + y / 100) (onCard (mix y F0 F1 F2 F3)) X + onCard (mix y g0 g1 g2 g3) X := by
  have h := hp #X (by have := card_le X; omega)
  obtain ⟨hs, hs'⟩ := card_ne hX hX'
  obtain ⟨i0, i1, i2, i3, i4⟩ := (h.resolve_left hs).resolve_left hs'
  have key := step_mix hy F0 F1 F2 F3 X
  unfold onCard at *
  generalize #X = k at *
  generalize k * (59 - k) = q at *
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have j0 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i0
  have j1 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i1
  have j2 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i2
  have j3 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i3
  have j4 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i4
  push_cast at j0 j1 j2 j3 j4
  have hpos : (0 : ℝ) < 58 * (5900 + y * k) := by positivity
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_right ?_ hpos
  have e : ∀ B : ℝ, 58 * (5900 + y * k) * (m * B + mix y g0 g1 g2 g3 k - m * mix y F0 F1 F2 F3 k) =
      58 * (5900 + y * k) * mix y g0 g1 g2 g3 k -
        m * (58 * ((5900 + y * k) * (mix y F0 F1 F2 F3 k - B))) := fun B => by ring
  rw [e, key]
  have k0 := mul_nonneg (pow_nonneg hz 4) (sub_nonneg.2 j0)
  have k1 := mul_nonneg (mul_nonneg hy (pow_nonneg hz 3)) (sub_nonneg.2 j1)
  have k2 := mul_nonneg (mul_nonneg (pow_nonneg hy 2) (pow_nonneg hz 2)) (sub_nonneg.2 j2)
  have k3 := mul_nonneg (mul_nonneg (pow_nonneg hy 3) hz) (sub_nonneg.2 j3)
  have k4 := mul_nonneg (pow_nonneg hy 4) (sub_nonneg.2 j4)
  unfold mix
  linear_combination 100 * k0 + k1 + k2 + k3 + k4

/-- **A table that passes `Upper` is an upper solution** without a source. -/
theorem upper_step {F0 F1 F2 F3 : ℕ → ℕ} (hp : ∀ k < 60, Upper F0 F1 F2 F3 k)
    {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (X : Finset (Fin 59)) :
    bdOp ⊤ (1 + y / 100) (onCard (mix y F0 F1 F2 F3)) X ≤ onCard (mix y F0 F1 F2 F3) X := by
  obtain ⟨i0, i1, i2, i3, i4⟩ := hp #X (by have := card_le X; omega)
  have key := step_mix hy F0 F1 F2 F3 X
  unfold onCard at *
  generalize #X = k at *
  generalize k * (59 - k) = q at *
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have j0 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i0
  have j1 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i1
  have j2 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i2
  have j3 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i3
  have j4 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i4
  push_cast at j0 j1 j2 j3 j4
  have hpos : (0 : ℝ) < 58 * (5900 + y * k) := by positivity
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_right ?_ hpos
  have e : ∀ B : ℝ, 58 * (5900 + y * k) * (mix y F0 F1 F2 F3 k - B) =
      58 * ((5900 + y * k) * (mix y F0 F1 F2 F3 k - B)) := fun B => by ring
  rw [e, key]
  have k0 := mul_nonneg (pow_nonneg hz 4) (sub_nonneg.2 j0)
  have k1 := mul_nonneg (mul_nonneg hy (pow_nonneg hz 3)) (sub_nonneg.2 j1)
  have k2 := mul_nonneg (mul_nonneg (pow_nonneg hy 2) (pow_nonneg hz 2)) (sub_nonneg.2 j2)
  have k3 := mul_nonneg (mul_nonneg (pow_nonneg hy 3) hz) (sub_nonneg.2 j3)
  have k4 := mul_nonneg (pow_nonneg hy 4) (sub_nonneg.2 j4)
  unfold mix
  linear_combination 100 * k0 + k1 + k2 + k3 + k4

end Fixation.K59

import Fixation.Layers
import Fixation.G59.Check

/-!
The graph `G59` on 59 vertices, and what the check of a number table means for the process on it.
-/

open Finset

namespace Fixation

/-! ### The graph -/

/-- The layer of a vertex.  The layers have 1, 4, 7, 15 and 32 vertices. -/
def G59.layer (v : Fin 59) : Fin 5 :=
  if v.val < 1 then 0 else if v.val < 5 then 1 else if v.val < 12 then 2
  else if v.val < 27 then 3 else 4

/-- Which layers are joined: consecutive ones, and the last one with itself. -/
def G59.joined (i j : Fin 5) : Bool :=
  i.val + 1 == j.val || j.val + 1 == i.val || (i.val == 4 && j.val == 4)

theorem G59.joined_comm (i j : Fin 5) : G59.joined i j = G59.joined j i := by
  revert i j
  decide

/-- **The graph on 59 vertices**: layers of 1, 4, 7, 15 and 32 vertices, consecutive layers are
completely joined, the layer of 32 vertices is a clique, and there are no other edges. -/
def G59 : SimpleGraph (Fin 59) where
  Adj u v := u ≠ v ∧ G59.joined (G59.layer u) (G59.layer v) = true
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [G59.joined_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace G59

instance : DecidableRel G59.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ joined (layer u) (layer v) = true))

/-- The numbers of vertices in the layers. -/
def sizes : Fin 5 → ℕ := ![1, 4, 7, 15, 32]

/-- The degrees of the vertices in the layers. -/
def degs : Fin 5 → ℕ := ![4, 8, 19, 39, 46]

theorem classes : Classes G59 layer joined sizes degs where
  adj u v := by
    rw [joined_comm]
    exact Iff.rfl
  size := by decide +kernel
  deg := by decide +kernel
  pos := by decide

theorem connected : G59.Connected := by
  have h1 : ∀ v : Fin 59, v = 0 ∨
      G59.Adj (if v.val < 5 then 0 else if v.val < 12 then 1 else if v.val < 27 then 5
        else 12) v := by
    decide +kernel
  have h2 : ∀ v : Fin 59, v.val < 5 → G59.Reachable 0 v := by
    intro v hv
    rcases h1 v with rfl | h
    · exact SimpleGraph.Reachable.refl _
    · rw [ite_eq_left hv] at h
      exact h.reachable
  have h3 : ∀ v : Fin 59, v.val < 12 → G59.Reachable 0 v := by
    intro v hv
    by_cases h5 : v.val < 5
    · exact h2 v h5
    · rcases h1 v with rfl | h
      · exact SimpleGraph.Reachable.refl _
      · rw [ite_eq_right h5, ite_eq_left hv] at h
        exact (h2 1 (by decide)).trans h.reachable
  have h4 : ∀ v : Fin 59, v.val < 27 → G59.Reachable 0 v := by
    intro v hv
    by_cases h5 : v.val < 12
    · exact h3 v h5
    · rcases h1 v with rfl | h
      · exact SimpleGraph.Reachable.refl _
      · rw [ite_eq_right (by omega), ite_eq_right h5, ite_eq_left hv] at h
        exact (h3 5 (by decide)).trans h.reachable
  have h5 : ∀ v : Fin 59, G59.Reachable 0 v := by
    intro v
    by_cases h5 : v.val < 27
    · exact h4 v h5
    · rcases h1 v with rfl | h
      · exact SimpleGraph.Reachable.refl _
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h5] at h
        exact (h4 12 (by decide)).trans h.reachable
  have : Nonempty (Fin 59) := ⟨0⟩
  exact SimpleGraph.Connected.mk fun u v => (h5 u).symm.trans (h5 v)

/-! ### One step, in terms of the numbers of mutants in the layers -/

/-- A real function of the numbers of mutants in the layers, as a function of the state. -/
def onLayers (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (X : Finset (Fin 59)) : ℝ :=
  f (cnt layer X 0) (cnt layer X 1) (cnt layer X 2) (cnt layer X 3) (cnt layer X 4)

theorem cnt_bounds (X : Finset (Fin 59)) : cnt layer X 0 ≤ 1 ∧ cnt layer X 1 ≤ 4 ∧
    cnt layer X 2 ≤ 7 ∧ cnt layer X 3 ≤ 15 ∧ cnt layer X 4 ≤ 32 := by
  have h := fun j => (cnt_le (ℓ := layer) X j).trans (classes.size j).le
  exact ⟨h 0, h 1, h 2, h 3, h 4⟩

/-- The mean of a function after a step, with whole-number rates. -/
theorem step {r : ℝ} (hr : 0 < r) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (X : Finset (Fin 59))
    {x0 x1 x2 x3 x4 : ℕ} (h0 : cnt layer X 0 = x0) (h1 : cnt layer X 1 = x1)
    (h2 : cnt layer X 2 = x2) (h3 : cnt layer X 3 = x3) (h4 : cnt layer X 4 = x4) :
    136344 * ((59 + (r - 1) * #X) * (f x0 x1 x2 x3 x4 - bdOp G59 r (onLayers f) X)) =
      (r * UU x0 x1 x2 x3 x4 + DD x0 x1 x2 x3 x4) * f x0 x1 x2 x3 x4 -
      r * (U0 x0 x1 x2 x3 x4 * f (x0 + 1) x1 x2 x3 x4 + U1 x0 x1 x2 x3 x4 * f x0 (x1 + 1) x2 x3 x4 +
        U2 x0 x1 x2 x3 x4 * f x0 x1 (x2 + 1) x3 x4 + U3 x0 x1 x2 x3 x4 * f x0 x1 x2 (x3 + 1) x4 +
        U4 x0 x1 x2 x3 x4 * f x0 x1 x2 x3 (x4 + 1)) -
      (D0 x0 x1 x2 x3 x4 * f (x0 - 1) x1 x2 x3 x4 + D1 x0 x1 x2 x3 x4 * f x0 (x1 - 1) x2 x3 x4 +
        D2 x0 x1 x2 x3 x4 * f x0 x1 (x2 - 1) x3 x4 + D3 x0 x1 x2 x3 x4 * f x0 x1 x2 (x3 - 1) x4 +
        D4 x0 x1 x2 x3 x4 * f x0 x1 x2 x3 (x4 - 1)) := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := cnt_bounds X
  rw [h0] at b0; rw [h1] at b1; rw [h2] at b2; rw [h3] at b3; rw [h4] at b4
  have h := classes.sub_bdOp hr (fun x : Fin 5 → ℕ => f (x 0) (x 1) (x 2) (x 3) (x 4)) X
  have e : (Fintype.card (Fin 59) : ℝ) = 59 := by simp
  rw [e] at h
  change (59 + (r - 1) * (#X : ℝ)) * (f (cnt layer X 0) (cnt layer X 1) (cnt layer X 2)
    (cnt layer X 3) (cnt layer X 4) - bdOp G59 r (onLayers f) X) = _ at h
  simp only [Fin.sum_univ_five, inc, dec, Function.update_apply, h0, h1, h2, h3, h4,
    show joined 0 0 = false from rfl, show joined 0 1 = true from rfl,
    show joined 0 2 = false from rfl, show joined 0 3 = false from rfl,
    show joined 0 4 = false from rfl,
    show joined 1 0 = true from rfl, show joined 1 1 = false from rfl,
    show joined 1 2 = true from rfl, show joined 1 3 = false from rfl,
    show joined 1 4 = false from rfl,
    show joined 2 0 = false from rfl, show joined 2 1 = true from rfl,
    show joined 2 2 = false from rfl, show joined 2 3 = true from rfl,
    show joined 2 4 = false from rfl,
    show joined 3 0 = false from rfl, show joined 3 1 = false from rfl,
    show joined 3 2 = true from rfl, show joined 3 3 = false from rfl,
    show joined 3 4 = true from rfl,
    show joined 4 0 = false from rfl, show joined 4 1 = false from rfl,
    show joined 4 2 = false from rfl, show joined 4 3 = true from rfl,
    show joined 4 4 = true from rfl,
    show sizes 0 = 1 from rfl, show sizes 1 = 4 from rfl, show sizes 2 = 7 from rfl,
    show sizes 3 = 15 from rfl, show sizes 4 = 32 from rfl,
    show degs 0 = 4 from rfl, show degs 1 = 8 from rfl, show degs 2 = 19 from rfl,
    show degs 3 = 39 from rfl, show degs 4 = 46 from rfl,
    Fin.reduceEq, ↓reduceIte, Bool.false_eq_true] at h
  rw [h]
  simp only [UU, DD, U0, U1, U2, U3, U4, D0, D1, D2, D3, D4, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  push_cast [Nat.cast_sub b0, Nat.cast_sub b1, Nat.cast_sub b2, Nat.cast_sub b3, Nat.cast_sub b4]
  ring

/-! ### Functions that depend on the fitness

The fitness is `1 + y / 100` with `0 ≤ y ≤ 1`.  Upper and lower solutions are polynomials in `y`,
given by their values in Bernstein form. -/

/-- `(1-y)² F0 + 2 y (1-y) F1 + y² F2`. -/
noncomputable def mix (y : ℝ) (F0 F1 F2 : Fun5) (x0 x1 x2 x3 x4 : ℕ) : ℝ :=
  (1 - y) ^ 2 * F0 x0 x1 x2 x3 x4 + 2 * y * (1 - y) * F1 x0 x1 x2 x3 x4 +
    y ^ 2 * F2 x0 x1 x2 x3 x4

/-- `(1-y) F0 + y F1`. -/
noncomputable def mix' (y : ℝ) (F0 F1 : Fun5) (x0 x1 x2 x3 x4 : ℕ) : ℝ :=
  (1 - y) * F0 x0 x1 x2 x3 x4 + y * F1 x0 x1 x2 x3 x4

theorem mix_nonneg {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (F0 F1 F2 : Fun5) (x0 x1 x2 x3 x4 : ℕ) :
    0 ≤ mix y F0 F1 F2 x0 x1 x2 x3 x4 := by
  have h : 0 ≤ 1 - y := sub_nonneg.2 hy1
  unfold mix
  positivity

theorem mix'_nonneg {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (F0 F1 : Fun5) (x0 x1 x2 x3 x4 : ℕ) :
    0 ≤ mix' y F0 F1 x0 x1 x2 x3 x4 := by
  have h : 0 ≤ 1 - y := sub_nonneg.2 hy1
  unfold mix'
  positivity

/-- The mean of `mix` after a step. -/
theorem step_mix {y : ℝ} (hy : 0 ≤ y) (F0 F1 F2 : Fun5) (X : Finset (Fin 59))
    {x0 x1 x2 x3 x4 : ℕ} (h0 : cnt layer X 0 = x0) (h1 : cnt layer X 1 = x1)
    (h2 : cnt layer X 2 = x2) (h3 : cnt layer X 3 = x3) (h4 : cnt layer X 4 = x4) :
    136344 * ((5900 + y * #X) *
        (mix y F0 F1 F2 x0 x1 x2 x3 x4 - bdOp G59 (1 + y / 100) (onLayers (mix y F0 F1 F2)) X)) =
      ((100 + y) * UU x0 x1 x2 x3 x4 + 100 * DD x0 x1 x2 x3 x4) * mix y F0 F1 F2 x0 x1 x2 x3 x4 -
      (100 + y) * mix y (AA F0) (AA F1) (AA F2) x0 x1 x2 x3 x4 -
      100 * mix y (BB F0) (BB F1) (BB F2) x0 x1 x2 x3 x4 := by
  have h := step (r := 1 + y / 100) (by positivity) (mix y F0 F1 F2) X h0 h1 h2 h3 h4
  have e : ∀ w : ℝ, 136344 * ((5900 + y * #X) * w) =
      100 * (136344 * ((59 + (1 + y / 100 - 1) * #X) * w)) := fun w => by ring
  rw [e, h]
  simp only [mix, AA, BB, above, below, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  push_cast
  ring

/-- The mean of `mix'` after a step. -/
theorem step_mix' {y : ℝ} (hy : 0 ≤ y) (F0 F1 : Fun5) (X : Finset (Fin 59))
    {x0 x1 x2 x3 x4 : ℕ} (h0 : cnt layer X 0 = x0) (h1 : cnt layer X 1 = x1)
    (h2 : cnt layer X 2 = x2) (h3 : cnt layer X 3 = x3) (h4 : cnt layer X 4 = x4) :
    136344 * ((5900 + y * #X) *
        (mix' y F0 F1 x0 x1 x2 x3 x4 - bdOp G59 (1 + y / 100) (onLayers (mix' y F0 F1)) X)) =
      ((100 + y) * UU x0 x1 x2 x3 x4 + 100 * DD x0 x1 x2 x3 x4) * mix' y F0 F1 x0 x1 x2 x3 x4 -
      (100 + y) * mix' y (AA F0) (AA F1) x0 x1 x2 x3 x4 -
      100 * mix' y (BB F0) (BB F1) x0 x1 x2 x3 x4 := by
  have h := step (r := 1 + y / 100) (by positivity) (mix' y F0 F1) X h0 h1 h2 h3 h4
  have e : ∀ w : ℝ, 136344 * ((5900 + y * #X) * w) =
      100 * (136344 * ((59 + (1 + y / 100 - 1) * #X) * w)) := fun w => by ring
  rw [e, h]
  simp only [mix', AA, BB, above, below, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  push_cast
  ring

/-- The number of mutants, as the sum over the layers. -/
theorem card_eq (X : Finset (Fin 59)) : cnt layer X 0 + cnt layer X 1 + cnt layer X 2 +
    cnt layer X 3 + cnt layer X 4 = #X := by
  rw [← sum_cnt (ℓ := layer) X, Fin.sum_univ_five]

theorem card_ne {X : Finset (Fin 59)} (h : X ≠ ∅) (h' : X ≠ univ) : #X ≠ 0 ∧ #X ≠ 59 := by
  refine ⟨fun h2 => h (Finset.card_eq_zero.1 h2), fun h2 => h' ?_⟩
  rw [← Finset.card_eq_iff_eq_univ, h2]
  simp

/-- From a check at all states to one state of the process. -/
theorem at_state {p : ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hp : ∀ x0 < 2, ∀ x1 < 5, allFrom x0 x1 p = true) (X : Finset (Fin 59)) :
    p (cnt layer X 0) (cnt layer X 1) (cnt layer X 2) (cnt layer X 3) (cnt layer X 4) = true := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := cnt_bounds X
  exact allFrom_iff.1 (hp _ (by omega) _ (by omega)) _ (by omega) _ (by omega) _ (by omega)

/-- **A table that passes `superAt` is an upper solution**, for every fitness from 1 to 1.01: in a
step from `X` it loses at least the source on average. -/
theorem super_step {m : ℕ} {F0 F1 F2 g0 g1 g2 : Fun5}
    (hp : ∀ x0 < 2, ∀ x1 < 5, allFrom x0 x1 (superAt m F0 F1 F2 g0 g1 g2) = true)
    {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) {X : Finset (Fin 59)} (hX : X ≠ ∅) (hX' : X ≠ univ) :
    m * bdOp G59 (1 + y / 100) (onLayers (mix y F0 F1 F2)) X + onLayers (mix y g0 g1 g2) X ≤
      m * onLayers (mix y F0 F1 F2) X := by
  have h := superAt_iff.1 (at_state hp X)
  have hc := card_eq X
  obtain ⟨hs, hs'⟩ := card_ne hX hX'
  rw [hc] at h
  obtain ⟨i0, i1, i2, i3⟩ := (h.resolve_left hs).resolve_left hs'
  have key := step_mix hy F0 F1 F2 X rfl rfl rfl rfl rfl
  unfold onLayers at *
  generalize cnt layer X 0 = x0 at *
  generalize cnt layer X 1 = x1 at *
  generalize cnt layer X 2 = x2 at *
  generalize cnt layer X 3 = x3 at *
  generalize cnt layer X 4 = x4 at *
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have hs0 : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
  have j0 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i0
  have j1 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i1
  have j2 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i2
  have j3 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i3
  push_cast at j0 j1 j2 j3
  have hpos : (0 : ℝ) < 136344 * (5900 + y * #X) := by positivity
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_right ?_ hpos
  have e : ∀ B : ℝ, 136344 * (5900 + y * #X) * (m * mix y F0 F1 F2 x0 x1 x2 x3 x4 -
      (m * B + mix y g0 g1 g2 x0 x1 x2 x3 x4)) =
      m * (136344 * ((5900 + y * #X) * (mix y F0 F1 F2 x0 x1 x2 x3 x4 - B))) -
        136344 * (5900 + y * #X) * mix y g0 g1 g2 x0 x1 x2 x3 x4 := fun B => by ring
  rw [e, key]
  have k0 := mul_nonneg (pow_nonneg hz 3) (sub_nonneg.2 j0)
  have k1 := mul_nonneg (mul_nonneg hy (pow_nonneg hz 2)) (sub_nonneg.2 j1)
  have k2 := mul_nonneg (mul_nonneg (pow_nonneg hy 2) hz) (sub_nonneg.2 j2)
  have k3 := mul_nonneg (pow_nonneg hy 3) (sub_nonneg.2 j3)
  unfold mix
  linear_combination 100 * k0 + k1 + k2 + k3

/-- **A table that passes `subAt` is a lower solution** without a source. -/
theorem sub_step {F0 F1 F2 : Fun5}
    (hp : ∀ x0 < 2, ∀ x1 < 5, allFrom x0 x1 (subAt F0 F1 F2) = true)
    {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (X : Finset (Fin 59)) :
    onLayers (mix y F0 F1 F2) X ≤ bdOp G59 (1 + y / 100) (onLayers (mix y F0 F1 F2)) X := by
  obtain ⟨i0, i1, i2, i3⟩ := subAt_iff.1 (at_state hp X)
  have key := step_mix hy F0 F1 F2 X rfl rfl rfl rfl rfl
  unfold onLayers at *
  generalize cnt layer X 0 = x0 at *
  generalize cnt layer X 1 = x1 at *
  generalize cnt layer X 2 = x2 at *
  generalize cnt layer X 3 = x3 at *
  generalize cnt layer X 4 = x4 at *
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have hs0 : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
  have j0 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i0
  have j1 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i1
  have j2 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i2
  have j3 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i3
  push_cast at j0 j1 j2 j3
  have hpos : (0 : ℝ) < 136344 * (5900 + y * #X) := by positivity
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_right ?_ hpos
  have e : ∀ B : ℝ, 136344 * (5900 + y * #X) * (B - mix y F0 F1 F2 x0 x1 x2 x3 x4) =
      -(136344 * ((5900 + y * #X) * (mix y F0 F1 F2 x0 x1 x2 x3 x4 - B))) := fun B => by ring
  rw [e, key]
  have k0 := mul_nonneg (pow_nonneg hz 3) (sub_nonneg.2 j0)
  have k1 := mul_nonneg (mul_nonneg hy (pow_nonneg hz 2)) (sub_nonneg.2 j1)
  have k2 := mul_nonneg (mul_nonneg (pow_nonneg hy 2) hz) (sub_nonneg.2 j2)
  have k3 := mul_nonneg (pow_nonneg hy 3) (sub_nonneg.2 j3)
  unfold mix
  linear_combination 100 * k0 + k1 + k2 + k3

/-- **A table that passes `superAt'` is an upper solution** for the constant source `g`. -/
theorem super_step' {g : ℕ} {F0 F1 : Fun5}
    (hp : ∀ x0 < 2, ∀ x1 < 5, allFrom x0 x1 (superAt' g F0 F1) = true)
    {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) {X : Finset (Fin 59)} (hX : X ≠ ∅) (hX' : X ≠ univ) :
    bdOp G59 (1 + y / 100) (onLayers (mix' y F0 F1)) X + g ≤ onLayers (mix' y F0 F1) X := by
  have h := superAt'_iff.1 (at_state hp X)
  have hc := card_eq X
  obtain ⟨hs, hs'⟩ := card_ne hX hX'
  rw [hc] at h
  obtain ⟨i0, i1, i2⟩ := (h.resolve_left hs).resolve_left hs'
  have key := step_mix' hy F0 F1 X rfl rfl rfl rfl rfl
  unfold onLayers at *
  generalize cnt layer X 0 = x0 at *
  generalize cnt layer X 1 = x1 at *
  generalize cnt layer X 2 = x2 at *
  generalize cnt layer X 3 = x3 at *
  generalize cnt layer X 4 = x4 at *
  have hz : 0 ≤ 1 - y := sub_nonneg.2 hy1
  have hs0 : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
  have j0 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i0
  have j1 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i1
  have j2 : (_ : ℝ) ≤ _ := Nat.cast_le.2 i2
  push_cast at j0 j1 j2
  have hpos : (0 : ℝ) < 136344 * (5900 + y * #X) := by positivity
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_right ?_ hpos
  have e : ∀ B : ℝ, 136344 * (5900 + y * #X) * (mix' y F0 F1 x0 x1 x2 x3 x4 - (B + g)) =
      136344 * ((5900 + y * #X) * (mix' y F0 F1 x0 x1 x2 x3 x4 - B)) -
        136344 * (5900 + y * #X) * g := fun B => by ring
  rw [e, key]
  have k0 := mul_nonneg (pow_nonneg hz 2) (sub_nonneg.2 j0)
  have k1 := mul_nonneg (mul_nonneg hy hz) (sub_nonneg.2 j1)
  have k2 := mul_nonneg (pow_nonneg hy 2) (sub_nonneg.2 j2)
  unfold mix'
  linear_combination 100 * k0 + k1 + k2

end G59

end Fixation

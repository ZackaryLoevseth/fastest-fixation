import Mathlib

/-!
Random maps.  At each step one map `m e : V → V` is drawn with probability `p e`, independently of
the past.  Sets are pulled back (this is how the set of mutants moves at equal fitness) or pushed
forward (this is how lineages move, backwards in time).
-/

open Finset

namespace Fixation

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Type*} [Fintype E]

/-- One step for sets that are pushed forward. -/
noncomputable def push (p : E → ℝ) (m : E → V → V) : Module.End ℝ (Finset V → ℝ) where
  toFun f A := ∑ e, p e * f (A.image (m e))
  map_add' f g := by
    funext A
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext A
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring

/-- One step for sets that are pulled back. -/
noncomputable def pull (p : E → ℝ) (m : E → V → V) : Module.End ℝ (Finset V → ℝ) where
  toFun f X := ∑ e, p e * f {x | m e x ∈ X}
  map_add' f g := by
    funext A
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext A
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring

variable {p : E → ℝ} {m : E → V → V}

theorem push_apply (f : Finset V → ℝ) (A : Finset V) :
    push p m f A = ∑ e, p e * f (A.image (m e)) := rfl

theorem pull_apply (f : Finset V → ℝ) (X : Finset V) :
    pull p m f X = ∑ e, p e * f {x | m e x ∈ X} := rfl

theorem push_pow_succ (t : ℕ) (f : Finset V → ℝ) (A : Finset V) :
    (push p m ^ (t + 1)) f A = ∑ e, p e * (push p m ^ t) f (A.image (m e)) := by
  rw [pow_succ']
  rfl

/-- **Duality.** -/
theorem pull_pow (t : ℕ) (A X : Finset V) :
    (pull p m ^ t) (fun X => if A ⊆ X then 1 else 0) X =
      (push p m ^ t) (fun A => if A ⊆ X then 1 else 0) A := by
  induction t generalizing X with
  | zero => rfl
  | succ t ih =>
    have h1 : push p m (fun A => if A ⊆ X then 1 else 0) =
        ∑ e, p e • fun A => if A ⊆ ({x | m e x ∈ X} : Finset V) then (1 : ℝ) else 0 := by
      funext B
      rw [push_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      have : B.image (m e) ⊆ X ↔ B ⊆ ({x | m e x ∈ X} : Finset V) := by
        rw [Finset.image_subset_iff]
        exact ⟨fun h x hx => mem_filter.2 ⟨mem_univ _, h x hx⟩,
          fun h x hx => (mem_filter.1 (h hx)).2⟩
      simp only [Pi.smul_apply, smul_eq_mul, this]
    rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, h1, map_sum, pull_apply,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih, map_smul]
    rfl

section Order

variable (hp : ∀ e, 0 ≤ p e)
include hp

theorem push_pow_mono (t : ℕ) {f g : Finset V → ℝ} (h : ∀ A : Finset V, A.Nonempty → f A ≤ g A)
    {A : Finset V} (hA : A.Nonempty) : (push p m ^ t) f A ≤ (push p m ^ t) g A := by
  induction t generalizing A with
  | zero => exact h A hA
  | succ t ih =>
    rw [push_pow_succ, push_pow_succ]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih (hA.image _)) (hp e)

theorem push_pow_congr (t : ℕ) {f g : Finset V → ℝ} (h : ∀ A : Finset V, A.Nonempty → f A = g A)
    {A : Finset V} (hA : A.Nonempty) : (push p m ^ t) f A = (push p m ^ t) g A :=
  le_antisymm (push_pow_mono hp t (fun B hB => (h B hB).le) hA)
    (push_pow_mono hp t (fun B hB => (h B hB).ge) hA)

theorem push_pow_nonneg (t : ℕ) {f : Finset V → ℝ} (h : ∀ A, 0 ≤ f A) (A : Finset V) :
    0 ≤ (push p m ^ t) f A := by
  induction t generalizing A with
  | zero => exact h A
  | succ t ih =>
    rw [push_pow_succ]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hp e) (ih _)

end Order

theorem push_pow_const (h1 : ∑ e, p e = 1) (t : ℕ) (c : ℝ) (A : Finset V) :
    (push p m ^ t) (fun _ => c) A = c := by
  induction t generalizing A with
  | zero => rfl
  | succ t ih => simp_rw [push_pow_succ, ih, ← Finset.sum_mul, h1, one_mul]

/-- `1` if there are at least two lineages, `0` otherwise. -/
def many (A : Finset V) : ℝ := if 2 ≤ #A then 1 else 0

theorem many_nonneg (A : Finset V) : 0 ≤ many A := by
  unfold many
  split_ifs <;> norm_num

theorem many_le_one (A : Finset V) : many A ≤ 1 := by
  unfold many
  split_ifs <;> norm_num

variable (p m) in
/-- The probability that lineages started at the points of `A` have not all merged by time `t`. -/
noncomputable def unmerged (t : ℕ) (A : Finset V) : ℝ := (push p m ^ t) many A

theorem unmerged_succ (t : ℕ) (A : Finset V) :
    unmerged p m (t + 1) A = ∑ e, p e * unmerged p m t (A.image (m e)) := push_pow_succ t many A

theorem unmerged_singleton (t : ℕ) (x : V) : unmerged p m t {x} = 0 := by
  induction t generalizing x with
  | zero => simp [unmerged, many]
  | succ t ih => simp [unmerged_succ, ih]

section Order

variable (hp : ∀ e, 0 ≤ p e)
include hp

theorem unmerged_nonneg (t : ℕ) (A : Finset V) : 0 ≤ unmerged p m t A :=
  push_pow_nonneg hp t many_nonneg A

/-- All lineages have merged once each has met the lineage started at `a`. -/
theorem unmerged_le_sum (t : ℕ) {A : Finset V} {a : V} (ha : a ∈ A) :
    unmerged p m t A ≤ ∑ x ∈ A, unmerged p m t {x, a} := by
  induction t generalizing A a with
  | zero =>
    simp only [unmerged, pow_zero, one_apply_eq_self]
    by_cases h : 2 ≤ #A
    · obtain ⟨x, hx, hxa⟩ := Finset.exists_mem_ne (by omega : 1 < #A) a
      have h1 : many ({x, a} : Finset V) = 1 := by simp [many, Finset.card_pair hxa]
      rw [show many A = 1 from ite_eq_left h, ← h1]
      exact Finset.single_le_sum (f := fun x => many ({x, a} : Finset V))
        (fun y _ => many_nonneg _) hx
    · rw [show many A = 0 from ite_eq_right h]
      exact Finset.sum_nonneg fun y _ => many_nonneg _
  | succ t ih =>
    simp_rw [unmerged_succ]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hp e)
    refine (ih (Finset.mem_image_of_mem (m e) ha)).trans ?_
    refine (Finset.sum_image_le_of_nonneg fun y _ => unmerged_nonneg hp t _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.image_insert, Finset.image_singleton]

theorem push_pow_mono_pair (t : ℕ) {f g : Finset V → ℝ} (h : ∀ x y : V, f {x, y} ≤ g {x, y})
    (x y : V) : (push p m ^ t) f {x, y} ≤ (push p m ^ t) g {x, y} := by
  induction t generalizing x y with
  | zero => exact h x y
  | succ t ih =>
    rw [push_pow_succ, push_pow_succ]
    refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hp e)
    rw [Finset.image_insert, Finset.image_singleton]
    exact ih _ _

/-- If two lineages have merged by time `t₀` with probability at least `b`, wherever they start,
the failure probability decays geometrically. -/
theorem unmerged_pair_decay (h1 : ∑ e, p e = 1) {t₀ : ℕ} {b : ℝ} (hb : b ≤ 1)
    (h : ∀ x y, unmerged p m t₀ {x, y} ≤ 1 - b) (k s : ℕ) (x y : V) :
    unmerged p m (k * t₀ + s) {x, y} ≤ (1 - b) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul, zero_add]
    refine (push_pow_mono_pair (g := fun _ => 1) hp s (fun x y => many_le_one _) x y).trans ?_
    rw [push_pow_const h1]
  | succ k ih =>
    have h1 : unmerged p m ((k + 1) * t₀ + s) {x, y} =
        (push p m ^ (k * t₀ + s)) (unmerged p m t₀) {x, y} := by
      unfold unmerged
      rw [show (k + 1) * t₀ + s = (k * t₀ + s) + t₀ by ring, pow_add]
      rfl
    have h2 : ∀ x y : V, unmerged p m t₀ {x, y} ≤ ((1 - b) • many) {x, y} := by
      intro x y
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        rw [Finset.pair_eq_singleton, unmerged_singleton]
        exact mul_nonneg (by linarith) (many_nonneg _)
      · have : many ({x, y} : Finset V) = 1 := by simp [many, Finset.card_pair hxy]
        rw [this, mul_one]
        exact h x y
    rw [h1, pow_succ']
    refine (push_pow_mono_pair hp _ h2 x y).trans ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ih (by linarith)

end Order

/-! ### Sums over time -/

theorem sum_block {u v : ℕ → ℝ} {t₀ : ℕ} (h : ∀ k, ∀ s < t₀, u (k * t₀ + s) ≤ v k) (K : ℕ) :
    ∑ t ∈ range (K * t₀), u t ≤ t₀ * ∑ k ∈ range K, v k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show (K + 1) * t₀ = K * t₀ + t₀ by ring, Finset.sum_range_add,
      Finset.sum_range_succ, mul_add]
    refine add_le_add ih ?_
    calc ∑ s ∈ range t₀, u (K * t₀ + s) ≤ ∑ _s ∈ range t₀, v K :=
          Finset.sum_le_sum fun s hs => h K s (mem_range.1 hs)
      _ = t₀ * v K := by simp

section Total

variable (hp : ∀ e, 0 ≤ p e) (h1 : ∑ e, p e = 1)
include hp h1

theorem unmerged_le_one (t : ℕ) {A : Finset V} (hA : A.Nonempty) : unmerged p m t A ≤ 1 := by
  have h := push_pow_mono (m := m) hp t (f := many) (g := fun _ => 1) (fun A _ => many_le_one A) hA
  rwa [push_pow_const h1] at h

variable {t₀ : ℕ} {b : ℝ} (hb0 : 0 < b) (hb : b ≤ 1) (h : ∀ x y, unmerged p m t₀ {x, y} ≤ 1 - b)
include hb h

theorem unmerged_univ_le [Nonempty V] (k s : ℕ) :
    unmerged p m (k * t₀ + s) univ ≤ Fintype.card V * (1 - b) ^ k := by
  obtain ⟨a⟩ := ‹Nonempty V›
  refine (unmerged_le_sum hp _ (mem_univ a)).trans ?_
  refine (Finset.sum_le_sum fun x _ => unmerged_pair_decay hp h1 hb h k s x a).trans ?_
  simp

include hb0

theorem geom_le (K : ℕ) : ∑ k ∈ range K, (1 - b) ^ k ≤ 1 / b := by
  have h2 := geom_sum_mul (1 - b) K
  have h3 : (∑ k ∈ range K, (1 - b) ^ k) * b = 1 - (1 - b) ^ K := by linarith
  rw [le_div_iff₀ hb0, h3]
  have : 0 ≤ (1 - b) ^ K := pow_nonneg (by linarith) K
  linarith

theorem sum_tail_le [Nonempty V] (ht₀ : 0 < t₀) (k₁ n : ℕ) :
    ∑ t ∈ range n, unmerged p m (k₁ * t₀ + t) univ ≤
      t₀ * (Fintype.card V * (1 - b) ^ k₁ / b) := by
  have h3 : ∑ t ∈ range n, unmerged p m (k₁ * t₀ + t) univ ≤
      ∑ t ∈ range (n * t₀), unmerged p m (k₁ * t₀ + t) univ :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (Nat.le_mul_of_pos_right n ht₀))
      fun t _ _ => unmerged_nonneg hp _ _
  refine h3.trans ((sum_block (v := fun k => Fintype.card V * (1 - b) ^ (k₁ + k)) ?_ n).trans ?_)
  · intro k s _
    rw [← add_assoc, ← add_mul]
    exact unmerged_univ_le hp h1 hb h (k₁ + k) s
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp_rw [pow_add, ← mul_assoc, ← Finset.mul_sum]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (geom_le hp h1 hb0 hb h n)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))

theorem sum_unmerged_le [Nonempty V] (ht₀ : 0 < t₀) (k₁ n : ℕ) :
    ∑ t ∈ range n, unmerged p m t univ ≤
      t₀ * (k₁ + Fintype.card V * (1 - b) ^ k₁ / b) := by
  have h3 : ∑ t ∈ range n, unmerged p m t univ ≤ ∑ t ∈ range (k₁ * t₀ + n), unmerged p m t univ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      fun t _ _ => unmerged_nonneg hp t _
  refine h3.trans ?_
  rw [Finset.sum_range_add, mul_add]
  refine add_le_add ?_ (sum_tail_le hp h1 hb0 hb h ht₀ k₁ n)
  refine (Finset.sum_le_sum fun t _ => unmerged_le_one hp h1 t univ_nonempty).trans ?_
  simp [mul_comm]

end Total

end Fixation

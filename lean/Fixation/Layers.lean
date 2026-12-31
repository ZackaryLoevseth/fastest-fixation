import Fixation.Compare

/-!
Lumping: when adjacency depends only on the classes of the two vertices, the numbers of mutants in
the classes form a Markov chain, and one-step inequalities can be checked on these numbers.
-/

open Finset

namespace Fixation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {ℓ : V → Fin c}

/-- The number of mutants in each class, when `ℓ v` is the class of `v`. -/
def cnt (ℓ : V → Fin c) (X : Finset V) (j : Fin c) : ℕ := #{v ∈ X | ℓ v = j}

/-- Two different vertices are adjacent exactly when their classes are related by `A`.  Class `j`
has `n j` vertices, and all of them have degree `d j`. -/
structure Classes (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → Fin c)
    (A : Fin c → Fin c → Bool) (n d : Fin c → ℕ) : Prop where
  adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ A (ℓ v) (ℓ u) = true
  size : ∀ j, cnt ℓ univ j = n j
  deg : ∀ u, G.degree u = d (ℓ u)
  pos : ∀ j, 0 < d j

/-- One more mutant in class `j`. -/
def inc (x : Fin c → ℕ) (j : Fin c) : Fin c → ℕ := Function.update x j (x j + 1)

/-- One mutant fewer in class `j`. -/
def dec (x : Fin c → ℕ) (j : Fin c) : Fin c → ℕ := Function.update x j (x j - 1)

omit [Fintype V] in
theorem cnt_insert {X : Finset V} {v : V} (h : v ∉ X) :
    cnt ℓ (insert v X) = inc (cnt ℓ X) (ℓ v) := by
  funext j
  unfold cnt inc
  rw [Finset.filter_insert]
  by_cases hj : ℓ v = j
  · subst hj
    rw [ite_eq_left rfl, Function.update_self, Finset.card_insert_of_notMem]
    exact fun h2 => h (Finset.mem_filter.1 h2).1
  · rw [ite_eq_right hj, Function.update_of_ne (Ne.symm hj)]

omit [Fintype V] in
theorem cnt_erase {X : Finset V} {v : V} (h : v ∈ X) : cnt ℓ (X.erase v) = dec (cnt ℓ X) (ℓ v) := by
  funext j
  unfold cnt dec
  rw [Finset.filter_erase]
  by_cases hj : ℓ v = j
  · subst hj
    have h3 : v ∈ ({w ∈ X | ℓ w = ℓ v} : Finset V) := Finset.mem_filter.2 ⟨h, rfl⟩
    rw [Function.update_self, Finset.card_erase_of_mem h3]
  · rw [Function.update_of_ne (Ne.symm hj), Finset.erase_eq_of_notMem]
    exact fun h2 => hj (Finset.mem_filter.1 h2).2

omit [Fintype V] [DecidableEq V] in
theorem sum_cnt (X : Finset V) : ∑ j, cnt ℓ X j = #X := by
  unfold cnt
  exact (Finset.card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

omit [Fintype V] [DecidableEq V] in
/-- A sum over vertices of a function of the class. -/
theorem sum_class (X : Finset V) (f : Fin c → ℝ) :
    ∑ v ∈ X, f (ℓ v) = ∑ j, (cnt ℓ X j : ℝ) * f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := ℓ) (t := univ) fun _ _ => mem_univ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const,
    nsmul_eq_mul]
  rfl

theorem cnt_compl (X : Finset V) (j : Fin c) : (cnt ℓ Xᶜ j : ℝ) = cnt ℓ univ j - cnt ℓ X j := by
  have h : cnt ℓ univ j = cnt ℓ X j + cnt ℓ Xᶜ j := by
    unfold cnt
    rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_compl]
    exact Finset.disjoint_filter_filter disjoint_compl_right
  rw [h]
  push_cast
  ring

theorem sum_fitR (r : ℝ) (X : Finset V) :
    ∑ w, fitR r X w = (Fintype.card V : ℝ) + (r - 1) * #X := by
  unfold fitR
  have h : ∀ w, (if w ∈ X then r else 1) = 1 + (r - 1) * if w ∈ X then 1 else 0 := by
    intro w
    split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- What a function loses in one step, in terms of the vertices that change. -/
theorem sub_bdOp [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (f : Finset V → ℝ)
    (X : Finset V) : (∑ w, fitR r X w) * (f X - bdOp G r f X) =
      ∑ v ∈ Xᶜ, r * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) * (f X - f (insert v X)) +
      ∑ v ∈ X, (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) * (f X - f (X.erase v)) := by
  have hS : 0 < ∑ w, fitR r X w := Finset.sum_pos (fun w _ => fitR_pos hr X w) univ_nonempty
  have h1 : f X - bdOp G r f X = ∑ u, ∑ v ∈ G.neighborFinset u,
      fitR r X u / (∑ w, fitR r X w) * (G.degree u : ℝ)⁻¹ * (f X - f (replace X u v)) := by
    conv_lhs => rw [← bdOp_const hd hr (f X) X]
    unfold bdOp
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 : ∀ u, ∑ v ∈ G.neighborFinset u, fitR r X u / (∑ w, fitR r X w) * (G.degree u : ℝ)⁻¹ *
      (f X - f (replace X u v)) = ∑ v, if G.Adj u v then fitR r X u / (∑ w, fitR r X w) *
        (G.degree u : ℝ)⁻¹ * (f X - f (replace X u v)) else 0 := by
    intro u
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp
  rw [h1]
  simp_rw [h2]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_sum_compl X, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_compl] at hv
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter,
      ← Finset.sum_subset (Finset.subset_univ X)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      split_ifs with h
      · have h3 : replace X u v = insert v X := ite_eq_left hu
        have h4 : fitR r X u = r := ite_eq_left hu
        rw [h3, h4]
        field_simp
      · ring
    · intro u _ hu
      have h3 : replace X u v = X := by
        unfold replace
        rw [ite_eq_right hu, Finset.erase_eq_of_notMem hv]
      rw [h3, sub_self, mul_zero, ite_self, mul_zero]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter,
      ← Finset.sum_subset (Finset.subset_univ Xᶜ)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_compl] at hu
      split_ifs with h
      · have h3 : replace X u v = X.erase v := ite_eq_right hu
        have h4 : fitR r X u = 1 := ite_eq_right hu
        rw [h3, h4]
        field_simp
      · ring
    · intro u _ hu
      rw [Finset.mem_compl, not_not] at hu
      have h3 : replace X u v = X := by
        unfold replace
        rw [ite_eq_left hu, Finset.insert_eq_of_mem hv]
      rw [h3, sub_self, mul_zero, ite_self, mul_zero]

/-- **The lumped step.**  For a function `F` of the numbers `x j` of mutants in the classes:
class `j` gains a mutant at rate `r (n j - x j) ∑ x i / d i` and loses one at rate
`x j ∑ (n i - x i) / d i`, where the sums are over the classes `i` that are joined to `j`. -/
theorem Classes.sub_bdOp [Nonempty V] {A : Fin c → Fin c → Bool} {n d : Fin c → ℕ}
    (H : Classes G ℓ A n d) {r : ℝ} (hr : 0 < r) (F : (Fin c → ℕ) → ℝ) (X : Finset V) :
    ((Fintype.card V : ℝ) + (r - 1) * #X) *
        (F (cnt ℓ X) - bdOp G r (fun Y => F (cnt ℓ Y)) X) =
      ∑ j, ((n j : ℝ) - cnt ℓ X j) *
        (r * (∑ i, if A j i then (cnt ℓ X i : ℝ) / d i else 0) *
          (F (cnt ℓ X) - F (inc (cnt ℓ X) j))) +
      ∑ j, (cnt ℓ X j : ℝ) *
        ((∑ i, if A j i then ((n i : ℝ) - cnt ℓ X i) / d i else 0) *
          (F (cnt ℓ X) - F (dec (cnt ℓ X) j))) := by
  have hd : ∀ u, 0 < G.degree u := fun u => by rw [H.deg]; exact H.pos _
  rw [← sum_fitR]
  refine (Fixation.sub_bdOp hd hr (fun Y => F (cnt ℓ Y)) X).trans ?_
  have h1 : ∀ (Y : Finset V) (v : V), v ∉ Y → ∑ u ∈ Y with G.Adj u v, (G.degree u : ℝ)⁻¹ =
      ∑ i, if A (ℓ v) i then (cnt ℓ Y i : ℝ) / d i else 0 := by
    intro Y v hv
    rw [Finset.sum_filter]
    have h2 : ∀ u ∈ Y, (if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0) =
        (fun i => if A (ℓ v) i then (d i : ℝ)⁻¹ else 0) (ℓ u) := by
      intro u hu
      have h3 : u ≠ v := fun h => hv (h ▸ hu)
      simp only [H.adj, H.deg, h3, ne_eq, not_false_eq_true, true_and]
    refine (Finset.sum_congr rfl h2).trans ((sum_class Y
      (fun i => if A (ℓ v) i then (d i : ℝ)⁻¹ else 0)).trans (Finset.sum_congr rfl fun i _ => ?_))
    split_ifs
    · rfl
    · exact mul_zero _
  congr 1
  · have h2 : ∀ v ∈ Xᶜ, r * (∑ u ∈ X with G.Adj u v, (G.degree u : ℝ)⁻¹) *
        (F (cnt ℓ X) - F (cnt ℓ (insert v X))) =
        (fun j => r * (∑ i, if A j i then (cnt ℓ X i : ℝ) / d i else 0) *
          (F (cnt ℓ X) - F (inc (cnt ℓ X) j))) (ℓ v) := by
      intro v hv
      rw [Finset.mem_compl] at hv
      rw [h1 X v hv, cnt_insert hv]
    refine (Finset.sum_congr rfl h2).trans ((sum_class Xᶜ
      (fun j => r * (∑ i, if A j i then (cnt ℓ X i : ℝ) / d i else 0) *
        (F (cnt ℓ X) - F (inc (cnt ℓ X) j)))).trans (Finset.sum_congr rfl fun j _ => ?_))
    rw [cnt_compl, H.size]
  · have h2 : ∀ v ∈ X, (∑ u ∈ Xᶜ with G.Adj u v, (G.degree u : ℝ)⁻¹) *
        (F (cnt ℓ X) - F (cnt ℓ (X.erase v))) =
        (fun j => (∑ i, if A j i then ((n i : ℝ) - cnt ℓ X i) / d i else 0) *
          (F (cnt ℓ X) - F (dec (cnt ℓ X) j))) (ℓ v) := by
      intro v hv
      rw [h1 Xᶜ v (by simpa using hv), cnt_erase hv]
      simp_rw [cnt_compl, H.size]
    exact (Finset.sum_congr rfl h2).trans (sum_class X
      (fun j => (∑ i, if A j i then ((n i : ℝ) - cnt ℓ X i) / d i else 0) *
        (F (cnt ℓ X) - F (dec (cnt ℓ X) j))))

omit [Fintype V] [DecidableEq V] in
/-- The state is empty exactly when all numbers are 0. -/
theorem cnt_eq_zero {X : Finset V} : (∀ j, cnt ℓ X j = 0) ↔ X = ∅ := by
  rw [← Finset.card_eq_zero, ← sum_cnt (ℓ := ℓ), Finset.sum_eq_zero_iff]
  simp

omit [DecidableEq V] in
theorem cnt_le (X : Finset V) (j : Fin c) : cnt ℓ X j ≤ cnt ℓ univ j :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ X))

omit [DecidableEq V] in
/-- The state is full exactly when all numbers are maximal. -/
theorem cnt_eq_univ {X : Finset V} : (∀ j, cnt ℓ X j = cnt ℓ univ j) ↔ X = univ := by
  constructor
  · intro h
    rw [← Finset.card_eq_iff_eq_univ, ← sum_cnt (ℓ := ℓ), ← Finset.card_univ, ← sum_cnt (ℓ := ℓ)]
    exact Finset.sum_congr rfl fun j _ => h j
  · rintro rfl j
    rfl

end Fixation

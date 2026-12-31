import Fixation.Tower
import Fixation.Near
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
A family of graphs that beat the complete graph for fitness values a little above 1.

The vertices are arranged as in `Fixation.Tower`: levels `0, 1, …, L`, a vertex below level `L` has
a position `p < n`, level `j < L` has `A ^ j` vertices at each position, and level `L` is the sink
with `s` vertices.
* A vertex of level `j` and one of level `j + 1 < L` are adjacent when their positions lie in the
  same block of length `b j`.
* Every vertex of level `L - 1` is adjacent to every vertex of the sink.
* The root, level 0, carries a graph `Γ` on the positions.

Here `Γ` is the graph of the moves of a rook on a board with `m × m` squares.  Its degree is of the
order of the square root of its number of vertices, and it is well connected.
-/

open Finset

namespace Fixation.Rook

open Tower (Vert lev card_block sum_all card_vert)

/-! ### The graph -/

section graph

variable {A n L s : ℕ} (b : ℕ → ℕ) (Γ : SimpleGraph (Fin n))

/-- When a vertex with position `p` on level `i` is joined to one with position `p'` on level
`j`. -/
def Link (p : Fin n) (i : ℕ) (p' : Fin n) (j : ℕ) : Prop :=
  (i + 1 = j ∧ (p : ℕ) / b i = (p' : ℕ) / b i) ∨ (j + 1 = i ∧ (p : ℕ) / b j = (p' : ℕ) / b j) ∨
    (i = 0 ∧ j = 0 ∧ Γ.Adj p p')

variable {b Γ} in
theorem Link.symm {p p' : Fin n} {i j : ℕ} (h : Link b Γ p i p' j) : Link b Γ p' j p i := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact .inr (.inl ⟨h1, h2.symm⟩)
  · exact .inl ⟨h1, h2.symm⟩
  · exact .inr (.inr ⟨h2, h1, h3.symm⟩)

variable {b Γ} in
theorem not_link_self {p : Fin n} {i : ℕ} : ¬ Link b Γ p i p i := by
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩)
  · omega
  · omega
  · exact Γ.loopless.irrefl _ h

/-- Adjacency. -/
def Joined : Vert A n L s → Vert A n L s → Prop
  | .inl x, .inl y => Link b Γ x.1 x.2.1 y.1 y.2.1
  | .inl x, .inr _ => (x.2.1 : ℕ) + 1 = L
  | .inr _, .inl y => (y.2.1 : ℕ) + 1 = L
  | .inr _, .inr _ => False

variable (A L s) in
/-- **The graph.** -/
def graph : SimpleGraph (Vert A n L s) where
  Adj := Joined b Γ
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact Link.symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact not_link_self h
    · exact h⟩

noncomputable instance : DecidableRel (graph A L s b Γ).Adj := Classical.decRel _

noncomputable instance (p : Fin n) (i j : ℕ) : DecidablePred fun p' => Link b Γ p i p' j :=
  Classical.decPred _

/-! ### Counting -/

variable {b Γ} [DecidableRel Γ.Adj] (hb : ∀ j, j + 1 < L → 0 < b j ∧ b j ∣ n)
include hb

/-- The number of positions on level `j` that are joined to position `p` on level `i`. -/
theorem card_link {p : Fin n} {i j : ℕ} (hi : i < L) (hj : j < L) :
    #{p' : Fin n | Link b Γ p i p' j} =
      (if j = i + 1 then b i else 0) + (if j + 1 = i then b j else 0) +
        (if j = 0 ∧ i = 0 then Γ.degree p else 0) := by
  by_cases h1 : j = i + 1
  · have h2 : ¬ j + 1 = i := by omega
    have h3 : ¬ (j = 0 ∧ i = 0) := by omega
    obtain ⟨h4, h5⟩ := hb i (by omega)
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
    conv_rhs => rw [← card_block h4 h5 p.2]
    congr 1
    ext p'
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro (h | h | h)
      · exact h.2
      · omega
      · omega
    · exact fun h => .inl ⟨h1.symm, h⟩
  · by_cases h2 : j + 1 = i
    · have h3 : ¬ (j = 0 ∧ i = 0) := by omega
      obtain ⟨h4, h5⟩ := hb j (by omega)
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, add_zero, zero_add]
      conv_rhs => rw [← card_block h4 h5 p.2]
      congr 1
      ext p'
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro (h | h | h)
        · omega
        · exact h.2
        · omega
      · exact fun h => .inr (.inl ⟨h2, h⟩)
    · rw [ite_eq_right h1, ite_eq_right h2, zero_add, zero_add]
      split_ifs with h3
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1
        ext p'
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨-, h | h | h⟩
          · omega
          · omega
          · exact h.2.2
        · exact fun h => ⟨mem_univ _, .inr (.inr ⟨h3.2, h3.1, h⟩)⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro p' - (h | h | h) <;> omega

omit [DecidableRel Γ.Adj] hb in
theorem sum_nbrs (v : Vert A n L s) (f : Vert A n L s → ℝ) :
    ∑ u ∈ (graph A L s b Γ).neighborFinset v, f u =
      ∑ u, if (graph A L s b Γ).Adj v u then f u else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp

omit hb in
variable (A L s b) in
/-- The number of neighbours one level further down. -/
def down (i : ℕ) : ℕ := if i + 1 < L then A ^ (i + 1) * b i else s

variable (A b) in
/-- The number of neighbours one level further up. -/
def up (d i : ℕ) : ℕ := if i = 0 then d else A ^ (i - 1) * b (i - 1)

/-- The sum over the neighbours of a vertex below level `L` of a function of the level. -/
theorem sum_level (x : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ)))) (g : ℕ → ℝ) :
    ∑ u ∈ (graph A L s b Γ).neighborFinset (.inl x), g (lev u) =
      down A L s b x.2.1 * g (x.2.1 + 1) + up A b (Γ.degree x.1) x.2.1 * g (x.2.1 - 1) := by
  obtain ⟨p, ⟨i, hi⟩, k⟩ := x
  rw [sum_nbrs, Fintype.sum_sum_type]
  have h1 : ∑ y : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ))),
      (if (graph A L s b Γ).Adj (.inl (p, ⟨⟨i, hi⟩, k⟩)) (.inl y) then
        g (lev (.inl y : Vert A n L s)) else 0) =
      ∑ j ∈ range L, (A ^ j : ℝ) * (((if j = i + 1 then b i else 0) +
        (if j + 1 = i then b j else 0) + (if j = 0 ∧ i = 0 then Γ.degree p else 0) : ℕ) *
          g j) := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
      (fun j => (A ^ j : ℝ) * (((if j = i + 1 then b i else 0) +
        (if j + 1 = i then b j else 0) + (if j = 0 ∧ i = 0 then Γ.degree p else 0) : ℕ) * g j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ k' : Fin (A ^ (j : ℕ)), ∑ p' : Fin n,
        (if (graph A L s b Γ).Adj (.inl (p, ⟨⟨i, hi⟩, k⟩)) (.inl (p', ⟨j, k'⟩)) then
          g (lev (.inl (p', ⟨j, k'⟩) : Vert A n L s)) else 0) =
        (((if (j : ℕ) = i + 1 then b i else 0) + (if (j : ℕ) + 1 = i then b (j : ℕ) else 0) +
          (if (j : ℕ) = 0 ∧ i = 0 then Γ.degree p else 0) : ℕ) : ℝ) * g j := by
      intro k'
      rw [← card_link hb hi j.2, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p' _ => ?_
      exact if_congr Iff.rfl rfl rfl
    rw [Finset.sum_congr rfl fun k' _ => h2 k', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h3 : ∑ y : Fin s, (if (graph A L s b Γ).Adj (.inl (p, ⟨⟨i, hi⟩, k⟩)) (.inr y) then
      g (lev (.inr y : Vert A n L s)) else 0) = if i + 1 = L then (s : ℝ) * g L else 0 := by
    have h4 : ∀ y : Fin s, (if (graph A L s b Γ).Adj (.inl (p, ⟨⟨i, hi⟩, k⟩)) (.inr y) then
        g (lev (.inr y : Vert A n L s)) else 0) = if i + 1 = L then g L else 0 :=
      fun y => if_congr Iff.rfl rfl rfl
    rw [Finset.sum_congr rfl fun y _ => h4 y, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    split_ifs <;> ring
  rw [h1, h3]
  have h5 : ∀ j ∈ range L, (A ^ j : ℝ) * (((if j = i + 1 then b i else 0) +
      (if j + 1 = i then b j else 0) + (if j = 0 ∧ i = 0 then Γ.degree p else 0) : ℕ) * g j) =
      (if j = i + 1 then (A ^ j : ℝ) * b i * g j else 0) +
      (if j + 1 = i then (A ^ j : ℝ) * b j * g j else 0) +
      (if j = 0 then (if i = 0 then Γ.degree p * g 0 else 0) else 0) := by
    intro j _
    by_cases a1 : j = i + 1
    · have a2 : ¬ j + 1 = i := by omega
      have a3 : ¬ (j = 0 ∧ i = 0) := by omega
      have a4 : ¬ j = 0 := by omega
      rw [ite_eq_left a1, ite_eq_right a2, ite_eq_right a3, ite_eq_left a1, ite_eq_right a2,
        ite_eq_right a4]
      push_cast
      ring
    · by_cases a2 : j + 1 = i
      · have a3 : ¬ (j = 0 ∧ i = 0) := by omega
        have a4 : ¬ i = 0 := by omega
        rw [ite_eq_right a1, ite_eq_left a2, ite_eq_right a3, ite_eq_right a1, ite_eq_left a2,
          ite_eq_right a4, ite_self]
        push_cast
        ring
      · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a1, ite_eq_right a2]
        by_cases a3 : j = 0
        · by_cases a4 : i = 0
          · rw [ite_eq_left ⟨a3, a4⟩, ite_eq_left a3, ite_eq_left a4, a3]
            push_cast
            ring
          · rw [ite_eq_right (fun h => a4 h.2), ite_eq_right a4, ite_self]
            push_cast
            ring
        · rw [ite_eq_right (fun h => a3 h.1), ite_eq_right a3]
          push_cast
          ring
  rw [Finset.sum_congr rfl h5, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  have hL : 0 < L := by omega
  simp only [Finset.mem_range, hL, ite_true]
  have h6 : (if i + 1 < L then (A ^ (i + 1) : ℝ) * b i * g (i + 1) else 0) +
      (if i + 1 = L then (s : ℝ) * g L else 0) = down A L s b i * g (i + 1) := by
    unfold down
    by_cases a1 : i + 1 < L
    · have a2 : ¬ i + 1 = L := by omega
      rw [ite_eq_left a1, ite_eq_right a2, ite_eq_left a1, add_zero]
      push_cast
      ring
    · have a2 : i + 1 = L := by omega
      rw [ite_eq_right a1, ite_eq_left a2, ite_eq_right a1, zero_add, a2]
  unfold up
  cases i with
  | zero =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Finset.sum_const_zero,
      ite_true]
    simp only [zero_add, Nat.zero_sub] at h6 ⊢
    linarith
  | succ i =>
    have h7 : ∑ j ∈ range L, (if j + 1 = i + 1 then (A ^ j : ℝ) * b j * g j else 0) =
        (A ^ i : ℝ) * b i * g i := by
      have h8 : ∀ j ∈ range L, (if j + 1 = i + 1 then (A ^ j : ℝ) * b j * g j else 0) =
          if j = i then (A ^ j : ℝ) * b j * g j else 0 := fun j _ => by
        simp only [Nat.add_right_cancel_iff]
      rw [Finset.sum_congr rfl h8, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]
    rw [h7]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    push_cast
    linarith

omit [DecidableRel Γ.Adj] hb in
/-- The sum over the neighbours of a vertex of the sink. -/
theorem sum_sink (hL : 0 < L) (y : Fin s) (g : ℕ → ℝ) :
    ∑ u ∈ (graph A L s b Γ).neighborFinset (.inr y), g (lev u) = n * A ^ (L - 1) * g (L - 1) := by
  rw [sum_nbrs, Fintype.sum_sum_type]
  have h1 : ∑ x : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ))),
      (if (graph A L s b Γ).Adj (.inr y) (.inl x) then g (lev (.inl x : Vert A n L s)) else 0) =
      ∑ _p : Fin n, ∑ j ∈ range L, if j = L - 1 then (A ^ j : ℝ) * g j else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
      (fun j => if j = L - 1 then (A ^ j : ℝ) * g j else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ k : Fin (A ^ (j : ℕ)), (if (graph A L s b Γ).Adj (.inr y) (.inl (p, ⟨j, k⟩)) then
        g (lev (.inl (p, ⟨j, k⟩) : Vert A n L s)) else 0) = if (j : ℕ) = L - 1 then g j else 0 := by
      intro k
      refine if_congr ?_ rfl rfl
      change (j : ℕ) + 1 = L ↔ _
      omega
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have h3 : ∑ x : Fin s, (if (graph A L s b Γ).Adj (.inr y) (.inr x) then
      g (lev (.inr x : Vert A n L s)) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => ite_eq_right fun h => h
  rw [h1, h3, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]
  ring

/-- The degree of a vertex below level `L`. -/
theorem degree_level (x : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ)))) :
    ((graph A L s b Γ).degree (.inl x) : ℝ) =
      down A L s b x.2.1 + up A b (Γ.degree x.1) x.2.1 := by
  have h := sum_level hb (s := s) (Γ := Γ) x (fun _ => 1)
  simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    at h
  exact h

omit [DecidableRel Γ.Adj] hb in
theorem degree_sink (hL : 0 < L) (y : Fin s) :
    ((graph A L s b Γ).degree (.inr y) : ℝ) = n * A ^ (L - 1) := by
  have h := sum_sink (A := A) (b := b) (Γ := Γ) hL y (fun _ => 1)
  simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    at h
  exact h

end graph

/-! ### The moves of a rook -/

section rook

variable (m : ℕ)

/-- The square of the board with number `p`. -/
def square (p : Fin (m * m)) : Fin m × Fin m := finProdFinEquiv.symm p

/-- Two squares are adjacent when they differ and lie in the same row or in the same column. -/
def rook : SimpleGraph (Fin (m * m)) where
  Adj p p' := p ≠ p' ∧ ((square m p).1 = (square m p').1 ∨ (square m p).2 = (square m p').2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel (rook m).Adj := fun p p' => by
  unfold rook
  infer_instance

variable {m}

theorem sum_square (f : Fin m × Fin m → ℝ) :
    ∑ p, f (square m p) = ∑ i, ∑ j, f (i, j) := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp finProdFinEquiv.symm f

theorem square_injective : Function.Injective (square m) := finProdFinEquiv.symm.injective

/-- A rook has `2 (m - 1)` moves. -/
theorem rook_degree (p : Fin (m * m)) : ((rook m).degree p : ℝ) = 2 * ((m : ℝ) - 1) := by
  have h1 : ((rook m).degree p : ℝ) = ∑ p', if (rook m).Adj p p' then (1 : ℝ) else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole]
    congr 2
    ext p'
    simp
  have h2 : ∀ p', (if (rook m).Adj p p' then (1 : ℝ) else 0) =
      (fun x : Fin m × Fin m => (if (square m p).1 = x.1 then (1 : ℝ) else 0) +
        (if (square m p).2 = x.2 then 1 else 0) - 2 * (if (square m p).1 = x.1 then
          (if (square m p).2 = x.2 then 1 else 0) else 0)) (square m p') := by
    intro p'
    have h3 : p = p' ↔ (square m p).1 = (square m p').1 ∧ (square m p).2 = (square m p').2 := by
      rw [← Prod.ext_iff]
      exact square_injective.eq_iff.symm
    have h4 : (rook m).Adj p p' ↔ p ≠ p' ∧ ((square m p).1 = (square m p').1 ∨
        (square m p).2 = (square m p').2) := Iff.rfl
    rw [if_congr h4 rfl rfl]
    dsimp only
    by_cases a1 : (square m p).1 = (square m p').1
    · by_cases a2 : (square m p).2 = (square m p').2
      · rw [ite_eq_right (fun h => h.1 (h3.2 ⟨a1, a2⟩)), ite_eq_left a1, ite_eq_left a1,
          ite_eq_left a2]
        norm_num
      · rw [ite_eq_left ⟨fun h => a2 (h3.1 h).2, .inl a1⟩, ite_eq_left a1, ite_eq_left a1,
          ite_eq_right a2]
        norm_num
    · by_cases a2 : (square m p).2 = (square m p').2
      · rw [ite_eq_left ⟨fun h => a1 (h3.1 h).1, .inr a2⟩, ite_eq_right a1, ite_eq_right a1,
          ite_eq_left a2]
        norm_num
      · rw [ite_eq_right (fun h => h.2.elim a1 a2), ite_eq_right a1, ite_eq_right a1,
          ite_eq_right a2]
        norm_num
  rw [h1, Finset.sum_congr rfl fun p' _ => h2 p', sum_square (fun x : Fin m × Fin m =>
    (if (square m p).1 = x.1 then (1 : ℝ) else 0) + (if (square m p).2 = x.2 then 1 else 0) -
      2 * (if (square m p).1 = x.1 then (if (square m p).2 = x.2 then 1 else 0) else 0))]
  change ∑ i : Fin m, ∑ j : Fin m, ((if (square m p).1 = i then (1 : ℝ) else 0) +
    (if (square m p).2 = j then 1 else 0) - 2 * (if (square m p).1 = i then
      (if (square m p).2 = j then 1 else 0) else 0)) = _
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h5 : ∀ (i : Fin m) (c : ℝ), ∑ _j : Fin m, c = m * c := fun _ c => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h6 : ∀ i : Fin m, ∑ x : Fin m, (if (square m p).1 = i then
      (if (square m p).2 = x then (1 : ℝ) else 0) else 0) =
        if (square m p).1 = i then 1 else 0 := by
    intro i
    split_ifs
    · simp
    · simp
  rw [Finset.sum_congr rfl fun i _ => h5 i _, Finset.sum_congr rfl fun i _ => h6 i,
    ← Finset.mul_sum, Finset.sum_comm (s := (univ : Finset (Fin m))) (t := univ),
    Finset.sum_congr rfl fun i _ => h5 i _, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq,
    ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
  ring

/-- **A rook connects every set of squares well with its complement.** -/
theorem rook_spread (S : Finset (Fin (m * m))) :
    (#S : ℝ) * #Sᶜ ≤ m * ∑ p' ∈ Sᶜ, ∑ p ∈ S with (rook m).Adj p p', (1 : ℝ) := by
  -- the indicators of the two sets, as functions on the board
  set a : Fin m × Fin m → ℝ := fun x => if finProdFinEquiv x ∈ S then 1 else 0 with ha
  set c : Fin m × Fin m → ℝ := fun x => if finProdFinEquiv x ∈ S then 0 else 1 with hc
  have hsq : ∀ p, finProdFinEquiv (square m p) = p := fun p => Equiv.apply_symm_apply _ p
  have ha1 : ∀ p, a (square m p) = if p ∈ S then 1 else 0 := fun p => by simp only [ha, hsq]
  have hc1 : ∀ p, c (square m p) = if p ∈ S then 0 else 1 := fun p => by simp only [hc, hsq]
  have hS : (#S : ℝ) = ∑ i, ∑ j, a (i, j) := by
    rw [← sum_square a]
    simp_rw [ha1]
    simp
  have hS' : (#Sᶜ : ℝ) = ∑ i, ∑ j, c (i, j) := by
    rw [← sum_square c]
    simp_rw [hc1]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun p => p ∈ S)]
    rw [Finset.sum_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.1 hp).2,
      Finset.sum_congr rfl fun p hp => ite_eq_right (Finset.mem_filter.1 hp).2]
    simp [Finset.compl_eq_univ_sdiff, Finset.filter_not]
  have hac : ∀ x, a x * c x = 0 := fun x => by
    simp only [ha, hc]
    split_ifs <;> simp
  have hac1 : ∀ x, a x + c x = 1 := fun x => by
    simp only [ha, hc]
    split_ifs <;> simp
  have ha0 : ∀ x, 0 ≤ a x := fun x => by
    simp only [ha]
    split_ifs <;> simp
  have hc0 : ∀ x, 0 ≤ c x := fun x => by
    simp only [hc]
    split_ifs <;> simp
  -- the edges
  have hE : ∑ p' ∈ Sᶜ, ∑ p ∈ S with (rook m).Adj p p', (1 : ℝ) =
      ∑ i, ∑ j, ∑ k, ∑ l, a (i, j) * c (k, l) *
        ((if i = k then 1 else 0) + (if j = l then 1 else 0)) := by
    have h1 : ∑ p' ∈ Sᶜ, ∑ p ∈ S with (rook m).Adj p p', (1 : ℝ) =
        ∑ p, ∑ p', a (square m p) * c (square m p') *
          ((if (square m p).1 = (square m p').1 then 1 else 0) +
            (if (square m p).2 = (square m p').2 then 1 else 0)) := by
      rw [Finset.sum_comm]
      have h2 : ∀ p', ∑ p, a (square m p) * c (square m p') *
          ((if (square m p).1 = (square m p').1 then (1 : ℝ) else 0) +
            (if (square m p).2 = (square m p').2 then 1 else 0)) =
          if p' ∈ S then 0 else ∑ p ∈ S with (rook m).Adj p p', (1 : ℝ) := by
        intro p'
        split_ifs with h3
        · refine Finset.sum_eq_zero fun p _ => ?_
          rw [hc1, ite_eq_left h3]
          ring
        · rw [Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not univ (fun p => p ∈ S)]
          have h4 : ∑ p with p ∉ S, a (square m p) * c (square m p') *
              ((if (square m p).1 = (square m p').1 then (1 : ℝ) else 0) +
                (if (square m p).2 = (square m p').2 then 1 else 0)) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            rw [ha1, ite_eq_right (Finset.mem_filter.1 hp).2]
            ring
          rw [h4, add_zero]
          have h5 : (univ.filter fun p => p ∈ S) = S := by
            ext
            simp
          rw [h5]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [ha1, hc1, ite_eq_left hp, ite_eq_right h3]
          have h6 : p ≠ p' := fun h => h3 (h ▸ hp)
          have h7 : (rook m).Adj p p' ↔ (square m p).1 = (square m p').1 ∨
              (square m p).2 = (square m p').2 := ⟨fun h => h.2, fun h => ⟨h6, h⟩⟩
          rw [if_congr h7 rfl rfl]
          by_cases a1 : (square m p).1 = (square m p').1
          · by_cases a2 : (square m p).2 = (square m p').2
            · exact absurd (square_injective (Prod.ext a1 a2)) h6
            · rw [ite_eq_left a1, ite_eq_right a2, ite_eq_left (Or.inl a1)]
              norm_num
          · by_cases a2 : (square m p).2 = (square m p').2
            · rw [ite_eq_right a1, ite_eq_left a2, ite_eq_left (Or.inr a2)]
              norm_num
            · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right (not_or.2 ⟨a1, a2⟩)]
              norm_num
      rw [Finset.sum_congr rfl fun p' _ => h2 p']
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun p => p ∈ S)]
      rw [Finset.sum_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.1 hp).2,
        Finset.sum_const_zero, zero_add,
        Finset.sum_congr rfl fun p hp => ite_eq_right (Finset.mem_filter.1 hp).2]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext
      simp
    rw [h1, sum_square (fun x => ∑ p', a x * c (square m p') *
      ((if x.1 = (square m p').1 then 1 else 0) + (if x.2 = (square m p').2 then 1 else 0)))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact sum_square (fun y => a (i, j) * c y *
      ((if i = y.1 then 1 else 0) + (if j = y.2 then 1 else 0)))
  have hE2 : ∑ i, ∑ j, ∑ k, ∑ l, a (i, j) * c (k, l) *
      ((if i = k then (1 : ℝ) else 0) + (if j = l then 1 else 0)) =
      ∑ i, ∑ j, ∑ l, a (i, j) * c (i, l) + ∑ i, ∑ j, ∑ k, a (i, j) * c (k, j) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
  rw [hE, hE2, hS, hS', Finset.sum_mul_sum]
  -- the corner `(i, l)` lies in one of the two sets
  have h1 : ∀ i j k l, a (i, j) * c (k, l) ≤ a (i, j) * c (i, l) + a (i, l) * c (k, l) := by
    intro i j k l
    have h2 := hac1 (i, l)
    have h3 := ha0 (i, j)
    have h4 := hc0 (k, l)
    have h5 : a (i, j) ≤ 1 := by linarith [hac1 (i, j), hc0 (i, j)]
    have h6 : c (k, l) ≤ 1 := by linarith [hac1 (k, l), ha0 (k, l)]
    rcases mul_eq_zero.1 (hac (i, l)) with h7 | h7
    · have h8 : c (i, l) = 1 := by linarith
      rw [h7, h8]
      nlinarith
    · have h8 : a (i, l) = 1 := by linarith
      rw [h7, h8]
      nlinarith
  calc ∑ i, ∑ k, (∑ j, a (i, j)) * ∑ l, c (k, l)
      = ∑ i, ∑ k, ∑ j, ∑ l, a (i, j) * c (k, l) := by simp_rw [Finset.sum_mul_sum]
    _ ≤ ∑ i, ∑ k, ∑ j, ∑ l, (a (i, j) * c (i, l) + a (i, l) * c (k, l)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun l _ => h1 i j k l
    _ = m * (∑ i, ∑ j, ∑ l, a (i, j) * c (i, l)) + m * ∑ i, ∑ j, ∑ k, a (i, j) * c (k, j) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h2 : ∀ k, ∑ _j : Fin m, ∑ l, a (i, l) * c (k, l) = m * ∑ l, a (i, l) * c (k, l) :=
            fun k => by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by ring

end rook

/-! ### The numbers -/

/-- The length of the blocks between levels 0 and 1. -/
def unit (q₀ t l : ℕ) : ℕ := (q₀ ^ 2) ^ l * t

/-- The side of the board. -/
def side (A q₀ t l : ℕ) : ℕ := unit q₀ t l * A

/-- The length of the blocks between levels `j` and `j + 1`. -/
def block (q₀ t l j : ℕ) : ℕ := unit q₀ t l * (q₀ ^ 2) ^ j

/-- The graph with all sizes given by the numbers `A`, `q₀`, `t`, `l` and the size of the sink. -/
abbrev G (A q₀ t l s : ℕ) :
    SimpleGraph (Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s) :=
  graph A (l + 2) s (block q₀ t l) (rook (side A q₀ t l))

/-- The conditions on the numbers. -/
structure Good (A q₀ t l s : ℕ) : Prop where
  A1 : 1 ≤ A
  q24 : 24 ≤ q₀
  t1 : 1 ≤ t
  l1 : 1 ≤ l
  s_ge : (A * q₀) ^ 2 * (A ^ l * block q₀ t l l) ≤ s
  s_le : 3 * (A * q₀) * (s + A ^ l * block q₀ t l l) ≤
    side A q₀ t l * side A q₀ t l * A ^ (l + 1)

/-- The degree of the vertices of level `j`. -/
noncomputable def deg (A q₀ t l s j : ℕ) : ℝ :=
  if j < l + 2 then (down A (l + 2) s (block q₀ t l) j : ℝ) +
    (if j = 0 then 2 * ((side A q₀ t l : ℝ) - 1) else (A : ℝ) ^ (j - 1) * block q₀ t l (j - 1))
  else (side A q₀ t l * side A q₀ t l : ℕ) * (A : ℝ) ^ (l + 1)

namespace Good

variable {A q₀ t l s : ℕ} (H : Good A q₀ t l s)
include H

theorem unit_pos : 0 < unit q₀ t l := by
  have := H.q24
  have := H.t1
  unfold unit
  positivity

theorem side_pos : 0 < side A q₀ t l := Nat.mul_pos H.unit_pos H.A1

theorem block_pos (j : ℕ) : 0 < block q₀ t l j := by
  have := H.unit_pos
  have := H.q24
  unfold block
  positivity

theorem dvd (j : ℕ) (hj : j + 1 < l + 2) :
    0 < block q₀ t l j ∧ block q₀ t l j ∣ side A q₀ t l * side A q₀ t l := by
  refine ⟨H.block_pos j, ?_⟩
  have h1 : (q₀ ^ 2) ^ j ∣ unit q₀ t l * (A * A) :=
    ((pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have h2 : side A q₀ t l * side A q₀ t l = unit q₀ t l * (unit q₀ t l * (A * A)) := by
    unfold side
    ring
  rw [h2]
  exact Nat.mul_dvd_mul_left _ h1

theorem A_pos : (0 : ℝ) < A := by exact_mod_cast H.A1

theorem A_ge : (1 : ℝ) ≤ A := by exact_mod_cast H.A1

theorem q_ge : (24 : ℝ) ≤ q₀ := by exact_mod_cast H.q24

theorem w_pos : (0 : ℝ) < A * q₀ := mul_pos H.A_pos (by linarith [H.q_ge])

theorem w_ge : (24 : ℝ) ≤ A * q₀ := by nlinarith [H.A_ge, H.q_ge]

theorem upper_pos (i : ℕ) : (0 : ℝ) < (A : ℝ) ^ i * block q₀ t l i :=
  mul_pos (pow_pos H.A_pos i) (by exact_mod_cast H.block_pos i)

/-- The degree of a vertex depends on its level only. -/
theorem degree_eq (v : Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s) :
    ((G A q₀ t l s).degree v : ℝ) = deg A q₀ t l s (lev v) := by
  rcases v with x | y
  · rw [degree_level H.dvd]
    unfold deg
    have h1 : (x.2.1 : ℕ) < l + 2 := x.2.1.2
    change _ = if (x.2.1 : ℕ) < l + 2 then _ else _
    rw [ite_eq_left h1]
    congr 1
    unfold up
    change _ = if (x.2.1 : ℕ) = 0 then _ else (A : ℝ) ^ ((x.2.1 : ℕ) - 1) *
      block q₀ t l ((x.2.1 : ℕ) - 1)
    split_ifs with h2
    · exact rook_degree x.1
    · push_cast
      ring
  · rw [degree_sink (by omega)]
    unfold deg
    change _ = if l + 2 < l + 2 then _ else _
    rw [ite_eq_right (lt_irrefl _)]
    rfl

/-- Downwards from level `i + 1` there are at least `w ^ 2` times as many edges as upwards. -/
theorem down_ge {i : ℕ} (hi : i ≤ l) : ((A : ℝ) * q₀) ^ 2 * ((A : ℝ) ^ i * block q₀ t l i) ≤
    down A (l + 2) s (block q₀ t l) (i + 1) := by
  unfold down
  split_ifs with h
  · have h1 : block q₀ t l (i + 1) = block q₀ t l i * q₀ ^ 2 := by
      unfold block
      rw [pow_succ, mul_assoc]
    rw [h1]
    push_cast
    refine le_of_eq ?_
    ring
  · have h1 : i = l := by omega
    rw [h1]
    exact_mod_cast H.s_ge

/-- The degree on level `i ≤ l`. -/
theorem deg_le {i : ℕ} (hi : i ≤ l) :
    deg A q₀ t l s i ≤ 3 * A * ((A : ℝ) ^ i * block q₀ t l i) := by
  have hA := H.A_ge
  have h1 := H.upper_pos i
  unfold deg down
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  cases i with
  | zero =>
    rw [ite_eq_left rfl]
    unfold side block
    push_cast
    simp only [pow_zero, one_mul, mul_one, pow_one]
    linarith
  | succ i =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    have h2 : (A : ℝ) ^ i * block q₀ t l i ≤ (A : ℝ) ^ (i + 1) * block q₀ t l (i + 1) := by
      have h3 : (block q₀ t l i : ℝ) ≤ block q₀ t l (i + 1) := by
        unfold block
        push_cast
        have h4 : (1 : ℝ) ≤ (q₀ : ℝ) ^ 2 := by nlinarith [H.q_ge]
        have h5 : (0 : ℝ) ≤ unit q₀ t l := by positivity
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h4 (by omega)) h5
      have h6 : (A : ℝ) ^ i ≤ (A : ℝ) ^ (i + 1) := pow_le_pow_right₀ hA (by omega)
      exact mul_le_mul h6 h3 (by positivity) (by positivity)
    have h3 : ((A ^ (i + 1 + 1) * block q₀ t l (i + 1) : ℕ) : ℝ) =
        A * ((A : ℝ) ^ (i + 1) * block q₀ t l (i + 1)) := by
      push_cast
      ring
    rw [h3]
    set P := (A : ℝ) ^ (i + 1) * block q₀ t l (i + 1)
    have h4 : P ≤ A * P := le_mul_of_one_le_left h1.le hA
    linarith

theorem deg_pos {i : ℕ} (hi : i ≤ l + 1) : 0 < deg A q₀ t l s i := by
  unfold deg
  rw [ite_eq_left (by omega)]
  cases i with
  | zero =>
    rw [ite_eq_left rfl]
    have h1 : (0 : ℝ) < down A (l + 2) s (block q₀ t l) 0 := by
      unfold down
      rw [ite_eq_left (by omega)]
      have := H.block_pos 0
      have := H.A1
      positivity
    have h2 : (1 : ℝ) ≤ side A q₀ t l := by exact_mod_cast H.side_pos
    linarith
  | succ i =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    have h1 := H.upper_pos i
    have h2 : (0 : ℝ) ≤ down A (l + 2) s (block q₀ t l) (i + 1) := by positivity
    linarith

/-- `temp` as a sum over the levels above and below. -/
theorem temp_level (x : Fin (side A q₀ t l * side A q₀ t l) ×
    (Σ j : Fin (l + 2), Fin (A ^ (j : ℕ)))) : temp (G A q₀ t l s) (.inl x) =
      down A (l + 2) s (block q₀ t l) x.2.1 * (deg A q₀ t l s (x.2.1 + 1))⁻¹ +
      up A (block q₀ t l) ((rook (side A q₀ t l)).degree x.1) x.2.1 *
        (deg A q₀ t l s (x.2.1 - 1))⁻¹ := by
  unfold temp
  rw [Finset.sum_congr rfl fun u _ => by rw [H.degree_eq u]]
  exact sum_level H.dvd x fun j => (deg A q₀ t l s j)⁻¹

/-- Outside the root the weight drifts away, on the levels `1, …, l + 1`. -/
theorem outside_level (x : Fin (side A q₀ t l * side A q₀ t l) ×
    (Σ j : Fin (l + 2), Fin (A ^ (j : ℕ)))) (hx : (x.2.1 : ℕ) ≠ 0) :
    2 * nbrMean (G A q₀ t l s) (fun v => ((A : ℝ) * q₀) ^ (l + 2 - lev v)) (.inl x) +
      (6 * (A : ℝ))⁻¹ * ((A : ℝ) * q₀) ^ (l + 2 - (x.2.1 : ℕ)) ≤
      temp (G A q₀ t l s) (.inl x) * ((A : ℝ) * q₀) ^ (l + 2 - (x.2.1 : ℕ)) := by
  obtain ⟨i, hi⟩ : ∃ i, (x.2.1 : ℕ) = i + 1 := ⟨(x.2.1 : ℕ) - 1, by omega⟩
  have hil : i ≤ l := by
    have := x.2.1.2
    omega
  have hA := H.A_pos
  have hw := H.w_pos
  have hq := H.q_ge
  have hP := H.upper_pos i
  set w : ℝ := (A : ℝ) * q₀ with hwdef
  set P : ℝ := (A : ℝ) ^ i * block q₀ t l i with hPdef
  have hup : (up A (block q₀ t l) ((rook (side A q₀ t l)).degree x.1) (i + 1) : ℝ) = P := by
    unfold up
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, hPdef]
    push_cast
    ring
  have e1 : l + 2 - (i + 1) = (l - i) + 1 := by omega
  have e2 : l + 2 - (i + 1 + 1) = l - i := by omega
  have e3 : l + 2 - i = (l - i) + 2 := by omega
  set W : ℝ := w ^ (l - i) with hW
  have hW0 : 0 < W := by positivity
  -- the temperature
  have h1 : (3 * (A : ℝ))⁻¹ ≤ temp (G A q₀ t l s) (.inl x) := by
    rw [H.temp_level x, hi, hup, Nat.add_sub_cancel]
    have h2 : 0 ≤ (down A (l + 2) s (block q₀ t l) (i + 1) : ℝ) *
        (deg A q₀ t l s (i + 1 + 1))⁻¹ := by
      refine mul_nonneg (by positivity) (inv_nonneg.2 ?_)
      rcases Nat.lt_or_ge (i + 1) (l + 1) with h3 | h3
      · exact (H.deg_pos (by omega)).le
      · unfold deg
        rw [ite_eq_right (by omega)]
        positivity
    have h3 : (3 * (A : ℝ))⁻¹ ≤ P * (deg A q₀ t l s i)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (H.deg_pos (by omega)), inv_mul_le_iff₀ (by positivity)]
      exact H.deg_le hil
    linarith
  -- the mean over the neighbours
  have h2 : nbrMean (G A q₀ t l s) (fun v => w ^ (l + 2 - lev v)) (.inl x) ≤ 2 * W := by
    unfold nbrMean
    have hd : (0 : ℝ) < (G A q₀ t l s).degree (.inl x) := by
      rw [H.degree_eq]
      change 0 < deg A q₀ t l s (x.2.1 : ℕ)
      rw [hi]
      exact H.deg_pos (by omega)
    rw [← div_eq_mul_inv, div_le_iff₀ hd, sum_level H.dvd x (fun j => w ^ (l + 2 - j)),
      degree_level H.dvd, hi, hup, Nat.add_sub_cancel, e2, e3, pow_add, ← hW]
    have h3 := mul_le_mul_of_nonneg_right (H.down_ge hil) hW0.le
    have h4 := mul_pos hP hW0
    linarith
  rw [hi, e1, pow_succ, ← hW]
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_pos hW0 hw).le
  have h4 : (3 * (A : ℝ))⁻¹ * (W * w) = q₀ / 3 * W := by
    rw [hwdef]
    field_simp
  have h5 : (6 * (A : ℝ))⁻¹ * (W * w) = q₀ / 6 * W := by
    rw [hwdef]
    field_simp
  rw [h4] at h3
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_right hq hW0.le
  linarith

/-- The same in the sink. -/
theorem outside_sink (y : Fin s) :
    2 * nbrMean (G A q₀ t l s) (fun v => ((A : ℝ) * q₀) ^ (l + 2 - lev v)) (.inr y) +
      (6 * (A : ℝ))⁻¹ * 1 ≤ temp (G A q₀ t l s) (.inr y) * 1 := by
  have hA := H.A_ge
  have hw := H.w_ge
  have hP := H.upper_pos l
  have hside : (0 : ℝ) < side A q₀ t l := by exact_mod_cast H.side_pos
  have hn : (0 : ℝ) < (side A q₀ t l * side A q₀ t l : ℕ) * (A : ℝ) ^ (l + 1) := by
    push_cast
    positivity
  have h1 : nbrMean (G A q₀ t l s) (fun v => ((A : ℝ) * q₀) ^ (l + 2 - lev v)) (.inr y) =
      A * q₀ := by
    unfold nbrMean
    rw [sum_sink (by omega) y (fun j => ((A : ℝ) * q₀) ^ (l + 2 - j)), degree_sink (by omega)]
    have e1 : l + 2 - (l + 2 - 1) = 1 := by omega
    have e2 : l + 2 - 1 = l + 1 := by omega
    rw [e1, e2, pow_one]
    field_simp
  have h2 : 3 * ((A : ℝ) * q₀) ≤ temp (G A q₀ t l s) (.inr y) := by
    unfold temp
    rw [Finset.sum_congr rfl fun u _ => by rw [H.degree_eq u],
      sum_sink (by omega) y (fun j => (deg A q₀ t l s j)⁻¹)]
    have e2 : l + 2 - 1 = l + 1 := by omega
    rw [e2]
    have h3 : deg A q₀ t l s (l + 1) = s + (A : ℝ) ^ l * block q₀ t l l := by
      unfold deg down
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.add_sub_cancel]
    rw [h3, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast H.s_le
  rw [h1]
  have h3 : (6 * (A : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith

/-- At the root the weight does not grow by much. -/
theorem inside_root {a : ℝ} (ha : 48 ≤ a * (A * q₀))
    (x : Fin (side A q₀ t l * side A q₀ t l) × (Σ j : Fin (l + 2), Fin (A ^ (j : ℕ))))
    (hx : (x.2.1 : ℕ) = 0) :
    nbrMean (G A q₀ t l s) (fun v => ((A : ℝ) * q₀) ^ (l + 2 - lev v)) (.inl x) ≤
      temp (G A q₀ t l s) (.inl x) * ((A : ℝ) * q₀) ^ (l + 2) +
        1 / 6 * a / 8 * ((A : ℝ) * q₀) ^ (l + 2) := by
  have hw := H.w_pos
  have hD := H.deg_pos (i := 0) (by omega)
  have hD1 := H.deg_pos (i := 1) (by have := H.l1; omega)
  have hside : (1 : ℝ) ≤ side A q₀ t l := by exact_mod_cast H.side_pos
  have hup : (up A (block q₀ t l) ((rook (side A q₀ t l)).degree x.1) 0 : ℝ) =
      2 * ((side A q₀ t l : ℝ) - 1) := by
    unfold up
    rw [ite_eq_left rfl]
    exact rook_degree x.1
  have hdeg : ((G A q₀ t l s).degree (.inl x) : ℝ) = deg A q₀ t l s 0 := by
    rw [H.degree_eq]
    change deg A q₀ t l s (x.2.1 : ℕ) = _
    rw [hx]
  have hdeg' : deg A q₀ t l s 0 = down A (l + 2) s (block q₀ t l) 0 +
      2 * ((side A q₀ t l : ℝ) - 1) := by
    unfold deg
    rw [ite_eq_left (by omega), ite_eq_left rfl]
  unfold nbrMean
  rw [hdeg, sum_level H.dvd x (fun j => ((A : ℝ) * q₀) ^ (l + 2 - j)), H.temp_level x, hx, hup]
  simp only [zero_add, Nat.zero_sub, Nat.sub_zero]
  have e1 : l + 2 - 1 = l + 1 := by omega
  rw [e1]
  set w : ℝ := (A : ℝ) * q₀ with hwdef
  set D : ℝ := deg A q₀ t l s 0 with hDdef
  set d : ℝ := (down A (l + 2) s (block q₀ t l) 0 : ℝ) with hd
  set c : ℝ := 2 * ((side A q₀ t l : ℝ) - 1) with hc
  have hc0 : 0 ≤ c := by linarith
  have hd0 : 0 ≤ d := by positivity
  have h1 : (d * w ^ (l + 1) + c * w ^ (l + 2)) * D⁻¹ =
      d * D⁻¹ * w ^ (l + 1) + c * D⁻¹ * w ^ (l + 2) := by ring
  have h2 : d * D⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hD]
    linarith
  have h3 : w ^ (l + 1) ≤ 1 / 6 * a / 8 * w ^ (l + 2) := by
    have h4 := mul_le_mul_of_nonneg_right ha (pow_pos hw (l + 1)).le
    rw [pow_succ w (l + 1)]
    linarith
  have h4 := mul_le_mul_of_nonneg_right h2 (pow_pos hw (l + 1)).le
  have h5 : 0 ≤ d * (deg A q₀ t l s 1)⁻¹ * w ^ (l + 2) :=
    mul_nonneg (mul_nonneg hd0 (inv_nonneg.2 hD1.le)) (pow_pos hw _).le
  rw [h1]
  linarith

/-- Little offspring comes back to the root. -/
theorem inflow_root (v : Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s) (hv : lev v = 0) :
    ∑ u ∈ (univ.filter fun v => lev v = 0)ᶜ with (G A q₀ t l s).Adj u v,
      ((G A q₀ t l s).degree u : ℝ)⁻¹ ≤ ((A : ℝ) * q₀ ^ 2)⁻¹ := by
  have hl := H.l1
  have hA := H.A_pos
  have hq := H.q_ge
  rcases v with x | y
  swap
  · have h1 : l + 2 = 0 := hv
    omega
  have hx : (x.2.1 : ℕ) = 0 := hv
  have h1 : ∑ u ∈ (univ.filter fun v => lev v = 0)ᶜ with (G A q₀ t l s).Adj u (.inl x),
      ((G A q₀ t l s).degree u : ℝ)⁻¹ = ∑ u ∈ (G A q₀ t l s).neighborFinset (.inl x),
        (fun j => if j = 0 then 0 else (deg A q₀ t l s j)⁻¹) (lev u) := by
    have h2 : ∀ u, (fun j => if j = 0 then 0 else (deg A q₀ t l s j)⁻¹) (lev u) =
        if lev u = 0 then 0 else ((G A q₀ t l s).degree u : ℝ)⁻¹ := by
      intro u
      rw [H.degree_eq]
    rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp [SimpleGraph.adj_comm, and_comm]
  rw [h1, sum_level H.dvd x (fun j => if j = 0 then 0 else (deg A q₀ t l s j)⁻¹), hx]
  simp only [zero_add, Nat.zero_sub, one_ne_zero, ite_false, ite_true, mul_zero, add_zero]
  have h2 : (down A (l + 2) s (block q₀ t l) 0 : ℝ) = A * unit q₀ t l := by
    unfold down block
    rw [ite_eq_left (by omega)]
    push_cast
    ring
  have h3 : (A : ℝ) * q₀ ^ 2 * (A * unit q₀ t l) ≤ deg A q₀ t l s 1 := by
    unfold deg down block
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right one_ne_zero]
    push_cast
    have h4 : (0 : ℝ) ≤ (A : ℝ) ^ (1 - 1) * (unit q₀ t l * ((q₀ : ℝ) ^ 2) ^ (1 - 1)) := by
      positivity
    linarith
  have hu : (0 : ℝ) < unit q₀ t l := by exact_mod_cast H.unit_pos
  have hq0 : (0 : ℝ) < q₀ := by linarith
  rw [h2, ← div_eq_mul_inv, div_le_iff₀ (H.deg_pos (by omega)), inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  linarith

theorem lev_atRoot (p : Fin (side A q₀ t l * side A q₀ t l)) :
    lev (Tower.atRoot (s := s) H.A1 (by omega : 0 < l + 2) p) = 0 := rfl

omit H in
theorem atRoot_injective {n : ℕ} (hA : 0 < A) (hL : 0 < l + 2) :
    Function.Injective (Tower.atRoot (n := n) (s := s) hA hL) := by
  intro p p' h
  exact (Prod.mk.inj (Sum.inl.inj h)).1

omit H in
theorem adj_atRoot {n : ℕ} (b : ℕ → ℕ) (Γ : SimpleGraph (Fin n)) (hA : 0 < A) (hL : 0 < l + 2)
    (p p' : Fin n) : (graph A (l + 2) s b Γ).Adj (Tower.atRoot hA hL p) (Tower.atRoot hA hL p') ↔
      Γ.Adj p p' := by
  constructor
  · rintro (h | h | h)
    · exact absurd h.1 (by norm_num)
    · exact absurd h.1 (by norm_num)
    · exact h.2.2
  · exact fun h => .inr (.inr ⟨rfl, rfl, h⟩)

/-- **The root is well connected.** -/
theorem spread_root (X : Finset (Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s)) :
    1 / 6 * min (#((univ.filter fun v => lev v = 0) ∩ X) : ℝ)
      #((univ.filter fun v => lev v = 0) \ X) ≤
      flow (G A q₀ t l s) (fun _ => 1) ((univ.filter fun v => lev v = 0) ∩ X)
        ((univ.filter fun v => lev v = 0) \ X) := by
  have hA := H.A1
  have hL : 0 < l + 2 := by omega
  have hm1 : (1 : ℝ) ≤ side A q₀ t l := by exact_mod_cast H.side_pos
  set ρ : Fin (side A q₀ t l * side A q₀ t l) →
    Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s := Tower.atRoot hA hL with hρ
  have hinj : Function.Injective ρ := atRoot_injective hA hL
  set S : Finset (Fin (side A q₀ t l * side A q₀ t l)) := univ.filter fun p => ρ p ∈ X with hS
  have e1 : (univ.filter fun v : Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s =>
      lev v = 0) ∩ X = S.image ρ := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hS]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, rfl⟩ := Tower.exists_atRoot hA hL v h1
      exact ⟨p, h2, rfl⟩
    · rintro ⟨p, h1, rfl⟩
      exact ⟨rfl, h1⟩
  have e2 : (univ.filter fun v : Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s =>
      lev v = 0) \ X = Sᶜ.image ρ := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hS,
      Finset.mem_compl]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, rfl⟩ := Tower.exists_atRoot hA hL v h1
      exact ⟨p, h2, rfl⟩
    · rintro ⟨p, h1, rfl⟩
      exact ⟨rfl, h1⟩
  have hD := H.deg_pos (i := 0) (by omega)
  have hDle : deg A q₀ t l s 0 ≤ 3 * side A q₀ t l := by
    have := H.deg_le (i := 0) (by omega)
    refine this.trans_eq ?_
    unfold side block
    push_cast
    ring
  have e3 : flow (G A q₀ t l s) (fun _ => 1) (S.image ρ) (Sᶜ.image ρ) =
      (deg A q₀ t l s 0)⁻¹ * ∑ p' ∈ Sᶜ, ∑ p ∈ S with (rook (side A q₀ t l)).Adj p p', (1 : ℝ) := by
    unfold flow
    rw [Finset.sum_image fun a _ b _ h => hinj h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    have h1 : ((S.image ρ).filter fun u => (G A q₀ t l s).Adj u (ρ p')) =
        (S.filter fun p => (rook (side A q₀ t l)).Adj p p').image ρ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, h2, rfl⟩, h3⟩
        exact ⟨p, ⟨h2, (adj_atRoot _ _ hA hL p p').1 h3⟩, rfl⟩
      · rintro ⟨p, ⟨h2, h3⟩, rfl⟩
        exact ⟨⟨p, h2, rfl⟩, (adj_atRoot _ _ hA hL p p').2 h3⟩
    rw [mul_one, h1, Finset.sum_image fun a _ b _ h => hinj h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [H.degree_eq, mul_one]
    rfl
  rw [e1, e2, e3, Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj,
    inv_mul_eq_div, le_div_iff₀ hD]
  have h1 := rook_spread S
  have h2 : (#S : ℝ) + #Sᶜ = side A q₀ t l * side A q₀ t l := by
    have : #S + #Sᶜ = side A q₀ t l * side A q₀ t l := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    exact_mod_cast this
  set E : ℝ := ∑ p' ∈ Sᶜ, ∑ p ∈ S with (rook (side A q₀ t l)).Adj p p', (1 : ℝ)
  have h3 : min (#S : ℝ) #Sᶜ * (side A q₀ t l * side A q₀ t l) ≤ 2 * (#S * #Sᶜ) := by
    have a1 : (0 : ℝ) ≤ #S := by positivity
    have a2 : (0 : ℝ) ≤ #Sᶜ := by positivity
    rcases le_total (#S : ℝ) #Sᶜ with h4 | h4
    · rw [min_eq_left h4, ← h2]
      nlinarith
    · rw [min_eq_right h4, ← h2]
      nlinarith
  have h4 : 0 ≤ min (#S : ℝ) #Sᶜ := le_min (by positivity) (by positivity)
  have h5 : min (#S : ℝ) #Sᶜ * side A q₀ t l ≤ 2 * E := by
    have h6 : side A q₀ t l * (min (#S : ℝ) #Sᶜ * side A q₀ t l) ≤ side A q₀ t l * (2 * E) := by
      linarith
    exact le_of_mul_le_mul_left h6 (by linarith)
  have h6 := mul_le_mul_of_nonneg_left hDle h4
  linarith

theorem sink_pos : 0 < s := by
  refine lt_of_lt_of_le ?_ H.s_ge
  have h1 := H.A1
  have h2 := H.q24
  have h3 := H.block_pos l
  positivity

theorem connected : (G A q₀ t l s).Connected := by
  have hA := H.A1
  have hn : 0 < side A q₀ t l * side A q₀ t l := Nat.mul_pos H.side_pos H.side_pos
  let y₀ : Fin s := ⟨0, H.sink_pos⟩
  have h1 : ∀ d, ∀ x : Fin (side A q₀ t l * side A q₀ t l) ×
      (Σ j : Fin (l + 2), Fin (A ^ (j : ℕ))), (x.2.1 : ℕ) + 1 + d = l + 2 →
      (G A q₀ t l s).Reachable (.inl x) (.inr y₀) := by
    intro d
    induction d with
    | zero =>
      intro x hx
      exact SimpleGraph.Adj.reachable (show (x.2.1 : ℕ) + 1 = l + 2 by omega)
    | succ d ih =>
      rintro ⟨p, ⟨⟨i, hi⟩, k⟩⟩ hx
      have hx' : i + 1 + (d + 1) = l + 2 := hx
      have h2 := ih (p, ⟨⟨i + 1, by omega⟩, ⟨0, by positivity⟩⟩) (by
        change i + 1 + 1 + d = l + 2
        omega)
      refine (SimpleGraph.Adj.reachable ?_).trans h2
      exact .inl ⟨rfl, rfl⟩
  have h2 : ∀ v, (G A q₀ t l s).Reachable v (.inr y₀) := by
    rintro (x | y)
    · have := x.2.1.2
      exact h1 (l + 1 - x.2.1) x (by omega)
    · let x : Fin (side A q₀ t l * side A q₀ t l) × (Σ j : Fin (l + 2), Fin (A ^ (j : ℕ))) :=
        (⟨0, hn⟩, ⟨⟨l + 1, by omega⟩, ⟨0, by positivity⟩⟩)
      have hx' : (G A q₀ t l s).Adj (.inr y) (.inl x) := rfl
      exact hx'.reachable.trans (h1 0 x rfl)
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (h2 u).trans (h2 v).symm, ⟨.inr y₀⟩⟩

/-- **The graph satisfies the conditions of the general bound.** -/
theorem core {a : ℝ} (ha : 48 ≤ a * (A * q₀)) : Core (G A q₀ t l s) a (1 / 6) (6 * (A : ℝ))⁻¹
    ((A : ℝ) * q₀ ^ 2)⁻¹ (univ.filter fun v => lev v = 0)
    (fun v => ((A : ℝ) * q₀) ^ (l + 2 - lev v)) (((A : ℝ) * q₀) ^ (l + 2)) where
  nonempty := ⟨Tower.atRoot H.A1 (by omega) ⟨0, Nat.mul_pos H.side_pos H.side_pos⟩,
    Finset.mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  one_le v := one_le_pow₀ (by linarith [H.w_ge])
  le_top v := pow_le_pow_right₀ (by linarith [H.w_ge]) (Nat.sub_le _ _)
  root v hv := by
    have h1 : lev v = 0 := (Finset.mem_filter.1 hv).2
    change ((A : ℝ) * q₀) ^ (l + 2 - lev v) = _
    rw [h1, Nat.sub_zero]
  outside v hv := by
    have h1 : lev v ≠ 0 := fun h => hv (Finset.mem_filter.2 ⟨mem_univ _, h⟩)
    rcases v with x | y
    · exact H.outside_level x h1
    · have h2 := H.outside_sink y
      have h3 : ((A : ℝ) * q₀) ^ (l + 2 - lev (.inr y :
          Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s)) = 1 := by
        change ((A : ℝ) * q₀) ^ (l + 2 - (l + 2)) = 1
        rw [Nat.sub_self, pow_zero]
      rw [h3]
      exact h2
  inside v hv := by
    have h1 : lev v = 0 := (Finset.mem_filter.1 hv).2
    rcases v with x | y
    · exact H.inside_root ha x h1
    · have h2 : l + 2 = 0 := h1
      omega
  degree u hu v hv := by
    have h1 := H.degree_eq u
    have h2 := H.degree_eq v
    rw [(Finset.mem_filter.1 hu).2] at h1
    rw [(Finset.mem_filter.1 hv).2] at h2
    exact_mod_cast h1.trans h2.symm
  spread X := H.spread_root X
  inflow v hv := H.inflow_root v (Finset.mem_filter.1 hv).2

omit H in
/-- The root has `m * m` vertices. -/
theorem card_root : #(univ.filter fun v : Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s =>
    lev v = 0) = side A q₀ t l * side A q₀ t l := by
  have h1 := sum_all (A := A) (n := side A q₀ t l * side A q₀ t l) (L := l + 2) (s := s)
    (fun j => if j = 0 then 1 else 0)
  rw [Finset.sum_boole] at h1
  have h2 : ∀ j ∈ range (l + 2), (A : ℝ) ^ j * (if j = 0 then (1 : ℝ) else 0) =
      if j = 0 then 1 else 0 := by
    intro j _
    split_ifs with h
    · rw [h]
      simp
    · simp
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)),
    ite_eq_right (by omega), mul_one, mul_zero, add_zero] at h1
  exact_mod_cast h1

/-- All vertices together weigh at most three times as much as the root. -/
theorem weight_le : ∑ v : Vert A (side A q₀ t l * side A q₀ t l) (l + 2) s,
    ((A : ℝ) * q₀) ^ (l + 2 - lev v) ≤
      3 * (side A q₀ t l * side A q₀ t l : ℕ) * ((A : ℝ) * q₀) ^ (l + 2) := by
  have hA := H.A_ge
  have hA0 := H.A_pos
  have hq := H.q_ge
  have hw := H.w_ge
  have hw0 := H.w_pos
  rw [sum_all (fun j => ((A : ℝ) * q₀) ^ (l + 2 - j)), Nat.sub_self, pow_zero, mul_one]
  set w : ℝ := (A : ℝ) * q₀ with hwdef
  set n : ℕ := side A q₀ t l * side A q₀ t l with hn
  have hAw : 2 * (A : ℝ) ≤ w := by nlinarith
  have h1 : ∀ j ∈ range (l + 2), (A : ℝ) ^ j * w ^ (l + 2 - j) ≤ w ^ (l + 2) * (1 / 2) ^ j := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h2 : w ^ (l + 2) = w ^ j * w ^ (l + 2 - j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2, mul_right_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0.le (by linarith) _) (by positivity)
  have h3 : ∀ k : ℕ, ∑ j ∈ range k, (1 / 2 : ℝ) ^ j ≤ 2 - 2 * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have h4 : ∑ j ∈ range (l + 2), (A : ℝ) ^ j * w ^ (l + 2 - j) ≤ w ^ (l + 2) * 2 := by
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((h3 _).trans ?_) (by positivity)
    have : (0 : ℝ) < (1 / 2) ^ (l + 2) := by positivity
    linarith
  have h5 : (s : ℝ) ≤ n * w ^ (l + 2) := by
    have h6 : 3 * w * (s + (A : ℝ) ^ l * block q₀ t l l) ≤ n * (A : ℝ) ^ (l + 1) := by
      rw [hwdef]
      exact_mod_cast H.s_le
    have h7 := H.upper_pos l
    have h8 : (s : ℝ) ≤ n * (A : ℝ) ^ (l + 1) := by
      have h9 : (0 : ℝ) ≤ s := by positivity
      nlinarith
    refine h8.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc (A : ℝ) ^ (l + 1) ≤ w ^ (l + 1) := pow_le_pow_left₀ hA0.le (by linarith) _
      _ ≤ w ^ (l + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h6 := mul_le_mul_of_nonneg_left h4 hn0
  linarith

end Good

end Fixation.Rook

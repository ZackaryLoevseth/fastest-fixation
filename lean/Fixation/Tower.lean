import Fixation.Root

/-!
A family of graphs for which the absorption time is of order `N`.

The vertices are arranged in levels `0, 1, …, L`.  A vertex below level `L` has a position `p < n`,
and level `j < L` has `A ^ j` vertices at each position.  Level 0 is the root, level `L - 1` is the
bulk, and level `L` is the sink with `s` vertices.
* A vertex of level `j` and one of level `j + 1 < L` are adjacent when their positions lie in the
  same block of length `q ^ j`.
* Every vertex of the bulk is adjacent to every vertex of the sink.
* The root is a path: consecutive positions are adjacent.

So almost all offspring moves away from the root, towards the sink, where it is replaced at once.
-/

open Finset

namespace Fixation.Tower

/-- The vertices: positions and levels below `L`, and the sink. -/
abbrev Vert (A n L s : ℕ) : Type := (Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ)))) ⊕ Fin s

variable {A n L s : ℕ}

/-- The level of a vertex. -/
def lev : Vert A n L s → ℕ
  | .inl x => x.2.1
  | .inr _ => L

/-- When a vertex with position `p` on level `i` is joined to one with position `p'` on level
`j`. -/
def Link (q p i p' j : ℕ) : Prop :=
  (i + 1 = j ∧ p / q ^ i = p' / q ^ i) ∨ (j + 1 = i ∧ p / q ^ j = p' / q ^ j) ∨
    (i = 0 ∧ j = 0 ∧ (p + 1 = p' ∨ p' + 1 = p))

instance (q p i p' j : ℕ) : Decidable (Link q p i p' j) := by
  unfold Link
  infer_instance

theorem Link.symm {q p i p' j : ℕ} (h : Link q p i p' j) : Link q p' j p i := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact .inr (.inl ⟨h1, h2.symm⟩)
  · exact .inl ⟨h1, h2.symm⟩
  · exact .inr (.inr ⟨h2, h1, h3.symm⟩)

theorem not_link_self {q p i : ℕ} : ¬ Link q p i p i := by
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h | h⟩) <;> omega

/-- Adjacency. -/
def Joined (q : ℕ) : Vert A n L s → Vert A n L s → Prop
  | .inl x, .inl y => Link q x.1 x.2.1 y.1 y.2.1
  | .inl x, .inr _ => (x.2.1 : ℕ) + 1 = L
  | .inr _, .inl y => (y.2.1 : ℕ) + 1 = L
  | .inr _, .inr _ => False

variable (A n L s) in
/-- **The graph.** -/
def graph (q : ℕ) : SimpleGraph (Vert A n L s) where
  Adj := Joined q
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

noncomputable instance (q : ℕ) : DecidableRel (graph A n L s q).Adj := Classical.decRel _

/-! ### Counting positions -/

/-- A block of length `b` has `b` positions. -/
theorem card_block {b : ℕ} (hb : 0 < b) (hbn : b ∣ n) {p : ℕ} (hp : p < n) :
    #{p' : Fin n | p / b = (p' : ℕ) / b} = b := by
  have h1 : ({p' : Fin n | p / b = (p' : ℕ) / b} : Finset (Fin n)).map Fin.valEmbedding =
      Finset.Ico (p / b * b) (p / b * b + b) := by
    obtain ⟨m, rfl⟩ := hbn
    have h2 : p / b < m := Nat.div_lt_of_lt_mul hp
    have h3 : p / b * b + b ≤ b * m := by
      calc p / b * b + b = b * (p / b + 1) := by ring
        _ ≤ b * m := Nat.mul_le_mul_left b h2
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨p', h4, rfl⟩
      rw [h4]
      exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hb⟩
    · rintro ⟨h4, h5⟩
      refine ⟨⟨x, h5.trans_le h3⟩, ?_, rfl⟩
      exact ((Nat.div_eq_iff hb).2 ⟨h4, by omega⟩).symm
  rw [← Finset.card_map Fin.valEmbedding, h1, Nat.card_Ico]
  omega

/-- The number of neighbours of position `p` on the path. -/
def ends (n p : ℕ) : ℕ := #{p' : Fin n | p + 1 = (p' : ℕ) ∨ (p' : ℕ) + 1 = p}

theorem ends_le (p : ℕ) : ends n p ≤ 2 := by
  unfold ends
  rw [← Finset.card_map Fin.valEmbedding]
  refine (Finset.card_le_card (t := {p + 1, p - 1}) ?_).trans (Finset.card_le_two)
  intro x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_insert, Finset.mem_singleton]
  rintro ⟨p', h | h, rfl⟩ <;> omega

/-- The number of positions on level `j` that are joined to position `p` on level `i`. -/
theorem card_link {q : ℕ} (hq : 0 < q) (hqn : q ^ (L - 1) ∣ n) {p i j : ℕ} (hp : p < n) (hi : i < L)
    (hj : j < L) : #{p' : Fin n | Link q p i p' j} =
      (if j = i + 1 then q ^ i else 0) + (if j + 1 = i then q ^ j else 0) +
        (if j = 0 ∧ i = 0 then ends n p else 0) := by
  have hd : ∀ k, k + 1 < L + 1 → q ^ k ∣ n := fun k hk => (pow_dvd_pow q (by omega)).trans hqn
  by_cases h1 : j = i + 1
  · have h2 : ¬ j + 1 = i := by omega
    have h3 : ¬ (j = 0 ∧ i = 0) := by omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero,
      ← card_block (pow_pos hq i) (hd i (by omega)) hp]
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
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, add_zero, zero_add,
        ← card_block (pow_pos hq j) (hd j (by omega)) hp]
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
      · unfold ends
        congr 1
        ext p'
        rw [Finset.mem_filter, Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro (h | h | h)
          · omega
          · omega
          · exact h.2.2
        · exact fun h => .inr (.inr ⟨h3.2, h3.1, h⟩)
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro p' - (h | h | h) <;> omega

/-! ### Sums over neighbours -/

variable {q : ℕ}

theorem sum_nbrs (v : Vert A n L s) (f : Vert A n L s → ℝ) :
    ∑ u ∈ (graph A n L s q).neighborFinset v, f u =
      ∑ u, if (graph A n L s q).Adj v u then f u else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp

/-- The number of neighbours one level further down. -/
def down (q A L s i : ℕ) : ℕ := if i + 1 < L then A * (A * q) ^ i else s

/-- The sum over the neighbours of a vertex below level `L` of a function of the level. -/
theorem sum_level (hq : 0 < q) (hqn : q ^ (L - 1) ∣ n)
    (x : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ))))
    (g : ℕ → ℝ) :
    ∑ u ∈ (graph A n L s q).neighborFinset (.inl x), g (lev u) =
      down q A L s x.2.1 * g (x.2.1 + 1) + (if (x.2.1 : ℕ) = 0 then ends n x.1 * g 0 else
        ((A * q) ^ ((x.2.1 : ℕ) - 1) : ℕ) * g (x.2.1 - 1)) := by
  obtain ⟨p, ⟨i, hi⟩, k⟩ := x
  rw [sum_nbrs, Fintype.sum_sum_type]
  have h1 : ∑ y : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ))),
      (if (graph A n L s q).Adj (.inl (p, ⟨⟨i, hi⟩, k⟩)) (.inl y) then
        g (lev (.inl y : Vert A n L s)) else 0) =
      ∑ j ∈ range L, (A ^ j : ℝ) * (((if j = i + 1 then q ^ i else 0) +
        (if j + 1 = i then q ^ j else 0) + (if j = 0 ∧ i = 0 then ends n p else 0) : ℕ) * g j) := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
      (fun j => (A ^ j : ℝ) * (((if j = i + 1 then q ^ i else 0) +
        (if j + 1 = i then q ^ j else 0) + (if j = 0 ∧ i = 0 then ends n p else 0) : ℕ) * g j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ k' : Fin (A ^ (j : ℕ)), ∑ p' : Fin n,
        (if (graph A n L s q).Adj (.inl (p, ⟨⟨i, hi⟩, k⟩)) (.inl (p', ⟨j, k'⟩)) then
          g (lev (.inl (p', ⟨j, k'⟩) : Vert A n L s)) else 0) =
        (((if (j : ℕ) = i + 1 then q ^ i else 0) + (if (j : ℕ) + 1 = i then q ^ (j : ℕ) else 0) +
          (if (j : ℕ) = 0 ∧ i = 0 then ends n p else 0) : ℕ) : ℝ) * g j := by
      intro k'
      rw [← card_link hq hqn p.2 hi j.2, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p' _ => ?_
      exact if_congr Iff.rfl rfl rfl
    rw [Finset.sum_congr rfl fun k' _ => h2 k', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h3 : ∑ y : Fin s, (if (graph A n L s q).Adj (.inl (p, ⟨⟨i, hi⟩, k⟩)) (.inr y) then
      g (lev (.inr y : Vert A n L s)) else 0) = if i + 1 = L then (s : ℝ) * g L else 0 := by
    have h4 : ∀ y : Fin s, (if (graph A n L s q).Adj (.inl (p, ⟨⟨i, hi⟩, k⟩)) (.inr y) then
        g (lev (.inr y : Vert A n L s)) else 0) = if i + 1 = L then g L else 0 :=
      fun y => if_congr Iff.rfl rfl rfl
    rw [Finset.sum_congr rfl fun y _ => h4 y, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    split_ifs <;> ring
  rw [h1, h3]
  have h5 : ∀ j ∈ range L, (A ^ j : ℝ) * (((if j = i + 1 then q ^ i else 0) +
      (if j + 1 = i then q ^ j else 0) + (if j = 0 ∧ i = 0 then ends n p else 0) : ℕ) * g j) =
      (if j = i + 1 then (A ^ j : ℝ) * q ^ i * g j else 0) +
      (if j + 1 = i then (A * q : ℝ) ^ j * g j else 0) +
      (if j = 0 then (if i = 0 then ends n p * g 0 else 0) else 0) := by
    intro j _
    rw [mul_pow]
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
  have h6 : (if i + 1 < L then (A ^ (i + 1) : ℝ) * q ^ i * g (i + 1) else 0) +
      (if i + 1 = L then (s : ℝ) * g L else 0) = down q A L s i * g (i + 1) := by
    unfold down
    by_cases a1 : i + 1 < L
    · have a2 : ¬ i + 1 = L := by omega
      rw [ite_eq_left a1, ite_eq_right a2, ite_eq_left a1, add_zero]
      push_cast
      ring
    · have a2 : i + 1 = L := by omega
      rw [ite_eq_right a1, ite_eq_left a2, ite_eq_right a1, zero_add, a2]
  cases i with
  | zero =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Finset.sum_const_zero,
      ite_true]
    simp only [zero_add] at h6 ⊢
    linarith
  | succ i =>
    have h7 : ∑ j ∈ range L, (if j + 1 = i + 1 then (A * q : ℝ) ^ j * g j else 0) =
        (A * q : ℝ) ^ i * g i := by
      have h8 : ∀ j ∈ range L, (if j + 1 = i + 1 then (A * q : ℝ) ^ j * g j else 0) =
          if j = i then (A * q : ℝ) ^ j * g j else 0 := fun j _ => by
        simp only [Nat.add_right_cancel_iff]
      rw [Finset.sum_congr rfl h8, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]
    rw [h7]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    push_cast
    linarith

/-- The sum over the neighbours of a vertex of the sink. -/
theorem sum_sink (hL : 0 < L) (y : Fin s) (g : ℕ → ℝ) :
    ∑ u ∈ (graph A n L s q).neighborFinset (.inr y), g (lev u) = n * A ^ (L - 1) * g (L - 1) := by
  rw [sum_nbrs, Fintype.sum_sum_type]
  have h1 : ∑ x : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ))),
      (if (graph A n L s q).Adj (.inr y) (.inl x) then g (lev (.inl x : Vert A n L s)) else 0) =
      ∑ _p : Fin n, ∑ j ∈ range L, if j = L - 1 then (A ^ j : ℝ) * g j else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
      (fun j => if j = L - 1 then (A ^ j : ℝ) * g j else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ k : Fin (A ^ (j : ℕ)), (if (graph A n L s q).Adj (.inr y) (.inl (p, ⟨j, k⟩)) then
        g (lev (.inl (p, ⟨j, k⟩) : Vert A n L s)) else 0) = if (j : ℕ) = L - 1 then g j else 0 := by
      intro k
      refine if_congr ?_ rfl rfl
      change (j : ℕ) + 1 = L ↔ _
      omega
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have h3 : ∑ x : Fin s, (if (graph A n L s q).Adj (.inr y) (.inr x) then
      g (lev (.inr x : Vert A n L s)) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => ite_eq_right fun h => h
  rw [h1, h3, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]
  ring

/-- The sum over all vertices of a function of the level. -/
theorem sum_all (g : ℕ → ℝ) :
    ∑ v : Vert A n L s, g (lev v) = n * ∑ j ∈ range L, A ^ j * g j + s * g L := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∀ p : Fin n, ∑ y : Σ j : Fin L, Fin (A ^ (j : ℕ)),
      g (lev (.inl (p, y) : Vert A n L s)) = ∑ j ∈ range L, A ^ j * g j := by
    intro p
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun j => (A ^ j : ℝ) * g j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ k : Fin (A ^ (j : ℕ)), g (lev (.inl (p, ⟨j, k⟩) : Vert A n L s)) = g j :=
      fun _ => rfl
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have h3 : ∀ y : Fin s, g (lev (.inr y : Vert A n L s)) = g L := fun _ => rfl
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_congr rfl fun y _ => h3 y]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem card_vert : Fintype.card (Vert A n L s) = n * ∑ j ∈ range L, A ^ j + s := by
  have h := sum_all (A := A) (n := n) (L := L) (s := s) (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact_mod_cast h

/-! ### Degrees -/

theorem degree_level (hq : 0 < q) (hqn : q ^ (L - 1) ∣ n)
    (x : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ)))) :
    ((graph A n L s q).degree (.inl x) : ℝ) = down q A L s x.2.1 +
      (if (x.2.1 : ℕ) = 0 then (ends n x.1 : ℝ) else ((A * q) ^ ((x.2.1 : ℕ) - 1) : ℕ)) := by
  have h := sum_level hq hqn (s := s) x (fun _ => 1)
  simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    at h
  exact h

theorem degree_sink (hL : 0 < L) (y : Fin s) :
    ((graph A n L s q).degree (.inr y) : ℝ) = n * A ^ (L - 1) := by
  have h := sum_sink (A := A) (n := n) (q := q) hL y (fun _ => 1)
  simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    at h
  exact h

/-- The conditions on the numbers. -/
structure Good (r₀ w : ℝ) (A q L n m s : ℕ) : Prop where
  one_le : 1 ≤ r₀
  A2 : 2 ≤ A
  q2 : 2 ≤ q
  L2 : 2 ≤ L
  n_eq : n = q ^ (L - 1) * m
  w_eq : w = 4 * r₀ * (A + 2)
  w_sq : w ^ 2 ≤ A * (A * q)
  q_sq : q * q ≤ A
  s_ge : A * (A * q) ^ (L - 1) ≤ s
  s_le : s ≤ (A + 2) * (A * q) ^ (L - 1)
  m_ge : (A + 3) * (r₀ * w + 1) ≤ m

namespace Good

variable {r₀ w : ℝ} {m : ℕ} (H : Good r₀ w A q L n m s)
include H

theorem q0 : 0 < q := by have := H.q2; omega

theorem dvd : q ^ (L - 1) ∣ n := ⟨m, H.n_eq⟩

theorem down_ge {i : ℕ} (hi : i < L) : A * (A * q) ^ i ≤ down q A L s i := by
  unfold down
  split_ifs with h
  · exact le_rfl
  · have h1 : i = L - 1 := by omega
    rw [h1]
    exact H.s_ge

/-- Degrees on level `i < L - 1` are at most `(A + 2) (A q) ^ i`. -/
theorem degree_le {x : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ)))} (hx : (x.2.1 : ℕ) + 1 < L) :
    ((graph A n L s q).degree (.inl x) : ℝ) ≤ (A + 2) * (A * q : ℝ) ^ (x.2.1 : ℕ) := by
  rw [degree_level H.q0 H.dvd]
  have h1 : (down q A L s x.2.1 : ℝ) = A * (A * q : ℝ) ^ (x.2.1 : ℕ) := by
    unfold down
    rw [ite_eq_left hx]
    push_cast
    ring
  have hAq : (1 : ℝ) ≤ A * q := by
    have h2 : (2 : ℝ) ≤ A := by exact_mod_cast H.A2
    have h3 : (2 : ℝ) ≤ q := by exact_mod_cast H.q2
    nlinarith
  rw [h1]
  split_ifs with h
  · have h2 : (ends n x.1 : ℝ) ≤ 2 := by exact_mod_cast ends_le _
    rw [h]
    simp only [pow_zero, mul_one]
    linarith
  · have h2 : (A * q : ℝ) ^ ((x.2.1 : ℕ) - 1) ≤ (A * q : ℝ) ^ (x.2.1 : ℕ) :=
      pow_le_pow_right₀ hAq (by omega)
    have h3 : 0 ≤ (A * q : ℝ) ^ (x.2.1 : ℕ) := by positivity
    push_cast
    nlinarith

theorem A_ge : (2 : ℝ) ≤ A := by exact_mod_cast H.A2

theorem w_ge : 4 * (A : ℝ) + 8 ≤ w := by
  rw [H.w_eq]
  nlinarith [H.one_le, H.A_ge]

theorem w_pos : 0 < w := by linarith [H.w_ge, H.A_ge]

theorem Aq_pos : (0 : ℝ) < A * q := by
  have h2 := H.A_ge
  have h3 : (2 : ℝ) ≤ q := by exact_mod_cast H.q2
  positivity

/-- Every degree is positive. -/
theorem degree_pos (v : Vert A n L s) : 0 < (graph A n L s q).degree v := by
  have hA := H.A2
  have hq := H.q2
  have hL := H.L2
  rcases v with x | y
  · have h1 := degree_level H.q0 H.dvd (s := s) x
    have h2 : 0 < down q A L s x.2.1 := lt_of_lt_of_le (by positivity) (H.down_ge x.2.1.2)
    have h3 : (0 : ℝ) < (graph A n L s q).degree (.inl x) := by
      rw [h1]
      have h4 : (0 : ℝ) < down q A L s x.2.1 := by exact_mod_cast h2
      split_ifs <;> positivity
    exact_mod_cast h3
  · have h1 := degree_sink (A := A) (n := n) (q := q) (by omega : 0 < L) y
    have hm : (0 : ℝ) < m := lt_of_lt_of_le (by
      have := H.one_le; have := H.w_pos; positivity) H.m_ge
    have hn : 0 < n := by
      rw [H.n_eq]
      have : 0 < m := by exact_mod_cast hm
      positivity
    have h3 : (0 : ℝ) < (graph A n L s q).degree (.inr y) := by
      rw [h1]
      positivity
    exact_mod_cast h3

/-- A vertex on level `i + 1 < L` is replaced at rate at least `1 / (A + 2)`. -/
theorem le_temp_level {x : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ)))} (hx : (x.2.1 : ℕ) ≠ 0) :
    ((A : ℝ) + 2)⁻¹ ≤ temp (graph A n L s q) (.inl x) := by
  obtain ⟨i, hi⟩ : ∃ i, (x.2.1 : ℕ) = i + 1 := ⟨(x.2.1 : ℕ) - 1, by omega⟩
  have hiL : i + 1 < L := by
    rw [← hi]
    exact x.2.1.2
  have hAq := H.Aq_pos
  have hA := H.A_ge
  have h1 : ∀ u ∈ (graph A n L s q).neighborFinset (.inl x),
      (if lev u = i then ((A + 2) * (A * q : ℝ) ^ i)⁻¹ else 0) ≤
        ((graph A n L s q).degree u : ℝ)⁻¹ := by
    rintro (u | u) -
    · split_ifs with h
      · have h2 : (u.2.1 : ℕ) = i := h
        have h3 := H.degree_le (x := u) (by omega)
        rw [h2] at h3
        exact inv_anti₀ (by exact_mod_cast H.degree_pos _) h3
      · positivity
    · have h2 : ¬ lev (.inr u : Vert A n L s) = i := by
        change ¬ L = i
        omega
      rw [ite_eq_right h2]
      positivity
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [sum_level H.q0 H.dvd x (fun j => if j = i then ((A + 2) * (A * q : ℝ) ^ i)⁻¹ else 0)]
  rw [hi]
  simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true]
  rw [ite_eq_right (by omega)]
  push_cast
  rw [mul_zero, zero_add, mul_inv]
  have h4 : (A * q : ℝ) ^ i ≠ 0 := by positivity
  field_simp
  exact le_rfl

/-- The mean of `w ^ (L - level)` over the neighbours of a vertex on level `i + 1 < L`. -/
theorem nbrMean_level {x : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ)))} (hx : (x.2.1 : ℕ) ≠ 0) :
    r₀ * nbrMean (graph A n L s q) (fun v => w ^ (L - lev v)) (.inl x) ≤
      w ^ (L - (x.2.1 : ℕ)) / (2 * (A + 2)) := by
  obtain ⟨i, hi⟩ : ∃ i, (x.2.1 : ℕ) = i + 1 := ⟨(x.2.1 : ℕ) - 1, by omega⟩
  have hiL : i + 1 < L := by
    rw [← hi]
    exact x.2.1.2
  have hw := H.w_pos
  have hA := H.A_ge
  have hr := H.one_le
  have hAq := H.Aq_pos
  have hd : (0 : ℝ) < (graph A n L s q).degree (.inl x) := by exact_mod_cast H.degree_pos _
  unfold nbrMean
  rw [sum_level H.q0 H.dvd x (fun j => w ^ (L - j)), ← div_eq_mul_inv, ← mul_div_assoc,
    div_le_div_iff₀ hd (by positivity), degree_level H.q0 H.dvd x, hi]
  simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  push_cast
  have e1 : w ^ (L - i) = w * w ^ (L - (i + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  have e2 : w ^ (L - (i + 1)) = w * w ^ (L - (i + 1 + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  have h1 : (A : ℝ) * (A * q) ^ (i + 1) ≤ down q A L s (i + 1) := by
    exact_mod_cast H.down_ge hiL
  rw [e1, e2]
  set K : ℝ := (down q A L s (i + 1) : ℝ)
  set W : ℝ := w ^ (L - (i + 1 + 1))
  set P : ℝ := (A * q : ℝ) ^ i with hP
  have hP0 : 0 < P := by positivity
  have hW : 0 < W := by positivity
  have h2 : P * w ^ 2 ≤ K := by
    calc P * w ^ 2 ≤ P * (A * (A * q)) := mul_le_mul_of_nonneg_left H.w_sq hP0.le
      _ = A * (A * q) ^ (i + 1) := by rw [hP]; ring
      _ ≤ K := h1
  have h3 : r₀ * (2 * (A + 2)) = w / 2 := by rw [H.w_eq]; ring
  have h4 : r₀ * (K * W + P * (w * (w * W))) * (2 * (A + 2)) =
      w / 2 * W * (K + P * w ^ 2) := by
    calc _ = r₀ * (2 * (A + 2)) * (W * (K + P * w ^ 2)) := by ring
      _ = _ := by rw [h3]; ring
  rw [h4]
  have h5 : w / 2 * W * (K + P * w ^ 2) ≤ w / 2 * W * (2 * K) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine h5.trans ?_
  have h6 : 0 ≤ w * W * P := by positivity
  nlinarith

theorem m_pos : (0 : ℝ) < m := lt_of_lt_of_le (by
  have := H.one_le; have := H.w_pos; positivity) H.m_ge

theorem A_le_m : (A : ℝ) + 3 ≤ m := by
  have h1 := H.one_le
  have h2 := H.w_pos
  have h3 : 0 ≤ ((A : ℝ) + 3) * (r₀ * w) := by positivity
  linarith [H.m_ge]

theorem n_pos : 0 < n := by
  have h1 : 0 < m := by exact_mod_cast H.m_pos
  have h2 := H.q0
  rw [H.n_eq]
  positivity

theorem s_pos : 0 < s := by
  have h1 := H.A2
  have h2 := H.q0
  exact lt_of_lt_of_le (by positivity) H.s_ge

/-- The bulk has `m (A q) ^ (L - 1)` vertices. -/
theorem bulk : (n * A ^ (L - 1) : ℝ) = m * (A * q : ℝ) ^ (L - 1) := by
  rw [H.n_eq]
  push_cast
  ring

/-- In the sink the mean of `w ^ (L - level)` over the neighbours is `w`. -/
theorem nbrMean_sink (y : Fin s) :
    nbrMean (graph A n L s q) (fun v => w ^ (L - lev v)) (.inr y) = w := by
  have hL := H.L2
  have hd : (0 : ℝ) < (graph A n L s q).degree (.inr y) := by exact_mod_cast H.degree_pos _
  unfold nbrMean
  rw [sum_sink (by omega) y (fun j => w ^ (L - j)), ← div_eq_mul_inv, div_eq_iff hd.ne',
    degree_sink (by omega)]
  have h1 : L - (L - 1) = 1 := by omega
  rw [h1]
  ring

/-- The sink is hot. -/
theorem le_temp_sink (y : Fin s) : r₀ * w + 1 ≤ temp (graph A n L s q) (.inr y) := by
  have hL := H.L2
  have hAq := H.Aq_pos
  have hA := H.A_ge
  have h1 : ∀ u ∈ (graph A n L s q).neighborFinset (.inr y),
      (if lev u = L - 1 then ((A + 3) * (A * q : ℝ) ^ (L - 1))⁻¹ else 0) ≤
        ((graph A n L s q).degree u : ℝ)⁻¹ := by
    rintro (u | u) -
    · split_ifs with h
      · have h2 : (u.2.1 : ℕ) = L - 1 := h
        refine inv_anti₀ (by exact_mod_cast H.degree_pos _) ?_
        have h7 : (down q A L s u.2.1 : ℝ) = s := by
          unfold down
          rw [ite_eq_right (by omega)]
        rw [degree_level H.q0 H.dvd, h7, ite_eq_right (by omega), h2]
        have h3 : (s : ℝ) ≤ (A + 2) * (A * q : ℝ) ^ (L - 1) := by exact_mod_cast H.s_le
        have h4 : (A * q : ℝ) ^ (L - 1 - 1) ≤ (A * q : ℝ) ^ (L - 1) := by
          refine pow_le_pow_right₀ ?_ (by omega)
          have h5 : (2 : ℝ) ≤ q := by exact_mod_cast H.q2
          nlinarith
        push_cast
        linarith
      · positivity
    · have h2 : ¬ lev (.inr u : Vert A n L s) = L - 1 := by
        change ¬ L = L - 1
        omega
      rw [ite_eq_right h2]
      positivity
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [sum_sink (by omega) y (fun j => if j = L - 1 then ((A + 3) * (A * q : ℝ) ^ (L - 1))⁻¹ else 0),
    ite_eq_left rfl, H.bulk]
  have h4 : (A * q : ℝ) ^ (L - 1) ≠ 0 := by positivity
  have h5 : (m : ℝ) * (A * q) ^ (L - 1) * ((A + 3) * (A * q : ℝ) ^ (L - 1))⁻¹ = m / (A + 3) := by
    field_simp
  rw [h5, le_div_iff₀ (by linarith)]
  linarith [H.m_ge]

/-- Outside the root the potential drifts down. -/
theorem drift (v : Vert A n L s) (hv : lev v ≠ 0) :
    r₀ * nbrMean (graph A n L s q) (fun v => w ^ (L - lev v)) v +
      (2 * ((A : ℝ) + 2))⁻¹ * w ^ (L - lev v) ≤ temp (graph A n L s q) v * w ^ (L - lev v) := by
  have hA := H.A_ge
  have hw := H.w_pos
  rcases v with x | y
  · have h1 := H.nbrMean_level (s := s) (x := x) hv
    have h2 := H.le_temp_level (s := s) (x := x) hv
    change _ + (2 * ((A : ℝ) + 2))⁻¹ * w ^ (L - (x.2.1 : ℕ)) ≤ _ * w ^ (L - (x.2.1 : ℕ))
    have h3 : 0 < w ^ (L - (x.2.1 : ℕ)) := by positivity
    calc _ ≤ w ^ (L - (x.2.1 : ℕ)) / (2 * (A + 2)) +
          (2 * ((A : ℝ) + 2))⁻¹ * w ^ (L - (x.2.1 : ℕ)) := by gcongr
      _ = ((A : ℝ) + 2)⁻¹ * w ^ (L - (x.2.1 : ℕ)) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h3.le
  · rw [H.nbrMean_sink y]
    have h1 := H.le_temp_sink y
    have h2 : w ^ (L - lev (.inr y : Vert A n L s)) = 1 := by
      change w ^ (L - L) = 1
      rw [Nat.sub_self, pow_zero]
    rw [h2, mul_one, mul_one]
    have h3 : (2 * ((A : ℝ) + 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith

end Good

/-! ### The root and connectivity -/

/-- The root vertex at position `p`. -/
def atRoot (hA : 0 < A) (hL : 0 < L) (p : Fin n) : Vert A n L s :=
  .inl (p, ⟨⟨0, hL⟩, ⟨0, by positivity⟩⟩)

theorem exists_atRoot (hA : 0 < A) (hL : 0 < L) (v : Vert A n L s) (hv : lev v = 0) :
    ∃ p, v = atRoot hA hL p := by
  rcases v with ⟨p, ⟨⟨j, hj⟩, k⟩⟩ | y
  · have h1 : j = 0 := hv
    subst h1
    refine ⟨p, ?_⟩
    unfold atRoot
    have h2 : k = ⟨0, by positivity⟩ := by
      apply Fin.ext
      have h3 := k.2
      simp only [pow_zero] at h3
      change (k : ℕ) = 0
      omega
    rw [h2]
  · have h1 : L = 0 := hv
    omega

/-- A path has an edge between any set and its complement. -/
theorem exists_step (P : Fin n → Prop) (h1 : ∃ p, P p) (h2 : ∃ p, ¬ P p) :
    ∃ p p' : Fin n, P p ∧ ¬ P p' ∧ ((p : ℕ) + 1 = p' ∨ (p' : ℕ) + 1 = p) := by
  by_contra! h
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have h3 : ∀ i (hi : i < n), P ⟨i, hi⟩ ↔ P ⟨0, by omega⟩ := by
    intro i
    induction i with
    | zero => exact fun _ => Iff.rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      constructor
      · intro h4
        by_contra h5
        exact (h _ _ h4 h5).2 rfl
      · intro h4
        by_contra h5
        exact (h _ _ h4 h5).1 rfl
  exact hb ((h3 b b.2).2 ((h3 a a.2).1 ha))

theorem adj_atRoot (hA : 0 < A) (hL : 0 < L) {p p' : Fin n}
    (h : (p : ℕ) + 1 = p' ∨ (p' : ℕ) + 1 = p) :
    (graph A n L s q).Adj (atRoot hA hL p) (atRoot hA hL p') := .inr (.inr ⟨rfl, rfl, h⟩)

namespace Good

variable {r₀ w : ℝ} {m : ℕ} (H : Good r₀ w A q L n m s)
include H

theorem edge (X : Finset (Vert A n L s)) (h1 : ∃ v, lev v = 0 ∧ v ∈ X)
    (h2 : ∃ v, lev v = 0 ∧ v ∉ X) : ∃ u ∈ X, ∃ v ∉ X, (graph A n L s q).Adj u v ∧
      ((graph A n L s q).degree u : ℝ) ≤ A + 2 ∧ ((graph A n L s q).degree v : ℝ) ≤ A + 2 := by
  have hL := H.L2
  have hA := H.A2
  have hA0 : 0 < A := by omega
  have hL0 : 0 < L := by omega
  obtain ⟨a, ha, haX⟩ := h1
  obtain ⟨b, hb, hbX⟩ := h2
  obtain ⟨p, rfl⟩ := exists_atRoot hA0 hL0 a ha
  obtain ⟨p', rfl⟩ := exists_atRoot hA0 hL0 b hb
  obtain ⟨u, v, hu, hv, huv⟩ := exists_step (fun p => atRoot hA0 hL0 p ∈ X) ⟨p, haX⟩ ⟨p', hbX⟩
  have hdeg : ∀ p : Fin n, ((graph A n L s q).degree (atRoot hA0 hL0 p) : ℝ) ≤ A + 2 := by
    intro p
    have h3 := H.degree_le (s := s) (x := (p, ⟨⟨0, hL0⟩, ⟨0, by positivity⟩⟩)) (by
      change 0 + 1 < L
      omega)
    refine h3.trans_eq ?_
    change ((A : ℝ) + 2) * (A * q : ℝ) ^ 0 = A + 2
    rw [pow_zero, mul_one]
  exact ⟨_, hu, _, hv, adj_atRoot hA0 hL0 huv, hdeg u, hdeg v⟩

theorem connected : (graph A n L s q).Connected := by
  have hL := H.L2
  have hA := H.A2
  have hA0 : 0 < A := by omega
  have hn := H.n_pos
  let y₀ : Fin s := ⟨0, H.s_pos⟩
  have h1 : ∀ d, ∀ x : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ))), (x.2.1 : ℕ) + 1 + d = L →
      (graph A n L s q).Reachable (.inl x) (.inr y₀) := by
    intro d
    induction d with
    | zero =>
      intro x hx
      exact SimpleGraph.Adj.reachable (show (x.2.1 : ℕ) + 1 = L by omega)
    | succ d ih =>
      rintro ⟨p, ⟨⟨i, hi⟩, k⟩⟩ hx
      have hx' : i + 1 + (d + 1) = L := hx
      have h2 := ih (p, ⟨⟨i + 1, by omega⟩, ⟨0, by positivity⟩⟩) (by
        change i + 1 + 1 + d = L
        omega)
      refine (SimpleGraph.Adj.reachable ?_).trans h2
      exact .inl ⟨rfl, rfl⟩
  have h2 : ∀ v : Vert A n L s, (graph A n L s q).Reachable v (.inr y₀) := by
    rintro (x | y)
    · have := x.2.1.2
      exact h1 (L - 1 - x.2.1) x (by omega)
    · let x : Fin n × (Σ j : Fin L, Fin (A ^ (j : ℕ))) :=
        (⟨0, hn⟩, ⟨⟨L - 1, by omega⟩, ⟨0, by positivity⟩⟩)
      have hx : (x.2.1 : ℕ) + 1 = L := by
        change L - 1 + 1 = L
        omega
      have hx' : (graph A n L s q).Adj (.inr y) (.inl x) := hx
      exact hx'.reachable.trans (h1 0 x hx)
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (h2 u).trans (h2 v).symm, ⟨.inr y₀⟩⟩

/-! ### Sums -/

omit H in
/-- `∑ (L - j) A ^ j` is at most `4 A ^ (L - 1)`. -/
theorem _root_.Fixation.Tower.sum_pow_le {a : ℝ} (ha : 2 ≤ a) (l : ℕ) :
    ∑ j ∈ range (l + 1), a ^ j ≤ 2 * a ^ l ∧
      ∑ j ∈ range (l + 1), a ^ j * ((l + 1 : ℕ) - j : ℝ) ≤ 4 * a ^ l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    have h0 : 0 < a ^ l := by positivity
    have h1 : ∑ j ∈ range (l + 1 + 1), a ^ j ≤ 2 * a ^ (l + 1) := by
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [ih.1]
    refine ⟨h1, ?_⟩
    have h2 : ∑ j ∈ range (l + 1 + 1), a ^ j * ((l + 1 + 1 : ℕ) - j : ℝ) =
        ∑ j ∈ range (l + 1), a ^ j * ((l + 1 : ℕ) - j : ℝ) + ∑ j ∈ range (l + 1 + 1), a ^ j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => a ^ j), ← add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      · push_cast
        ring
    rw [h2]
    have h3 : a ^ (l + 1) = a ^ l * a := pow_succ a l
    nlinarith [ih.2]

/-- The mean of `log (1 + h)` is bounded. -/
theorem sum_log_le : ∑ v : Vert A n L s, Real.log (1 + w ^ (L - lev v)) ≤
    4 * Real.log (1 + w) * Fintype.card (Vert A n L s) := by
  have hL := H.L2
  have hA := H.A_ge
  have hw := H.w_ge
  have hw0 := H.w_pos
  have hl : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
  rw [sum_all (fun j => Real.log (1 + w ^ (L - j))), card_vert]
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  have h1 : ∀ j ∈ range (l + 1), (A : ℝ) ^ j * Real.log (1 + w ^ (l + 1 - j)) ≤
      A ^ j * ((l + 1 : ℕ) - j : ℝ) * Real.log (1 + w) := by
    intro j hj
    have hj' : j ≤ l := by
      have := Finset.mem_range.1 hj
      omega
    have h2 : 1 + w ^ (l + 1 - j) ≤ (1 + w) ^ (l + 1 - j) := by
      have h3 : l + 1 - j = (l - j) + 1 := by omega
      rw [h3]
      have h4 : (1 : ℝ) ≤ (1 + w) ^ (l - j) := one_le_pow₀ (by linarith)
      have h5 : w ^ (l - j) ≤ (1 + w) ^ (l - j) := pow_le_pow_left₀ hw0.le (by linarith) _
      rw [pow_succ, pow_succ]
      nlinarith
    have h6 : Real.log (1 + w ^ (l + 1 - j)) ≤ ((l + 1 : ℕ) - j : ℝ) * Real.log (1 + w) := by
      refine (Real.log_le_log (by positivity) h2).trans_eq ?_
      rw [Real.log_pow, Nat.cast_sub (by omega)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have h7 : Real.log (1 + w ^ (l + 1 - (l + 1))) ≤ Real.log (1 + w) := by
    rw [Nat.sub_self, pow_zero]
    exact Real.log_le_log (by norm_num) (by linarith)
  have h8 := (sum_pow_le hA l).2
  have h9 : (A : ℝ) ^ l ≤ ∑ j ∈ range (l + 1), (A : ℝ) ^ j :=
    Finset.single_le_sum (f := fun j => (A : ℝ) ^ j) (fun _ _ => by positivity)
      (Finset.mem_range.2 (by omega))
  have hn : (0 : ℝ) ≤ n := by positivity
  have hs : (0 : ℝ) ≤ s := by positivity
  calc _ ≤ (n : ℝ) * ∑ j ∈ range (l + 1), A ^ j * ((l + 1 : ℕ) - j : ℝ) * Real.log (1 + w) +
        s * Real.log (1 + w) :=
        add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) hn)
          (mul_le_mul_of_nonneg_left h7 hs)
    _ = Real.log (1 + w) * (n * ∑ j ∈ range (l + 1), (A : ℝ) ^ j * ((l + 1 : ℕ) - j : ℝ) + s) := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ Real.log (1 + w) * (n * (4 * ∑ j ∈ range (l + 1), (A : ℝ) ^ j) + 4 * s) := by
        gcongr
        · exact h8.trans (by linarith)
        · linarith
    _ = _ := by
        push_cast
        ring

/-- The set of vertices of the root. -/
theorem sum_root : ∑ v : Vert A n L s with lev v = 0, w ^ (L - lev v) = n * w ^ L := by
  have hL := H.L2
  rw [Finset.sum_filter]
  have h1 : ∀ v : Vert A n L s, (if lev v = 0 then w ^ (L - lev v) else 0) =
      (fun j => if j = 0 then w ^ L else 0) (lev v) := by
    intro v
    by_cases h : lev v = 0
    · simp only [h, ite_true, Nat.sub_zero]
    · simp only [h, ite_false]
  rw [Finset.sum_congr rfl fun v _ => h1 v, sum_all (fun j => if j = 0 then w ^ L else 0)]
  have h2 : ∀ j ∈ range L, (A : ℝ) ^ j * (if j = 0 then w ^ L else 0) =
      if j = 0 then w ^ L else 0 := by
    intro j _
    split_ifs with h
    · rw [h, pow_zero, one_mul]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)),
    ite_eq_right (by omega), mul_zero, add_zero]

/-- The vertices outside the root weigh at most as much as the root. -/
theorem half : ∑ v ∈ (Finset.univ.filter fun v : Vert A n L s => lev v = 0)ᶜ, w ^ (L - lev v) ≤
    ∑ v : Vert A n L s with lev v = 0, w ^ (L - lev v) := by
  have hL := H.L2
  have hA := H.A_ge
  have hw := H.w_ge
  have hw0 := H.w_pos
  have hAq := H.Aq_pos
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast H.q2
  have hm := H.m_ge
  have hr := H.one_le
  have h0 : ∑ v ∈ (Finset.univ.filter fun v : Vert A n L s => lev v = 0)ᶜ, w ^ (L - lev v) =
      ∑ v : Vert A n L s, w ^ (L - lev v) - n * w ^ L := by
    rw [← H.sum_root, eq_sub_iff_add_eq]
    exact Finset.sum_compl_add_sum _ _
  rw [h0, H.sum_root, sum_all (fun j => w ^ (L - j)), Nat.sub_self, pow_zero, mul_one]
  -- the levels below `L`
  have h1 : ∀ j ∈ range L, (A : ℝ) ^ j * w ^ (L - j) ≤ w ^ L * (1 / 4) ^ j := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h2 : w ^ L = w ^ j * w ^ (L - j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2, mul_right_comm, ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (by positivity)
  have h3 : ∀ l : ℕ, ∑ j ∈ range l, (1 / 4 : ℝ) ^ j ≤ 4 / 3 - 4 / 3 * (1 / 4) ^ l := by
    intro l
    induction l with
    | zero => norm_num
    | succ l ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have : (0 : ℝ) < (1 / 4) ^ l := by positivity
      linarith
  have h4 : ∑ j ∈ range L, (A : ℝ) ^ j * w ^ (L - j) ≤ w ^ L * (4 / 3) := by
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((h3 L).trans ?_) (by positivity)
    have : (0 : ℝ) < (1 / 4) ^ L := by positivity
    linarith
  -- the sink
  have h5 : (s : ℝ) ≤ n * w ^ L * (2 / 3) := by
    have h6 : (s : ℝ) ≤ (A + 2) * (A * q : ℝ) ^ (L - 1) := by exact_mod_cast H.s_le
    have h7 : (A : ℝ) ^ (L - 1) ≤ w ^ (L - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h8 : w ^ L = w * w ^ (L - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h9 : (n : ℝ) = q ^ (L - 1) * m := by
      rw [H.n_eq]
      push_cast
      ring
    have h10 : (0 : ℝ) < q ^ (L - 1) := by positivity
    have h11 : (A : ℝ) + 2 ≤ m := by linarith [H.A_le_m]
    calc (s : ℝ) ≤ (A + 2) * (A * q : ℝ) ^ (L - 1) := h6
      _ = (A + 2) * q ^ (L - 1) * A ^ (L - 1) := by rw [mul_pow]; ring
      _ ≤ m * q ^ (L - 1) * w ^ (L - 1) := by gcongr
      _ = n * w ^ (L - 1) * 1 := by rw [h9]; ring
      _ ≤ n * w ^ (L - 1) * (w * (2 / 3)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [h8]; ring
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 hn]

/-- The sum of `1 / deg` over all vertices. -/
theorem value_le : value (graph A n L s q) univ ≤ 2 * n := by
  have hL := H.L2
  have hA := H.A_ge
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast H.q2
  have hAq := H.Aq_pos
  have hm0 := H.m_pos
  have hm := H.m_ge
  have hr := H.one_le
  have hw := H.w_ge
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast H.n_pos
  have h1 : ∀ v : Vert A n L s, ((graph A n L s q).degree v : ℝ)⁻¹ ≤
      (fun j => if j < L then (A * (A * q : ℝ) ^ j)⁻¹ else (n * (A : ℝ) ^ (L - 1))⁻¹) (lev v) := by
    rintro (x | y)
    · have h2 : (x.2.1 : ℕ) < L := x.2.1.2
      change _ ≤ if (x.2.1 : ℕ) < L then (A * (A * q : ℝ) ^ (x.2.1 : ℕ))⁻¹ else _
      rw [ite_eq_left h2]
      refine inv_anti₀ (by positivity) ?_
      rw [degree_level H.q0 H.dvd]
      have h3 : (A : ℝ) * (A * q) ^ (x.2.1 : ℕ) ≤ down q A L s x.2.1 := by
        exact_mod_cast H.down_ge h2
      refine h3.trans (le_add_of_nonneg_right ?_)
      split_ifs <;> positivity
    · change _ ≤ if L < L then _ else _
      rw [ite_eq_right (lt_irrefl L), degree_sink (by omega)]
  refine (Finset.sum_le_sum fun v _ => h1 v).trans ?_
  rw [sum_all (fun j => if j < L then (A * (A * q : ℝ) ^ j)⁻¹ else (n * (A : ℝ) ^ (L - 1))⁻¹),
    ite_eq_right (lt_irrefl L)]
  have h4 : ∀ j ∈ range L, (A : ℝ) ^ j * (if j < L then (A * (A * q : ℝ) ^ j)⁻¹ else
      (n * (A : ℝ) ^ (L - 1))⁻¹) ≤ 1 / 2 * (1 / 2) ^ j := by
    intro j hj
    rw [ite_eq_left (Finset.mem_range.1 hj), mul_pow]
    have h5 : (A : ℝ) ^ j * ((A : ℝ) * ((A : ℝ) ^ j * (q : ℝ) ^ j))⁻¹ =
        (A : ℝ)⁻¹ * ((q : ℝ)⁻¹) ^ j := by
      have : (A : ℝ) ^ j ≠ 0 := by positivity
      rw [inv_pow]
      field_simp
    rw [h5]
    have h6 : (A : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos hA
    have h7 : (q : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos hq
    gcongr
  have h8 : ∀ l : ℕ, ∑ j ∈ range l, (1 / 2 : ℝ) * (1 / 2) ^ j ≤ 1 - (1 / 2) ^ l := by
    intro l
    induction l with
    | zero => norm_num
    | succ l ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have h9 : ∑ j ∈ range L, (A : ℝ) ^ j * (if j < L then (A * (A * q : ℝ) ^ j)⁻¹ else
      (n * (A : ℝ) ^ (L - 1))⁻¹) ≤ 1 := by
    refine (Finset.sum_le_sum h4).trans ((h8 L).trans ?_)
    have : (0 : ℝ) < (1 / 2) ^ L := by positivity
    linarith
  have h10 : (s : ℝ) * (n * (A : ℝ) ^ (L - 1))⁻¹ ≤ 1 := by
    rw [H.bulk]
    have h6 : (s : ℝ) ≤ (A + 2) * (A * q : ℝ) ^ (L - 1) := by exact_mod_cast H.s_le
    have h11 : (A : ℝ) + 2 ≤ m := by linarith [H.A_le_m]
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    exact h6.trans (mul_le_mul_of_nonneg_right h11 (by positivity))
  nlinarith

/-- **The graph satisfies the conditions of the general bound.** -/
theorem root : Root (graph A n L s q) r₀ (Finset.univ.filter fun v => lev v = 0)
    (fun v => w ^ (L - lev v)) (w ^ L) (2 * ((A : ℝ) + 2))⁻¹ (A + 2) where
  nonempty := by
    have hA := H.A2
    have hL := H.L2
    exact ⟨atRoot (by omega) (by omega) ⟨0, H.n_pos⟩, Finset.mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  one_le v := one_le_pow₀ (by linarith [H.w_ge, H.A_ge])
  le_top v := pow_le_pow_right₀ (by linarith [H.w_ge, H.A_ge]) (Nat.sub_le _ _)
  root v hv := by
    have h1 : lev v = 0 := (Finset.mem_filter.1 hv).2
    change w ^ (L - lev v) = _
    rw [h1, Nat.sub_zero]
  drift v hv := H.drift v fun h => hv (Finset.mem_filter.2 ⟨mem_univ _, h⟩)
  half := H.half
  edge X h1 h2 := by
    obtain ⟨a, ha, haX⟩ := h1
    obtain ⟨b, hb, hbX⟩ := h2
    exact H.edge X ⟨a, (Finset.mem_filter.1 ha).2, haX⟩ ⟨b, (Finset.mem_filter.1 hb).2, hbX⟩

end Good

end Fixation.Tower

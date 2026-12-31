import Fixation.General

/-!
The explicit graph `H_N`: vertices are split into blocks of sizes 1, 2, 4, …, and two vertices are
adjacent when their blocks are equal or consecutive.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

/-- The block of a vertex.  The vertices are numbered `0, …, N-1`, and vertex `x` stands for the
number `x + 1`, so its block is `⌊log₂ (x + 1)⌋`. -/
def blk {N : ℕ} (x : Fin N) : ℕ := Nat.log 2 (x + 1)

/-- The graph `H_N`: two different vertices are adjacent when their blocks differ by at most 1. -/
def H (N : ℕ) : SimpleGraph (Fin N) where
  Adj x y := x ≠ y ∧ blk x ≤ blk y + 1 ∧ blk y ≤ blk x + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (N : ℕ) : DecidableRel (H N).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ blk x ≤ blk y + 1 ∧ blk y ≤ blk x + 1))

variable {N : ℕ}

theorem H_adj {x y : Fin N} : (H N).Adj x y ↔ x ≠ y ∧ blk x ≤ blk y + 1 ∧ blk y ≤ blk x + 1 :=
  Iff.rfl

theorem blk_eq_iff {x : Fin N} {j : ℕ} :
    blk x = j ↔ 2 ^ j ≤ (x : ℕ) + 1 ∧ (x : ℕ) + 1 < 2 ^ (j + 1) := by
  unfold blk
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
  · rintro ⟨h1, h2⟩
    exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2

theorem blk_le (x : Fin N) : blk x ≤ Nat.log 2 N := Nat.log_mono_right (by have := x.2; omega)

/-- Every vertex outside block 0 has a neighbour in the block before. -/
theorem exists_down {x : Fin N} (hx : blk x ≠ 0) : ∃ w, (H N).Adj x w ∧ blk w + 1 = blk x := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hx
  obtain ⟨h1, h2⟩ := blk_eq_iff.1 hj
  have h3 := x.2
  have h4 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have h5 : 2 ^ (j + 1 + 1) = 4 * 2 ^ j := by ring
  have h6 : 0 < 2 ^ j := by positivity
  simp only [Nat.succ_eq_add_one] at h1 h2 hj
  have hw : blk (⟨((x : ℕ) + 1) / 2 - 1, by omega⟩ : Fin N) = j := by
    rw [blk_eq_iff]
    simp only
    omega
  refine ⟨⟨((x : ℕ) + 1) / 2 - 1, by omega⟩, H_adj.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro h
    rw [← h] at hw
    omega
  · omega
  · omega
  · omega

theorem exists_nbr (hN : 2 ≤ N) (x : Fin N) : ∃ w, (H N).Adj x w ∧ blk w ≠ blk x := by
  by_cases hx : blk x = 0
  · have h1 := (blk_eq_iff.1 hx).2
    have hw : blk (⟨1, by omega⟩ : Fin N) = 1 := blk_eq_iff.2 (by simp)
    refine ⟨⟨1, by omega⟩, H_adj.2 ⟨?_, ?_, ?_⟩, ?_⟩
    · intro h
      rw [← h] at hw
      omega
    · omega
    · omega
    · omega
  · obtain ⟨w, h1, h2⟩ := exists_down hx
    exact ⟨w, h1, by omega⟩

theorem H_degree_pos (hN : 2 ≤ N) (x : Fin N) : 0 < (H N).degree x := by
  obtain ⟨w, h, -⟩ := exists_nbr hN x
  exact ((H N).degree_pos_iff_exists_adj x).2 ⟨w, h⟩

/-- `H_N` is connected. -/
theorem H_connected (hN : 1 ≤ N) : (H N).Connected := by
  have h0 : ∀ j, ∀ x : Fin N, blk x = j → (H N).Reachable x ⟨0, by omega⟩ := by
    intro j
    induction j with
    | zero =>
      intro x hx
      have h1 := (blk_eq_iff.1 hx).2
      have : x = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
      rw [this]
    | succ j ih =>
      intro x hx
      obtain ⟨w, h1, h2⟩ := exists_down (x := x) (by omega)
      exact h1.reachable.trans (ih w (by omega))
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun x y => (h0 _ x rfl).trans (h0 _ y rfl).symm⟩

/-- The vertices of block `j`. -/
def block (N j : ℕ) : Finset (Fin N) := {u | blk u = j}

theorem mem_block {u : Fin N} {j : ℕ} : u ∈ block N j ↔ blk u = j := by simp [block]

theorem card_block {j : ℕ} (hj : j < Nat.log 2 N) : #(block N j) = 2 ^ j := by
  have hN : 2 ^ (j + 1) ≤ N := by
    have h1 : N ≠ 0 := by
      rintro rfl
      simp at hj
    exact (Nat.pow_le_pow_right (by norm_num) hj).trans (Nat.pow_log_le_self 2 h1)
  have h4 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have h6 : 0 < 2 ^ j := by positivity
  rw [show 2 ^ j = #(Finset.Ico (2 ^ j - 1) (2 ^ (j + 1) - 1)) by rw [Nat.card_Ico]; omega]
  refine Finset.card_bij (fun u _ => (u : ℕ)) (fun u hu => ?_) (fun u _ v _ h => Fin.ext h)
    fun k hk => ?_
  · have := blk_eq_iff.1 (mem_block.1 hu)
    rw [Finset.mem_Ico]
    omega
  · rw [Finset.mem_Ico] at hk
    exact ⟨⟨k, by omega⟩, mem_block.2 (blk_eq_iff.2 (by simp only; omega)), rfl⟩

/-- A vertex of block `j` has at most `(7/2) 2^j` neighbours. -/
theorem two_mul_degree_le (x : Fin N) : 2 * (H N).degree x ≤ 7 * 2 ^ blk x := by
  obtain ⟨h1, h2⟩ := blk_eq_iff.1 (rfl : blk x = blk x)
  have h3 : #((H N).neighborFinset x) ≤
      #(Finset.Ico (2 ^ (blk x - 1) - 1) (2 ^ (blk x + 2) - 1)) := by
    refine Finset.card_le_card_of_injOn (fun u => (u : ℕ)) (fun u hu => ?_)
      fun u _ v _ h => Fin.ext h
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, H_adj] at hu
    obtain ⟨h4, h5⟩ := blk_eq_iff.1 (rfl : blk u = blk u)
    have h6 : 2 ^ (blk x - 1) ≤ 2 ^ blk u := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h7 : 2 ^ (blk u + 1) ≤ 2 ^ (blk x + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [Finset.coe_Ico, Set.mem_Ico]
    omega
  rw [SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Ico] at h3
  have h8 : 2 ^ (blk x + 2) = 4 * 2 ^ blk x := by ring
  have h9 : 0 < 2 ^ (blk x - 1) := by positivity
  rcases Nat.eq_zero_or_pos (blk x) with h | h
  · rw [h] at h3 ⊢
    norm_num at h3 ⊢
    omega
  · have h10 : 2 ^ blk x = 2 * 2 ^ (blk x - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

/-- The vertex 0 has at most 2 neighbours. -/
theorem degree_zero_le {z : Fin N} (hz : blk z = 0) : (H N).degree z ≤ 2 := by
  have h3 : #((H N).neighborFinset z) ≤ #(Finset.Ico 1 3) := by
    refine Finset.card_le_card_of_injOn (fun u => (u : ℕ)) (fun u hu => ?_)
      fun u _ v _ h => Fin.ext h
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, H_adj] at hu
    have h1 := (blk_eq_iff.1 hz).2
    obtain ⟨h4, h5⟩ := blk_eq_iff.1 (rfl : blk u = blk u)
    have h7 : 2 ^ (blk u + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h8 : (z : ℕ) ≠ u := fun h => hu.1 (Fin.ext h)
    simp only [Finset.coe_Ico, Set.mem_Ico]
    omega
  rwa [SimpleGraph.card_neighborFinset_eq_degree] at h3

/-- A vertex has at least as many neighbours as its block has members. -/
theorem card_block_le_degree (hN : 2 ≤ N) (x : Fin N) : #(block N (blk x)) ≤ (H N).degree x := by
  obtain ⟨w, h1, h2⟩ := exists_nbr hN x
  have hx : x ∈ block N (blk x) := mem_block.2 rfl
  have h3 : insert w ((block N (blk x)).erase x) ⊆ (H N).neighborFinset x := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact h1
    · obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hu
      rw [mem_block] at h5
      exact H_adj.2 ⟨Ne.symm h4, by omega, by omega⟩
  have h4 : w ∉ (block N (blk x)).erase x := fun h => h2 (mem_block.1 (Finset.mem_of_mem_erase h))
  have h5 := Finset.card_le_card h3
  rw [Finset.card_insert_of_notMem h4, Finset.card_erase_of_mem hx,
    SimpleGraph.card_neighborFinset_eq_degree] at h5
  have : 0 < #(block N (blk x)) := Finset.card_pos.2 ⟨x, hx⟩
  omega

end Fixation

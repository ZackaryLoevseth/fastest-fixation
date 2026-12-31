import Fixation.Walk

/-!
Two lineages that move one at a time: a fair coin decides which one moves.
-/

open Finset

namespace Fixation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The first lineage moves. -/
noncomputable def R₁ : Module.End ℝ (V → V → ℝ) where
  toFun F x y := R G (fun x' => F x' y) x
  map_add' F F' := by
    funext x y
    exact congrFun (map_add (R G) (fun x' => F x' y) (fun x' => F' x' y)) x
  map_smul' c F := by
    funext x y
    exact congrFun (map_smul (R G) c (fun x' => F x' y)) x

/-- The second lineage moves. -/
noncomputable def R₂ : Module.End ℝ (V → V → ℝ) where
  toFun F x := R G (F x)
  map_add' F F' := by
    funext x
    exact map_add (R G) (F x) (F' x)
  map_smul' c F := by
    funext x
    exact map_smul (R G) c (F x)

theorem R₁_apply (F : V → V → ℝ) (x y : V) : R₁ G F x y = R G (fun x' => F x' y) x := rfl

theorem R₂_apply (F : V → V → ℝ) (x y : V) : R₂ G F x y = R G (F x) y := rfl

theorem two_step (r s : V → ℝ) (F : V → V → ℝ) (x y : V) (c : ℝ) :
    (F x y + c * ∑ v, s v * (F x v - F x y)) + c * ∑ u, r u * ((F u y + c * ∑ v, s v *
      (F u v - F u y)) - (F x y + c * ∑ v, s v * (F x v - F x y))) =
    F x y + c * ∑ v, s v * (F x v - F x y) + c * ∑ u, r u * (F u y - F x y) +
      c * c * ∑ u, ∑ v, r u * s v * (F u v - F u y - F x v + F x y) := by
  have h : ∀ u, r u * ((F u y + c * ∑ v, s v * (F u v - F u y)) -
      (F x y + c * ∑ v, s v * (F x v - F x y))) = r u * (F u y - F x y) +
      c * ∑ v, r u * s v * (F u v - F u y - F x v + F x y) := by
    intro u
    have h1 : ∑ v, r u * s v * (F u v - F u y - F x v + F x y) =
        r u * ∑ v, s v * (F u v - F u y) - r u * ∑ v, s v * (F x v - F x y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [h1]
    ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem R₁_R₂_comm : Commute (R₁ G) (R₂ G) := by
  change R₁ G * R₂ G = R₂ G * R₁ G
  refine LinearMap.ext fun F => ?_
  funext x y
  change R G (fun x' => R G (F x') y) x = R G (fun y' => R G (fun x' => F x' y') x) y
  simp only [R_apply]
  rw [two_step (rate G x) (rate G y) F x y, two_step (rate G y) (rate G x) (fun a b => F b a) y x,
    Finset.sum_comm]
  have : ∀ u v, rate G y u * rate G x v * (F v u - F v y - F x u + F x y) =
      rate G y u * rate G x v * (F v u - F x u - F v y + F x y) := fun u v => by ring
  have h2 : ∀ u v, rate G x v * rate G y u * (F v u - F v y - F x u + F x y) =
      rate G y u * rate G x v * (F v u - F x u - F v y + F x y) := fun u v => by ring
  simp_rw [h2]
  ring

/-- The product function. -/
def tens (f g : V → ℝ) (x y : V) : ℝ := f x * g y

theorem R₁_tens (f g : V → ℝ) : R₁ G (tens f g) = tens (R G f) g := by
  funext x y
  have : (fun x' => tens f g x' y) = g y • f := by
    funext x'
    simp [tens, mul_comm]
  rw [R₁_apply, this, map_smul]
  simp [tens, mul_comm]

theorem R₂_tens (f g : V → ℝ) : R₂ G (tens f g) = tens f (R G g) := by
  funext x y
  have : tens f g x = f x • g := by
    funext y'
    simp [tens]
  rw [R₂_apply, this, map_smul]
  simp [tens]

theorem R₁_pow_tens (k : ℕ) (f g : V → ℝ) : (R₁ G ^ k) (tens f g) = tens ((R G ^ k) f) g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change R₁ G ((R₁ G ^ k) (tens f g)) = tens (R G ((R G ^ k) f)) g
    rw [ih, R₁_tens]

theorem R₂_pow_tens (k : ℕ) (f g : V → ℝ) : (R₂ G ^ k) (tens f g) = tens f ((R G ^ k) g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change R₂ G ((R₂ G ^ k) (tens f g)) = tens f (R G ((R G ^ k) g))
    rw [ih, R₂_tens]

/-- One step: a fair coin decides which lineage moves. -/
noncomputable def coin : Module.End ℝ (V → V → ℝ) := (1 / 2 : ℝ) • (R₁ G + R₂ G)

theorem coin_pow_tens (t : ℕ) (f g : V → ℝ) (x y : V) :
    (coin G ^ t) (tens f g) x y =
      ∑ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t * ((R G ^ k) f x * (R G ^ (t - k)) g y) := by
  unfold coin
  rw [smul_pow, (R₁_R₂_comm G).add_pow]
  rw [LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Pi.smul_apply, Finset.sum_apply,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (R₁ G ^ k * R₂ G ^ (t - k) * (t.choose k : Module.End ℝ (V → V → ℝ))) (tens f g) =
      (t.choose k : ℝ) • tens ((R G ^ k) f) ((R G ^ (t - k)) g) := by
    rw [mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul, mul_apply_eq_comp,
      R₂_pow_tens, R₁_pow_tens]
    exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm
  rw [this]
  simp only [Pi.smul_apply, smul_eq_mul, tens, one_div, inv_pow]
  ring

/-- `E[1 / (K + 1)] ≤ 2 / (t + 1)` for the number `K` of heads in `t` tosses. -/
theorem sum_choose_div (t : ℕ) :
    ∑ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t * (1 / (k + 1)) ≤ 2 / (t + 1) := by
  have h1 : ∀ k : ℕ, (t.choose k : ℝ) * (1 / (k + 1)) = ((t + 1).choose (k + 1) : ℝ) / (t + 1) := by
    intro k
    have := Nat.add_one_mul_choose_eq t k
    have h2 : ((t : ℝ) + 1) * t.choose k = (t + 1).choose (k + 1) * (k + 1) := by
      exact_mod_cast this
    field_simp
    linarith
  have h3 : ∑ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t * (1 / (k + 1)) =
      (∑ k ∈ range (t + 1), ((t + 1).choose (k + 1) : ℝ)) / (2 ^ t * (t + 1)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := h1 k
    rw [div_mul_eq_mul_div, this]
    field_simp
  have h4 : ∑ k ∈ range (t + 1), ((t + 1).choose (k + 1) : ℝ) ≤ 2 ^ (t + 1) := by
    have h5 := Nat.sum_range_choose (t + 1)
    rw [Finset.sum_range_succ'] at h5
    have h6 : ∑ k ∈ range (t + 1), (t + 1).choose (k + 1) ≤ 2 ^ (t + 1) := by omega
    exact_mod_cast h6
  rw [h3, div_le_div_iff₀ (by positivity) (by positivity)]
  have h7 : (0 : ℝ) < t + 1 := by positivity
  calc (∑ k ∈ range (t + 1), ((t + 1).choose (k + 1) : ℝ)) * (t + 1) ≤ 2 ^ (t + 1) * (t + 1) :=
        mul_le_mul_of_nonneg_right h4 h7.le
    _ = 2 * (2 ^ t * (t + 1)) := by ring

/-! ### Both lineages at `z` at the same time -/

variable {G}

section Small

variable (hT : ∀ x, 4 * ∑ u, rate G x u ≤ NN V)
include hT

/-- After `t` steps both lineages are at `z` with probability at least
`π(z)² (1 - 2 N h₀ / (t + 1))`. -/
theorem coin_lower {z : V} (hz : 0 < wt G z) {h : V → ℝ} {h₀ : ℝ} (hh : ∀ x, 0 ≤ h x)
    (hh0 : ∀ x, h x ≤ h₀) (hL : ∀ x, x ≠ z → ∑ u, rate G x u * (h u - h x) ≤ -1) (t : ℕ)
    (x y : V) :
    stat G z ^ 2 * (1 - 2 * NN V * h₀ / (t + 1)) ≤ (coin G ^ t) (tens (pt z) (pt z)) x y := by
  have hN : 0 < NN V := by
    have : Nonempty V := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  have hs : 0 ≤ stat G z := div_nonneg hz.le (Finset.sum_nonneg fun x _ => wt_nonneg G x)
  have hh00 : 0 ≤ h₀ := (hh x).trans (hh0 x)
  rw [coin_pow_tens]
  have h1 : ∀ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t *
      (stat G z ^ 2 * (1 - NN V / 2 * h₀ * (1 / (k + 1)) -
        NN V / 2 * h₀ * (1 / ((t - k : ℕ) + 1)))) ≤
      (t.choose k : ℝ) / 2 ^ t * ((R G ^ k) (pt z) x * (R G ^ (t - k)) (pt z) y) := by
    intro k _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : ∀ (j : ℕ) (w : V), miss G z j w ≤ NN V / 2 * h₀ * (1 / (j + 1)) := by
      intro j w
      refine (miss_le hT hh hL j w).trans ?_
      rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left (hh0 w) (by positivity)
    have h3 := le_R_pow_pt hT hz k x
    have h4 := le_R_pow_pt hT hz (t - k) y
    have h5 := miss_le_one hT z k x
    have h6 := miss_le_one hT z (t - k) y
    have h7 := miss_nonneg hT z k x
    have h8 := miss_nonneg hT z (t - k) y
    refine le_trans ?_ (mul_le_mul h3 h4 (mul_nonneg hs (by linarith))
      ((mul_nonneg hs (by linarith)).trans h3))
    have h9 : stat G z * (1 - miss G z k x) * (stat G z * (1 - miss G z (t - k) y)) =
        stat G z ^ 2 * ((1 - miss G z k x) * (1 - miss G z (t - k) y)) := by ring
    rw [h9]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h10 := h2 k x
    have h11 := h2 (t - k) y
    have h12 := mul_nonneg h7 h8
    linarith [mul_nonneg h7 h8]
  refine le_trans ?_ (Finset.sum_le_sum h1)
  have h2 : ∑ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
    exact_mod_cast Nat.sum_range_choose t
  have h3 := sum_choose_div t
  have h4 : ∑ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t * (1 / ((t - k : ℕ) + 1)) =
      ∑ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t * (1 / (k + 1)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [show t + 1 - 1 - k = t - k by omega, Nat.choose_symm hk', Nat.sub_sub_self hk']
  have h5 : ∑ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t *
      (stat G z ^ 2 * (1 - NN V / 2 * h₀ * (1 / (k + 1)) -
        NN V / 2 * h₀ * (1 / ((t - k : ℕ) + 1)))) =
      stat G z ^ 2 * (∑ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t -
        NN V / 2 * h₀ * ∑ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t * (1 / (k + 1)) -
        NN V / 2 * h₀ * ∑ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t *
          (1 / ((t - k : ℕ) + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h5, h4, h2]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h6 : NN V / 2 * h₀ * ∑ k ∈ range (t + 1), (t.choose k : ℝ) / 2 ^ t * (1 / (k + 1)) ≤
      NN V / 2 * h₀ * (2 / (t + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h7 : 2 * NN V * h₀ / (t + 1) = 2 * (NN V / 2 * h₀ * (2 / (t + 1))) := by ring
  rw [h7]
  linarith

theorem coin_mono {F F' : V → V → ℝ} (h : ∀ x y, F x y ≤ F' x y) (x y : V) :
    coin G F x y ≤ coin G F' x y := by
  change 1 / 2 * (R G (fun x' => F x' y) x + R G (F x) y) ≤
    1 / 2 * (R G (fun x' => F' x' y) x + R G (F' x) y)
  have h1 := R_mono hT (fun x' => h x' y) x
  have h2 := R_mono hT (h x) y
  linarith

end Small

theorem coin_one : coin G (fun _ _ => 1) = fun _ _ => 1 := by
  funext x y
  change 1 / 2 * (R G (fun _ => 1) x + R G (fun _ => 1) y) = 1
  rw [R_one]
  norm_num

/-! ### Reproduction events -/

variable (G) in
/-- At equal fitness the event "the offspring of `e.1` replaces `e.2`" has this probability. -/
noncomputable def evP (e : V × V) : ℝ := rate G e.2 e.1 / NN V

/-- Backwards in time, a lineage at `e.2` moves to `e.1`. -/
def move (e : V × V) (x : V) : V := if x = e.2 then e.1 else x

theorem evP_nonneg (e : V × V) : 0 ≤ evP G e :=
  div_nonneg (rate_nonneg G _ _) (Nat.cast_nonneg _)

theorem sum_rate_row (hd : ∀ u, 0 < G.degree u) (u : V) : ∑ v, rate G v u = 1 := by
  unfold rate
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : #{v | G.Adj u v} = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp
  rw [this]
  exact mul_inv_cancel₀ (by exact_mod_cast (hd u).ne')

theorem sum_evP [Nonempty V] (hd : ∀ u, 0 < G.degree u) : ∑ e, evP G e = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [evP]
  simp_rw [← Finset.sum_div, sum_rate_row hd]
  simp

theorem sum_evP_pair [Nonempty V] (hd : ∀ u, 0 < G.degree u) (F : V → V → ℝ) {x y : V}
    (hxy : x ≠ y) : ∑ e, evP G e * F (move e x) (move e y) = coin G F x y := by
  have h1 : ∀ e : V × V, evP G e * F (move e x) (move e y) = evP G e * F x y +
      ((if e.2 = x then evP G e * (F e.1 y - F x y) else 0) +
        if e.2 = y then evP G e * (F x e.1 - F x y) else 0) := by
    rintro ⟨u, v⟩
    simp only [move]
    by_cases hx : v = x
    · subst hx
      rw [ite_eq_left rfl, ite_eq_right hxy.symm, ite_eq_left rfl, ite_eq_right hxy]
      ring
    · by_cases hy : v = y
      · subst hy
        rw [ite_eq_right hxy, ite_eq_left rfl, ite_eq_right hx, ite_eq_left rfl]
        ring
      · rw [ite_eq_right (Ne.symm hx), ite_eq_right (Ne.symm hy), ite_eq_right hx, ite_eq_right hy]
        ring
  have h2 : ∀ (w : V) (g : V → ℝ), ∑ e : V × V, (if e.2 = w then evP G e * g e.1 else 0) =
      1 / NN V * ∑ u, rate G w u * g u := by
    intro w g
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_ite_eq' univ w]
    simp only [mem_univ, ite_true, evP]
    ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_evP hd, Finset.sum_add_distrib,
    h2 x fun u => F u y - F x y, h2 y fun u => F x u - F x y]
  change _ = 1 / 2 * (R G (fun x' => F x' y) x + R G (F x) y)
  rw [R_apply, R_apply]
  ring

/-- Two lineages have merged with at least the probability that they are both at `z`. -/
theorem unmerged_le_coin [Nonempty V] (hd : ∀ u, 0 < G.degree u)
    (hT : ∀ x, 4 * ∑ u, rate G x u ≤ NN V) (z : V) (t : ℕ) (x y : V) :
    unmerged (evP G) move t {x, y} ≤ 1 - (coin G ^ t) (tens (pt z) (pt z)) x y := by
  have hW : ∀ t x y, (coin G ^ t) (tens (pt z) (pt z)) x y ≤ 1 := by
    intro t
    induction t with
    | zero =>
      intro x y
      change pt z x * pt z y ≤ 1
      unfold pt
      split_ifs <;> norm_num
    | succ t ih =>
      intro x y
      rw [pow_succ']
      change coin G ((coin G ^ t) (tens (pt z) (pt z))) x y ≤ 1
      have := coin_mono hT ih x y
      rwa [coin_one] at this
  induction t generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h
      rw [Finset.pair_eq_singleton, unmerged_singleton]
      linarith [hW 0 x x]
    · refine (unmerged_le_one (fun e => evP_nonneg e) (sum_evP hd) 0 (by simp)).trans ?_
      have : (coin G ^ 0) (tens (pt z) (pt z)) x y = 0 := by
        change pt z x * pt z y = 0
        unfold pt
        by_cases h1 : x = z
        · rw [ite_eq_right (show ¬ y = z from fun h2 => h (h1.trans h2.symm)), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      rw [this, sub_zero]
  | succ t ih =>
    by_cases h : x = y
    · subst h
      rw [Finset.pair_eq_singleton, unmerged_singleton]
      linarith [hW (t + 1) x x]
    · rw [unmerged_succ]
      simp_rw [Finset.image_insert, Finset.image_singleton]
      rw [sum_evP_pair hd (fun a b => unmerged (evP G) move t {a, b}) h]
      refine (coin_mono hT ih x y).trans (le_of_eq ?_)
      have h1 : (fun x y => 1 - (coin G ^ t) (tens (pt z) (pt z)) x y) =
          (fun _ _ => (1 : ℝ)) - (coin G ^ t) (tens (pt z) (pt z)) := rfl
      rw [h1, map_sub, coin_one, pow_succ']
      rfl

/-- **Two lineages.**  If a lineage reaches `z` in mean time at most `h₀` from everywhere, two
lineages have merged after `4 N h₀` steps with probability at least `π(z)² / 2`. -/
theorem pair_bound [Nonempty V] (hd : ∀ u, 0 < G.degree u)
    (hT : ∀ x, 4 * ∑ u, rate G x u ≤ NN V) {z : V} {h : V → ℝ} {h₀ : ℝ} (hh : ∀ x, 0 ≤ h x)
    (hh0 : ∀ x, h x ≤ h₀) (hL : ∀ x, x ≠ z → ∑ u, rate G x u * (h u - h x) ≤ -1) {t : ℕ}
    (ht : 4 * NN V * h₀ ≤ t) (x y : V) :
    unmerged (evP G) move t {x, y} ≤ 1 - stat G z ^ 2 / 2 := by
  have hz : 0 < wt G z := inv_pos.2 (by exact_mod_cast hd z)
  have h1 := coin_lower hT hz hh hh0 hL t x y
  have h2 := unmerged_le_coin hd hT z t x y
  have h3 : 2 * NN V * h₀ / (t + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h4 : stat G z ^ 2 * (1 / 2) ≤ stat G z ^ 2 * (1 - 2 * NN V * h₀ / (t + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  linarith

end Fixation

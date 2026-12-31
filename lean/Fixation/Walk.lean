import Fixation.Maps

/-!
Two lineages on a graph.  In continuous time a lineage at `x` moves to its neighbour `u` at rate
`1 / deg u`.  If every lineage reaches the vertex `z` in mean time at most `h₀`, two lineages have
met after `4 N h₀` steps with probability at least `π(z)² / 2`.
-/

open Finset

namespace Fixation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The rate at which a lineage at `x` moves to `u`. -/
noncomputable def rate (x u : V) : ℝ := if G.Adj u x then (G.degree u : ℝ)⁻¹ else 0

/-- The stationary weight `1 / deg x`. -/
noncomputable def wt (x : V) : ℝ := (G.degree x : ℝ)⁻¹

theorem rate_nonneg (x u : V) : 0 ≤ rate G x u := by
  unfold rate
  split_ifs <;> positivity

theorem wt_nonneg (x : V) : 0 ≤ wt G x := by unfold wt; positivity

theorem wt_rate_symm (x u : V) : wt G x * rate G x u = wt G u * rate G u x := by
  unfold wt rate
  by_cases h : G.Adj u x
  · rw [ite_eq_left h, ite_eq_left h.symm, mul_comm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, mul_zero, mul_zero]

/-- The number of vertices, as a real number. -/
noncomputable abbrev NN (V : Type*) [Fintype V] : ℝ := Fintype.card V

/-- One step for a single lineage, at double speed. -/
noncomputable def R : Module.End ℝ (V → ℝ) where
  toFun f x := f x + 2 / NN V * ∑ u, rate G x u * (f u - f x)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    have : ∀ u, rate G x u * (f u + g u - (f x + g x)) =
        rate G x u * (f u - f x) + rate G x u * (g u - g x) := fun u => by ring
    simp_rw [this, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have : ∀ u, rate G x u * (c * f u - c * f x) = c * (rate G x u * (f u - f x)) :=
      fun u => by ring
    simp_rw [this, ← Finset.mul_sum]
    ring

theorem R_apply (f : V → ℝ) (x : V) :
    R G f x = f x + 2 / NN V * ∑ u, rate G x u * (f u - f x) := rfl

theorem R_one : R G (fun _ => 1) = fun _ => 1 := by
  funext x
  simp [R_apply]

variable {G}

section Small

variable (hT : ∀ x, 4 * ∑ u, rate G x u ≤ NN V)
include hT

theorem R_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (x : V) : R G f x ≤ R G g x := by
  have hN : 0 < NN V := by
    have : Nonempty V := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  have h1 : ∀ f : V → ℝ, R G f x =
      (1 - 2 / NN V * ∑ u, rate G x u) * f x + 2 / NN V * ∑ u, rate G x u * f u := by
    intro f
    rw [R_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [h1, h1]
  have h2 : 2 / NN V * ∑ u, rate G x u ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hN]
    have h3 : 0 ≤ ∑ u, rate G x u := Finset.sum_nonneg fun u _ => rate_nonneg G x u
    linarith [hT x]
  refine add_le_add (mul_le_mul_of_nonneg_left (h x) (by linarith)) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (rate_nonneg G x u)

theorem R_pow_mono (k : ℕ) {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (x : V) :
    (R G ^ k) f x ≤ (R G ^ k) g x := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    rw [pow_succ']
    exact R_mono hT ih x

end Small

/-! ### The weighted inner product -/

variable (G) in
/-- `⟨f, g⟩ = ∑ f g / deg`. -/
noncomputable def ip (f g : V → ℝ) : ℝ := ∑ x, wt G x * (f x * g x)

theorem ip_comm (f g : V → ℝ) : ip G f g = ip G g f :=
  Finset.sum_congr rfl fun x _ => by ring

theorem ip_R (f g : V → ℝ) : ip G (R G f) g = ip G f (R G g) := by
  have h : ∀ f g : V → ℝ, ip G (R G f) g = ip G f g +
      2 / NN V * (∑ x, ∑ u, wt G x * rate G x u * (f u * g x) -
        ∑ x, ∑ u, wt G x * rate G x u * (f x * g x)) := by
    intro f g
    unfold ip
    simp_rw [R_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [h, ip_comm f (R G g), h, ip_comm g f]
  congr 3
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
    rw [wt_rate_symm G u x]
    ring
  · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by ring

theorem ip_R_pow (k : ℕ) (f g : V → ℝ) : ip G ((R G ^ k) f) g = ip G f ((R G ^ k) g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    have h1 : (R G ^ (k + 1)) f = R G ((R G ^ k) f) := by rw [pow_succ']; rfl
    have h2 : (R G ^ (k + 1)) g = (R G ^ k) (R G g) := by rw [pow_succ]; rfl
    rw [h1, h2, ip_R, ih]

theorem R_pow_one (k : ℕ) : (R G ^ k) (fun _ => 1) = fun _ => 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change R G ((R G ^ k) _) = _
    rw [ih, R_one]

theorem ip_self_nonneg (f : V → ℝ) : 0 ≤ ip G f f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg G x) (mul_self_nonneg _)

/-- At double speed the walk is still lazy enough to be positive. -/
theorem ip_R_self_nonneg (hT : ∀ x, 4 * ∑ u, rate G x u ≤ NN V) (f : V → ℝ) :
    0 ≤ ip G f (R G f) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [ip]
  have hN : 0 < NN V := by exact_mod_cast Fintype.card_pos
  have h1 : ip G f (R G f) = ip G f f +
      2 / NN V * ∑ x, ∑ u, wt G x * rate G x u * (f u * f x - f x * f x) := by
    unfold ip
    simp_rw [R_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by ring
  have h2 : ∑ x, ∑ u, wt G x * rate G x u * (f u * f u) =
      ∑ x, ∑ u, wt G x * rate G x u * (f x * f x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by
      rw [wt_rate_symm G u x]
  have h3 : -(2 * ∑ x, ∑ u, wt G x * rate G x u * (f x * f x)) ≤
      ∑ x, ∑ u, wt G x * rate G x u * (f u * f x - f x * f x) := by
    have h4 : 0 ≤ ∑ x, ∑ u, wt G x * rate G x u * ((f u + f x) * (f u + f x)) :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun u _ =>
        mul_nonneg (mul_nonneg (wt_nonneg G x) (rate_nonneg G x u)) (mul_self_nonneg _)
    have h5 : ∑ x, ∑ u, wt G x * rate G x u * ((f u + f x) * (f u + f x)) =
        ∑ x, ∑ u, wt G x * rate G x u * (f u * f u) +
        (2 * ∑ x, ∑ u, wt G x * rate G x u * (f u * f x - f x * f x)) +
        3 * ∑ x, ∑ u, wt G x * rate G x u * (f x * f x) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by ring
    rw [h5, h2] at h4
    linarith
  have h6 : ∑ x, ∑ u, wt G x * rate G x u * (f x * f x) ≤ NN V / 4 * ip G f f := by
    unfold ip
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have : ∑ u, wt G x * rate G x u * (f x * f x) =
        (∑ u, rate G x u) * (wt G x * (f x * f x)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right (by linarith [hT x]) ?_
    exact mul_nonneg (wt_nonneg G x) (mul_self_nonneg _)
  rw [h1]
  have h7 : 2 / NN V * -(2 * (NN V / 4 * ip G f f)) ≤
      2 / NN V * ∑ x, ∑ u, wt G x * rate G x u * (f u * f x - f x * f x) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h8 : 2 / NN V * -(2 * (NN V / 4 * ip G f f)) = - ip G f f := by
    field_simp
    ring
  linarith

variable (G) in
/-- The total weight. -/
noncomputable def tot : ℝ := ∑ x, wt G x

/-- `⟨1, f⟩² ≤ ⟨1, 1⟩ ⟨f, M f⟩` for a positive symmetric `M` that fixes constants. -/
theorem sq_le_ip_aux (M : Module.End ℝ (V → ℝ)) (hM : M (fun _ => 1) = fun _ => 1)
    (hs : ∀ f g, ip G (M f) g = ip G f (M g)) (hp : ∀ f, 0 ≤ ip G f (M f)) (h0 : 0 < tot G)
    (f : V → ℝ) : (ip G (fun _ => 1) f) ^ 2 ≤ tot G * ip G f (M f) := by
  set a := ip G (fun _ => 1) f with ha
  have h1 : ip G (fun _ => 1) (M f) = a := by rw [← hs, hM]
  have h2 := hp (tot G • f - a • fun _ => 1)
  have h3 : ip G (tot G • f - a • fun _ => 1) (M (tot G • f - a • fun _ => 1)) =
      tot G ^ 2 * ip G f (M f) - tot G * a * ip G (fun _ => 1) f -
        tot G * a * ip G (fun _ => 1) (M f) + a ^ 2 * tot G := by
    rw [map_sub, map_smul, map_smul, hM]
    unfold ip tot
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, one_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h3, h1, ← ha] at h2
  have h4 : 0 ≤ tot G * (tot G * ip G f (M f) - a ^ 2) := by linarith
  have h5 := nonneg_of_mul_nonneg_right h4 h0
  linarith

theorem sq_le_ip (hT : ∀ x, 4 * ∑ u, rate G x u ≤ NN V) (h0 : 0 < tot G) (k : ℕ) (f : V → ℝ) :
    (ip G (fun _ => 1) f) ^ 2 ≤ tot G * ip G f ((R G ^ k) f) := by
  have h1 : ∀ j, ip G (fun _ => 1) ((R G ^ j) f) = ip G (fun _ => 1) f := fun j => by
    rw [← ip_R_pow, R_pow_one]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h2 := sq_le_ip_aux (G := G) 1 rfl (fun _ _ => rfl) ip_self_nonneg h0 ((R G ^ j) f)
    rw [h1] at h2
    refine h2.trans (le_of_eq ?_)
    rw [two_mul, pow_add]
    change _ * ip G ((R G ^ j) f) ((R G ^ j) f) = _ * ip G f ((R G ^ j) ((R G ^ j) f))
    rw [ip_R_pow]
  · have h2 := sq_le_ip_aux (G := G) (R G) (R_one G) ip_R (ip_R_self_nonneg hT) h0 ((R G ^ j) f)
    rw [h1] at h2
    refine h2.trans (le_of_eq ?_)
    have h3 : (R G ^ (2 * j + 1)) f = (R G ^ j) (R G ((R G ^ j) f)) := by
      rw [show 2 * j + 1 = j + (1 + j) by ring, pow_add, pow_add, pow_one]
      rfl
    rw [h3, ip_R_pow]

/-! ### Reaching the vertex `z` -/

/-- The point mass at `z`. -/
def pt (z x : V) : ℝ := if x = z then 1 else 0

variable (G) in
/-- The stationary probability of `z`. -/
noncomputable def stat (z : V) : ℝ := wt G z / tot G

theorem ip_pt (f : V → ℝ) (z : V) : ip G (pt z) f = wt G z * f z := by
  unfold ip pt
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- **Return probabilities** are at least the stationary probability. -/
theorem stat_le_return (hT : ∀ x, 4 * ∑ u, rate G x u ≤ NN V) {z : V} (hz : 0 < wt G z) (k : ℕ) :
    stat G z ≤ (R G ^ k) (pt z) z := by
  have h0 : 0 < tot G := hz.trans_le
    (Finset.single_le_sum (f := fun x => wt G x) (fun x _ => wt_nonneg G x) (mem_univ z))
  have h1 := sq_le_ip hT h0 k (pt z)
  rw [ip_comm, ip_pt, ip_pt, mul_one] at h1
  unfold stat
  rw [div_le_iff₀ h0]
  have h2 : wt G z * wt G z ≤ wt G z * ((R G ^ k) (pt z) z * tot G) := by linarith [sq (wt G z)]
  exact le_of_mul_le_mul_left h2 hz

variable (G) in
/-- The probability that `z` has not been reached after `k` steps. -/
noncomputable def miss (z : V) : ℕ → V → ℝ
  | 0, x => if x = z then 0 else 1
  | k + 1, x => if x = z then 0 else R G (miss z k) x

theorem miss_self (z : V) (k : ℕ) : miss G z k z = 0 := by
  cases k <;> simp [miss]

theorem miss_succ_of_ne {z x : V} (h : x ≠ z) (k : ℕ) :
    miss G z (k + 1) x = R G (miss G z k) x := by
  simp [miss, h]

section Small

variable (hT : ∀ x, 4 * ∑ u, rate G x u ≤ NN V)
include hT

theorem miss_nonneg (z : V) (k : ℕ) (x : V) : 0 ≤ miss G z k x := by
  induction k generalizing x with
  | zero => simp only [miss]; split_ifs <;> norm_num
  | succ k ih =>
    by_cases h : x = z
    · rw [h, miss_self]
    · rw [miss_succ_of_ne h]
      have := R_mono hT (f := fun _ => 0) ih x
      have h0 : R G (fun _ => 0) = fun _ => 0 := map_zero (R G)
      rwa [h0] at this

theorem miss_le_one (z : V) (k : ℕ) (x : V) : miss G z k x ≤ 1 := by
  induction k generalizing x with
  | zero => simp only [miss]; split_ifs <;> norm_num
  | succ k ih =>
    by_cases h : x = z
    · rw [h, miss_self]; norm_num
    · rw [miss_succ_of_ne h]
      have := R_mono hT (g := fun _ => 1) ih x
      rwa [R_one] at this

theorem miss_anti (z : V) (k : ℕ) (x : V) : miss G z (k + 1) x ≤ miss G z k x := by
  induction k generalizing x with
  | zero =>
    by_cases h : x = z
    · rw [h, miss_self, miss_self]
    · have h1 := miss_le_one hT z 1 x
      simpa [miss, h] using h1
  | succ k ih =>
    by_cases h : x = z
    · rw [h, miss_self, miss_self]
    · rw [miss_succ_of_ne h, miss_succ_of_ne h]
      exact R_mono hT ih x

theorem miss_antitone (z : V) (x : V) : Antitone fun k => miss G z k x :=
  antitone_nat_of_succ_le fun k => miss_anti hT z k x

/-- The strong Markov property at the first visit to `z`. -/
theorem le_R_pow_pt {z : V} (hz : 0 < wt G z) (k : ℕ) (x : V) :
    stat G z * (1 - miss G z k x) ≤ (R G ^ k) (pt z) x := by
  induction k generalizing x with
  | zero =>
    by_cases h : x = z
    · subst h
      have := stat_le_return hT hz 0
      rw [miss_self]
      simpa using this
    · simp [miss, pt, h]
  | succ k ih =>
    by_cases h : x = z
    · subst h
      rw [miss_self, sub_zero, mul_one]
      exact stat_le_return hT hz (k + 1)
    · have h1 := R_mono hT ih x
      have h2 : R G (fun x => stat G z * (1 - miss G z k x)) =
          fun x => stat G z * (1 - R G (miss G z k) x) := by
        have : (fun x => stat G z * (1 - miss G z k x)) =
            stat G z • ((fun _ => (1 : ℝ)) - miss G z k) := by
          funext y
          simp
        rw [this, map_smul, map_sub, R_one]
        funext y
        simp
      rw [h2] at h1
      rw [miss_succ_of_ne h, pow_succ']
      exact h1

/-- **Markov's inequality** for the time to reach `z`: `h` is an upper bound for the mean time. -/
theorem miss_le {z : V} {h : V → ℝ} (hh : ∀ x, 0 ≤ h x)
    (hL : ∀ x, x ≠ z → ∑ u, rate G x u * (h u - h x) ≤ -1) (k : ℕ) (x : V) :
    miss G z k x ≤ NN V / 2 * h x / (k + 1) := by
  have hN : 0 < NN V := by
    have : Nonempty V := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  have h1 : ∀ k x, ∑ j ∈ range k, miss G z j x ≤ NN V / 2 * h x := by
    intro k
    induction k with
    | zero =>
      intro x
      simpa using mul_nonneg (by positivity) (hh x)
    | succ k ih =>
      intro x
      by_cases hx : x = z
      · rw [hx, Finset.sum_congr rfl fun j _ => miss_self z j]
        simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ NN V / 2) (hh z)
      · rw [Finset.sum_range_succ', Finset.sum_congr rfl fun j _ => miss_succ_of_ne hx j]
        have h2 := R_mono hT ih x
        have h3 : R G (fun x => ∑ j ∈ range k, miss G z j x) x =
            ∑ j ∈ range k, R G (miss G z j) x := by
          have : (fun x => ∑ j ∈ range k, miss G z j x) = ∑ j ∈ range k, miss G z j := by
            funext y
            rw [Finset.sum_apply]
          rw [this, map_sum, Finset.sum_apply]
        have h4 : R G (fun x => NN V / 2 * h x) x ≤ NN V / 2 * h x - 1 := by
          rw [R_apply]
          have h5 : ∑ u, rate G x u * (NN V / 2 * h u - NN V / 2 * h x) =
              NN V / 2 * ∑ u, rate G x u * (h u - h x) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => by ring
          rw [h5, ← mul_assoc]
          have h6 : 2 / NN V * (NN V / 2) = 1 := by field_simp
          rw [h6]
          linarith [hL x hx]
        rw [h3] at h2
        have h7 : miss G z 0 x ≤ 1 := miss_le_one hT z 0 x
        linarith
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (h1 (k + 1) x)
  have h2 : ∑ _j ∈ range (k + 1), miss G z k x ≤ ∑ j ∈ range (k + 1), miss G z j x :=
    Finset.sum_le_sum fun j hj => miss_antitone hT z x (Nat.lt_succ_iff.1 (mem_range.1 hj))
  refine le_trans (le_of_eq ?_) h2
  simp [mul_comm]

end Small

end Fixation

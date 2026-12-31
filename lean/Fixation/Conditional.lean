import Fixation.Compare
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
A general upper bound for the time to fixation, given fixation.

Let `ρ X` be the probability that the mutants take over from the set `X`.  For fitness `r ≥ 1` it
grows with `X`, and it does not change on average.  So a decreasing function `F` of `X` loses, when
it is multiplied by `ρ`, at least `ρ` times what it loses alone.  The function `ρ * log (Ψ / ρ)`
loses at least `ρ` times the relative loss of `Ψ`; at a state from which fixation has probability
`ρ` it only costs `log (1 / ρ)`.  Together these two functions bound the conditional time from
every starting vertex.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Fixation

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The fixation probability grows with the set of mutants -/

theorem fix_le_one [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (X : Finset V) :
    fix G r X ≤ 1 :=
  fix_le hd hr (h := fun _ => 1) (fun _ => zero_le_one) le_rfl
    (fun Z _ _ => (bdOp_const hd hr 1 Z).le) X

theorem fix_nonneg [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (X : Finset V) :
    0 ≤ fix G r X := (taken_nonneg hr 0 X).trans (taken_le_fix hd hr 0 X)

theorem fix_pos (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r) {X : Finset V}
    (hX : X.Nonempty) : 0 < fix G r X := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  exact (taken_pos hG hd hr (Fintype.card V) hX (by omega)).trans_le (taken_le_fix hd hr _ X)

/-- An edge that leaves a set. -/
theorem exists_leaving (hG : G.Connected) {X : Finset V} (h0 : X.Nonempty) (h1 : X ≠ univ) :
    ∃ u ∈ X, ∃ v ∉ X, G.Adj u v := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ : ∃ b, b ∉ X := by
    by_contra h
    push Not at h
    exact h1 (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨p⟩ := hG.preconnected a b
  obtain ⟨d, -, hu, hv⟩ := p.exists_boundary_dart (X : Set V) (by simpa using ha)
    (by simpa using hb)
  rw [Finset.mem_coe] at hu hv
  exact ⟨d.fst, hu, d.snd, hv, d.adj⟩

/-- The set of mutants after an extra reproduction of `u` onto `v` that only a mutant can use. -/
def extra (X : Finset V) (u v : V) : Finset V := if u ∈ X then insert v X else X

theorem replace_subset {X Y : Finset V} (h : X ⊆ Y) (u v : V) : replace X u v ⊆ replace Y u v := by
  unfold replace
  by_cases hX : u ∈ X
  · rw [ite_eq_left hX, ite_eq_left (h hX)]
    exact Finset.insert_subset_insert v h
  · rw [ite_eq_right hX]
    split_ifs
    · exact ((Finset.erase_subset v X).trans h).trans (Finset.subset_insert v Y)
    · exact Finset.erase_subset_erase v h

theorem extra_subset {X Y : Finset V} (h : X ⊆ Y) (u v : V) : extra X u v ⊆ extra Y u v := by
  unfold extra
  by_cases hX : u ∈ X
  · rw [ite_eq_left hX, ite_eq_left (h hX)]
    exact Finset.insert_subset_insert v h
  · rw [ite_eq_right hX]
    split_ifs
    · exact h.trans (Finset.subset_insert v Y)
    · exact h

/-- A function that does not change on average, written with the two kinds of reproduction. -/
theorem sum_extra [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r)
    {p : Finset V → ℝ} (hp : bdOp G r p = p) (X : Finset V) :
    ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ)⁻¹ *
      ((p (replace X u v) - p X) + (r - 1) * (p (extra X u v) - p X)) = 0 := by
  have hS : 0 < ∑ w, fitR r X w := Finset.sum_pos (fun w _ => fitR_pos hr X w) univ_nonempty
  have h1 : bdOp G r p X - p X = ∑ u, ∑ v ∈ G.neighborFinset u,
      fitR r X u / (∑ w, fitR r X w) * (G.degree u : ℝ)⁻¹ * (p (replace X u v) - p X) := by
    conv_lhs => rw [← bdOp_const hd hr (p X) X]
    unfold bdOp
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hp, sub_self] at h1
  have h2 : ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ)⁻¹ *
      ((p (replace X u v) - p X) + (r - 1) * (p (extra X u v) - p X)) =
      (∑ w, fitR r X w) * ∑ u, ∑ v ∈ G.neighborFinset u,
        fitR r X u / (∑ w, fitR r X w) * (G.degree u : ℝ)⁻¹ * (p (replace X u v) - p X) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h3 : (∑ w, fitR r X w) * (fitR r X u / (∑ w, fitR r X w) * (G.degree u : ℝ)⁻¹ *
        (p (replace X u v) - p X)) =
        (G.degree u : ℝ)⁻¹ * (fitR r X u * (p (replace X u v) - p X)) := by
      field_simp
    rw [h3]
    congr 1
    unfold extra fitR
    by_cases hu : u ∈ X
    · have h4 : replace X u v = insert v X := ite_eq_left hu
      rw [ite_eq_left hu, ite_eq_left hu, h4]
      ring
    · rw [ite_eq_right hu, ite_eq_right hu]
      ring
  rw [h2, ← h1, mul_zero]

/-- **For fitness `r ≥ 1` the fixation probability grows with the set of mutants.** -/
theorem fix_mono (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 1 ≤ r)
    {X Y : Finset V} (h : X ⊆ Y) : fix G r X ≤ fix G r Y := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have hr0 : 0 < r := by linarith
  set p := fix G r with hp
  -- the pairs with the largest difference, and among them one with the largest `Y`
  let S : Finset (Finset V × Finset V) := univ.filter fun P => P.1 ⊆ P.2
  have hS : S.Nonempty := ⟨(X, Y), Finset.mem_filter.2 ⟨mem_univ _, h⟩⟩
  obtain ⟨P₀, hP₀, hmax⟩ := Finset.exists_max_image S (fun P => p P.1 - p P.2) hS
  set M := p P₀.1 - p P₀.2 with hM
  suffices hM0 : M ≤ 0 by
    have := hmax (X, Y) (Finset.mem_filter.2 ⟨mem_univ _, h⟩)
    dsimp only at this
    linarith
  by_contra hM0
  have hM0 : 0 < M := not_le.1 hM0
  let S' : Finset (Finset V × Finset V) := S.filter fun P => p P.1 - p P.2 = M
  have hS' : S'.Nonempty := ⟨P₀, Finset.mem_filter.2 ⟨hP₀, rfl⟩⟩
  obtain ⟨⟨A, B⟩, hAB, hmax'⟩ := Finset.exists_max_image S' (fun P => #P.2) hS'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hAB
  have h1 : A ⊆ B := (Finset.mem_filter.1 h1).2
  have h2 : p A - p B = M := h2
  have hB0 : B.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    have h3 : A = ∅ := Finset.subset_empty.1 h1
    rw [h3, sub_self] at h2
    linarith
  have hB1 : B ≠ univ := by
    rintro rfl
    have h3 : p univ = 1 := fix_univ hd hr0
    have h4 : p A ≤ 1 := fix_le_one hd hr0 A
    linarith
  obtain ⟨u, hu, v, hv, huv⟩ := exists_leaving hG hB0 hB1
  have hle : ∀ C D : Finset V, C ⊆ D → p C - p D ≤ M := fun C D hCD =>
    hmax (C, D) (Finset.mem_filter.2 ⟨mem_univ _, hCD⟩)
  -- every reproduction keeps the difference
  have h3 : ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ)⁻¹ *
      ((M - (p (replace A u v) - p (replace B u v))) +
        (r - 1) * (M - (p (extra A u v) - p (extra B u v)))) = 0 := by
    have h4 := sum_extra hd hr0 (p := p) (bdOp_fix hd hr0) A
    have h5 := sum_extra hd hr0 (p := p) (bdOp_fix hd hr0) B
    rw [← sub_eq_zero.2 (h5.trans h4.symm), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← h2]
    ring
  have h4 : ∀ u v, 0 ≤ (G.degree u : ℝ)⁻¹ *
      ((M - (p (replace A u v) - p (replace B u v))) +
        (r - 1) * (M - (p (extra A u v) - p (extra B u v)))) := fun u v =>
    mul_nonneg (by positivity) (add_nonneg (sub_nonneg.2 (hle _ _ (replace_subset h1 u v)))
      (mul_nonneg (by linarith) (sub_nonneg.2 (hle _ _ (extra_subset h1 u v)))))
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => Finset.sum_nonneg fun v _ => h4 u v).1 h3
    u (mem_univ u)
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => h4 u v).1 h5 v
    ((G.mem_neighborFinset u v).2 huv)
  have hdu : (0 : ℝ) < (G.degree u : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hd u)
  have h7 := (mul_eq_zero.1 h6).resolve_left hdu.ne'
  have h8 := sub_nonneg.2 (hle _ _ (replace_subset h1 u v))
  have h9 := mul_nonneg (by linarith : 0 ≤ r - 1)
    (sub_nonneg.2 (hle _ _ (extra_subset h1 u v)))
  have h10 : p (replace A u v) - p (replace B u v) = M := by linarith
  have h11 := hmax' (replace A u v, replace B u v) (Finset.mem_filter.2
    ⟨Finset.mem_filter.2 ⟨mem_univ _, replace_subset h1 u v⟩, h10⟩)
  have h12 : replace B u v = insert v B := ite_eq_left hu
  dsimp only at h11
  rw [h12, Finset.card_insert_of_notMem hv] at h11
  omega

/-! ### The general bound -/

theorem bdOp_combine [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r)
    (f g k : Finset V → ℝ) (a b c e : ℝ) (X : Finset V) :
    bdOp G r (fun Z => f Z * a + g Z * b + k Z * c + e) X =
      bdOp G r f X * a + bdOp G r g X * b + bdOp G r k X * c + e := by
  have h : (fun Z => f Z * a + g Z * b + k Z * c + e) =
      a • f + b • g + c • k + fun _ => e := by
    funext Z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, bdOp_add, bdOp_add, bdOp_add, bdOp_smul, bdOp_smul, bdOp_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [bdOp_const hd hr]
  ring

/-- Two functions are compared only at the states that can be reached in one step. -/
theorem bdOp_le_of_step {r : ℝ} (hr : 0 < r) {f g : Finset V → ℝ} {X : Finset V}
    (h : ∀ u v, f (replace X u v) ≤ g (replace X u v)) : bdOp G r f X ≤ bdOp G r g X :=
  Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h u v) (coef_nonneg hr X u)

/-- **A bound for the time given fixation, from every starting vertex.**  `F` decreases when mutants
are added, `Ψ` is at least the fixation probability, and at each state the loss of `F` in one step
and `c` times the relative loss of `Ψ` add up to at least 1. -/
theorem conditional_le (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {r : ℝ} (hr : 1 ≤ r)
    {F Ψ : Finset V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF0 : ∀ X, 0 ≤ F X)
    (hF : ∀ X v, F (insert v X) ≤ F X) (hΨ : ∀ X, fix G r X ≤ Ψ X)
    (hl : ∀ X, X ≠ ∅ → X ≠ univ →
      1 ≤ (F X - bdOp G r F X) + c * (1 - bdOp G r Ψ X / Ψ X)) (v : V) :
    fixationTime G r (Measure.dirac {v}) ≤
      ENNReal.ofReal (F {v} + c * Real.log (Ψ {v} / fix G r {v})) := by
  have hne : Nonempty V := hG.nonempty
  have hd := degree_pos_of_connected hG hV
  have hr0 : 0 < r := by linarith
  set p := fix G r with hp
  have hp0 : ∀ X, 0 ≤ p X := fix_nonneg hd hr0
  have hpos : ∀ X : Finset V, X.Nonempty → 0 < p X := fun X hX => fix_pos hG hV hr0 hX
  have hpE : p ∅ = 0 := fix_empty hd hr0
  set f : Finset V → ℝ := fun X => p X * (F X + c * Real.log (Ψ X / p X)) with hf
  have hf0 : ∀ X, 0 ≤ f X := by
    intro X
    rcases Finset.eq_empty_or_nonempty X with rfl | hX
    · simp only [hf, hpE, zero_mul]
      exact le_rfl
    · have h1 := hpos X hX
      refine mul_nonneg h1.le (add_nonneg (hF0 X) (mul_nonneg hc (Real.log_nonneg ?_)))
      rw [one_le_div h1]
      exact hΨ X
  have hstep : ∀ X, X ≠ ∅ → X ≠ univ → bdOp G r f X + p X ≤ f X := by
    intro X hX hX'
    have hpX := hpos X (Finset.ne_empty_iff_nonempty.1 hX)
    have hΨX : 0 < Ψ X := hpX.trans_le (hΨ X)
    set ℓ := Real.log (Ψ X / p X) with hℓ
    -- the tangent at `X`
    set g : Finset V → ℝ := fun Z => p Z * (F X + c * ℓ - c) + F Z * p X +
      Ψ Z * (c * p X / Ψ X) + -(p X * F X) with hg
    have h1 : ∀ u w, f (replace X u w) ≤ g (replace X u w) := by
      intro u w
      set Z := replace X u w with hZ
      have h2 : (p Z - p X) * (F Z - F X) ≤ 0 := by
        by_cases hu : u ∈ X
        · have h3 : Z = insert w X := ite_eq_left hu
          rw [h3]
          exact mul_nonpos_of_nonneg_of_nonpos
            (sub_nonneg.2 (fix_mono hG hV hr (Finset.subset_insert w X)))
            (sub_nonpos.2 (hF X w))
        · have h3 : Z = X.erase w := ite_eq_right hu
          rw [h3]
          refine mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.2 (fix_mono hG hV hr (Finset.erase_subset w X))) (sub_nonneg.2 ?_)
          by_cases hw : w ∈ X
          · have h4 := hF (X.erase w) w
            rwa [Finset.insert_erase hw] at h4
          · rw [Finset.erase_eq_of_notMem hw]
      have h3 : p Z * Real.log (Ψ Z / p Z) ≤ p Z * ℓ + p X * Ψ Z / Ψ X - p Z := by
        have hΨZ : 0 ≤ Ψ Z := (hp0 Z).trans (hΨ Z)
        rcases (hp0 Z).eq_or_lt with h4 | h4
        · rw [← h4, zero_mul, zero_mul, zero_add, sub_zero]
          exact div_nonneg (mul_nonneg hpX.le hΨZ) hΨX.le
        · have h5 : 0 < Ψ Z := h4.trans_le (hΨ Z)
          have h6 := Real.log_le_sub_one_of_pos (div_pos (div_pos h5 h4) (div_pos hΨX hpX))
          rw [Real.log_div (div_pos h5 h4).ne' (div_pos hΨX hpX).ne'] at h6
          have h7 := mul_le_mul_of_nonneg_left h6 h4.le
          have h8 : p Z * (Ψ Z / p Z / (Ψ X / p X) - 1) = p X * Ψ Z / Ψ X - p Z := by
            field_simp
          rw [h8] at h7
          linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hc
      have h5 : c * (p X * Ψ Z / Ψ X) = Ψ Z * (c * p X / Ψ X) := by ring
      simp only [hf, hg]
      linear_combination h2 + h4 + h5
    have h2 := bdOp_le_of_step (G := G) (f := f) (g := g) (X := X) hr0 h1
    rw [hg, bdOp_combine hd hr0 p F Ψ, hp, bdOp_fix hd hr0, ← hp] at h2
    have h3 := mul_le_mul_of_nonneg_left (hl X hX hX') hpX.le
    have h4 : p X * (c * (1 - bdOp G r Ψ X / Ψ X)) =
        c * p X - bdOp G r Ψ X * (c * p X / Ψ X) := by
      field_simp
    have h5 : f X = p X * F X + p X * (c * ℓ) := by
      simp only [hf]
      ring
    rw [h5]
    linear_combination h2 + h3 + h4
  have hpv : 0 < mean (Measure.dirac {v}) p := by
    rw [mean_dirac]
    exact hpos _ (Finset.singleton_nonempty v)
  have h1 := fixationTime_le hG hV hr0 (Measure.dirac {v}) (hlo := p) (hhi := p) (f := f)
    hpE.le (fix_univ hd hr0).le (fun X _ _ => by rw [hp, bdOp_fix hd hr0]) hp0
    (fix_univ hd hr0).ge (fun X _ _ => by rw [hp, bdOp_fix hd hr0]) hf0 hstep hpv
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mean_dirac, mean_dirac]
  have h2 := hpos _ (Finset.singleton_nonempty v)
  simp only [hf]
  rw [mul_div_cancel_left₀ _ h2.ne']

end Fixation

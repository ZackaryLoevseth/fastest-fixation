import Fixation.Evaluate

/-!
The graph on 59 vertices with layers of 1, 4, 7, 15 and 32 vertices: the check of the number tables.
`x0, …, x4` are the numbers of mutants in the layers.  A vertex of layer `j` has degree
4, 8, 19, 39, 46, and `34086, 17043, 7176, 3496, 2964` are `136344` divided by these degrees.
-/

namespace Fixation.G59

open Eval

local infixl:65 " +. " => Nat.add
local infixl:65 " -. " => Nat.sub
local infixl:70 " *. " => Nat.mul

/-- One row of a table: the 33 entries for `x4 = 0, …, 32`. -/
noncomputable def row (T : List ℕ) (x0 x1 x2 x3 : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (nth T (x2 +. 8 *. (x1 +. 5 *. x0))) (1056 *. x3)) (Nat.pow 2 1056 -. 1)

/-- The entry of a table at a state. -/
noncomputable def look (T : List ℕ) (x0 x1 x2 x3 x4 : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (row T x0 x1 x2 x3) (32 *. x4)) 4294967295

/-- A function on the states. -/
abbrev Fun5 := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

/-! Rates at which the layers gain (`U`) and lose (`D`) a mutant, times 136344. -/

noncomputable def U0 : Fun5 := fun x0 x1 _ _ _ => (1 -. x0) *. (17043 *. x1)
noncomputable def U1 : Fun5 := fun x0 x1 x2 _ _ => (4 -. x1) *. (34086 *. x0 +. 7176 *. x2)
noncomputable def U2 : Fun5 := fun _ x1 x2 x3 _ => (7 -. x2) *. (17043 *. x1 +. 3496 *. x3)
noncomputable def U3 : Fun5 := fun _ _ x2 x3 x4 => (15 -. x3) *. (7176 *. x2 +. 2964 *. x4)
noncomputable def U4 : Fun5 := fun _ _ _ x3 x4 => (32 -. x4) *. (3496 *. x3 +. 2964 *. x4)
noncomputable def D0 : Fun5 := fun x0 x1 _ _ _ => x0 *. (17043 *. (4 -. x1))
noncomputable def D1 : Fun5 := fun x0 x1 x2 _ _ =>
  x1 *. (34086 *. (1 -. x0) +. 7176 *. (7 -. x2))
noncomputable def D2 : Fun5 := fun _ x1 x2 x3 _ =>
  x2 *. (17043 *. (4 -. x1) +. 3496 *. (15 -. x3))
noncomputable def D3 : Fun5 := fun _ _ x2 x3 x4 =>
  x3 *. (7176 *. (7 -. x2) +. 2964 *. (32 -. x4))
noncomputable def D4 : Fun5 := fun _ _ _ x3 x4 =>
  x4 *. (3496 *. (15 -. x3) +. 2964 *. (32 -. x4))

/-- The number of mutants. -/
noncomputable def sz : Fun5 := fun x0 x1 x2 x3 x4 => x0 +. x1 +. x2 +. x3 +. x4

/-- The rates are evaluated once and handed to `k`. -/
noncomputable def withRates (x0 x1 x2 x3 x4 : ℕ)
    (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  force (U0 x0 x1 x2 x3 x4) fun u0 => force (U1 x0 x1 x2 x3 x4) fun u1 =>
  force (U2 x0 x1 x2 x3 x4) fun u2 => force (U3 x0 x1 x2 x3 x4) fun u3 =>
  force (U4 x0 x1 x2 x3 x4) fun u4 => force (D0 x0 x1 x2 x3 x4) fun d0 =>
  force (D1 x0 x1 x2 x3 x4) fun d1 => force (D2 x0 x1 x2 x3 x4) fun d2 =>
  force (D3 x0 x1 x2 x3 x4) fun d3 => force (D4 x0 x1 x2 x3 x4) fun d4 =>
  k u0 u1 u2 u3 u4 d0 d1 d2 d3 d4

/-- `F` at the states with one more mutant, weighted by `u0, …, u4`. -/
noncomputable def above (F : Fun5) (x0 x1 x2 x3 x4 u0 u1 u2 u3 u4 : ℕ) : ℕ :=
  u0 *. F (x0 +. 1) x1 x2 x3 x4 +. u1 *. F x0 (x1 +. 1) x2 x3 x4 +. u2 *. F x0 x1 (x2 +. 1) x3 x4 +.
    u3 *. F x0 x1 x2 (x3 +. 1) x4 +. u4 *. F x0 x1 x2 x3 (x4 +. 1)

/-- `F` at the states with one mutant fewer, weighted by `d0, …, d4`. -/
noncomputable def below (F : Fun5) (x0 x1 x2 x3 x4 d0 d1 d2 d3 d4 : ℕ) : ℕ :=
  d0 *. F (x0 -. 1) x1 x2 x3 x4 +. d1 *. F x0 (x1 -. 1) x2 x3 x4 +. d2 *. F x0 x1 (x2 -. 1) x3 x4 +.
    d3 *. F x0 x1 x2 (x3 -. 1) x4 +. d4 *. F x0 x1 x2 x3 (x4 -. 1)

/-- The four inequalities at one state that make `(F0, F1, F2)` an upper solution for the source
`(g0, g1, g2)`, for all fitness values from 1 to 1.01. -/
noncomputable def superAt (m : ℕ) (F0 F1 F2 g0 g1 g2 : Fun5) (x0 x1 x2 x3 x4 : ℕ) : Bool :=
  force (sz x0 x1 x2 x3 x4) fun s => orElse (Nat.beq s 0) <| orElse (Nat.beq s 59) <|
  withRates x0 x1 x2 x3 x4 fun u0 u1 u2 u3 u4 d0 d1 d2 d3 d4 =>
  force (m *. (u0 +. u1 +. u2 +. u3 +. u4)) fun u =>
  force (m *. (d0 +. d1 +. d2 +. d3 +. d4)) fun d =>
  force (u +. d) fun S => force (101 *. u +. 100 *. d) fun S' =>
  force (136344 *. (5900 +. s)) fun P' =>
  force (F0 x0 x1 x2 x3 x4) fun f0 => force (m *. above F0 x0 x1 x2 x3 x4 u0 u1 u2 u3 u4) fun a0 =>
  force (m *. below F0 x0 x1 x2 x3 x4 d0 d1 d2 d3 d4) fun b0 => force (g0 x0 x1 x2 x3 x4) fun c0 =>
  also (Nat.ble (a0 +. b0 +. 8044296 *. c0) (S *. f0)) <|
  force (F1 x0 x1 x2 x3 x4) fun f1 => force (m *. above F1 x0 x1 x2 x3 x4 u0 u1 u2 u3 u4) fun a1 =>
  force (m *. below F1 x0 x1 x2 x3 x4 d0 d1 d2 d3 d4) fun b1 => force (g1 x0 x1 x2 x3 x4) fun c1 =>
  also (Nat.ble (200 *. (a1 +. b1 +. 8044296 *. c1) +. (101 *. a0 +. 100 *. b0 +. P' *. c0))
    (200 *. (S *. f1) +. S' *. f0)) <|
  force (F2 x0 x1 x2 x3 x4) fun f2 => force (m *. above F2 x0 x1 x2 x3 x4 u0 u1 u2 u3 u4) fun a2 =>
  force (m *. below F2 x0 x1 x2 x3 x4 d0 d1 d2 d3 d4) fun b2 => force (g2 x0 x1 x2 x3 x4) fun c2 =>
  also (Nat.ble (100 *. (a2 +. b2 +. 8044296 *. c2) +. 2 *. (101 *. a1 +. 100 *. b1 +. P' *. c1))
    (100 *. (S *. f2) +. 2 *. (S' *. f1)))
  (Nat.ble (101 *. a2 +. 100 *. b2 +. P' *. c2) (S' *. f2))

/-- The four opposite inequalities at one state, which make `(F0, F1, F2)` a lower solution without
source, for all fitness values from 1 to 1.01. -/
noncomputable def subAt (F0 F1 F2 : Fun5) (x0 x1 x2 x3 x4 : ℕ) : Bool :=
  withRates x0 x1 x2 x3 x4 fun u0 u1 u2 u3 u4 d0 d1 d2 d3 d4 =>
  force (u0 +. u1 +. u2 +. u3 +. u4) fun u => force (d0 +. d1 +. d2 +. d3 +. d4) fun d =>
  force (u +. d) fun S => force (101 *. u +. 100 *. d) fun S' =>
  force (F0 x0 x1 x2 x3 x4) fun f0 => force (above F0 x0 x1 x2 x3 x4 u0 u1 u2 u3 u4) fun a0 =>
  force (below F0 x0 x1 x2 x3 x4 d0 d1 d2 d3 d4) fun b0 =>
  also (Nat.ble (S *. f0) (a0 +. b0)) <|
  force (F1 x0 x1 x2 x3 x4) fun f1 => force (above F1 x0 x1 x2 x3 x4 u0 u1 u2 u3 u4) fun a1 =>
  force (below F1 x0 x1 x2 x3 x4 d0 d1 d2 d3 d4) fun b1 =>
  also (Nat.ble (200 *. (S *. f1) +. S' *. f0) (200 *. (a1 +. b1) +. (101 *. a0 +. 100 *. b0))) <|
  force (F2 x0 x1 x2 x3 x4) fun f2 => force (above F2 x0 x1 x2 x3 x4 u0 u1 u2 u3 u4) fun a2 =>
  force (below F2 x0 x1 x2 x3 x4 d0 d1 d2 d3 d4) fun b2 =>
  also (Nat.ble (100 *. (S *. f2) +. 2 *. (S' *. f1))
    (100 *. (a2 +. b2) +. 2 *. (101 *. a1 +. 100 *. b1)))
  (Nat.ble (S' *. f2) (101 *. a2 +. 100 *. b2))

/-- The three inequalities at one state that make `(F0, F1)` an upper solution for the constant
source `g`, for all fitness values from 1 to 1.01. -/
noncomputable def superAt' (g : ℕ) (F0 F1 : Fun5) (x0 x1 x2 x3 x4 : ℕ) : Bool :=
  force (sz x0 x1 x2 x3 x4) fun s => orElse (Nat.beq s 0) <| orElse (Nat.beq s 59) <|
  withRates x0 x1 x2 x3 x4 fun u0 u1 u2 u3 u4 d0 d1 d2 d3 d4 =>
  force (u0 +. u1 +. u2 +. u3 +. u4) fun u => force (d0 +. d1 +. d2 +. d3 +. d4) fun d =>
  force (u +. d) fun S => force (101 *. u +. 100 *. d) fun S' =>
  force (8044296 *. g) fun P => force (136344 *. (5900 +. s) *. g) fun P' =>
  force (F0 x0 x1 x2 x3 x4) fun f0 => force (above F0 x0 x1 x2 x3 x4 u0 u1 u2 u3 u4) fun a0 =>
  force (below F0 x0 x1 x2 x3 x4 d0 d1 d2 d3 d4) fun b0 =>
  also (Nat.ble (a0 +. b0 +. P) (S *. f0)) <|
  force (F1 x0 x1 x2 x3 x4) fun f1 => force (above F1 x0 x1 x2 x3 x4 u0 u1 u2 u3 u4) fun a1 =>
  force (below F1 x0 x1 x2 x3 x4 d0 d1 d2 d3 d4) fun b1 =>
  also (Nat.ble (100 *. (a1 +. b1 +. P) +. (101 *. a0 +. 100 *. b0 +. P'))
    (100 *. (S *. f1) +. S' *. f0))
  (Nat.ble (101 *. a1 +. 100 *. b1 +. P') (S' *. f1))

/-- `p` holds at all states with given `x0`, `x1`. -/
noncomputable def allFrom (x0 x1 : ℕ) (p : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  allLt 8 fun x2 => allLt 16 fun x3 => allLt 33 fun x4 => p x0 x1 x2 x3 x4

/-! ### What the checks say -/

/-- The total rate up. -/
noncomputable def UU : Fun5 := fun x0 x1 x2 x3 x4 =>
  U0 x0 x1 x2 x3 x4 + U1 x0 x1 x2 x3 x4 + U2 x0 x1 x2 x3 x4 + U3 x0 x1 x2 x3 x4 + U4 x0 x1 x2 x3 x4

/-- The total rate down. -/
noncomputable def DD : Fun5 := fun x0 x1 x2 x3 x4 =>
  D0 x0 x1 x2 x3 x4 + D1 x0 x1 x2 x3 x4 + D2 x0 x1 x2 x3 x4 + D3 x0 x1 x2 x3 x4 + D4 x0 x1 x2 x3 x4

/-- `F` at the states with one more mutant, weighted by the rates. -/
noncomputable def AA (F : Fun5) : Fun5 := fun x0 x1 x2 x3 x4 =>
  above F x0 x1 x2 x3 x4 (U0 x0 x1 x2 x3 x4) (U1 x0 x1 x2 x3 x4) (U2 x0 x1 x2 x3 x4)
    (U3 x0 x1 x2 x3 x4) (U4 x0 x1 x2 x3 x4)

/-- `F` at the states with one mutant fewer, weighted by the rates. -/
noncomputable def BB (F : Fun5) : Fun5 := fun x0 x1 x2 x3 x4 =>
  below F x0 x1 x2 x3 x4 (D0 x0 x1 x2 x3 x4) (D1 x0 x1 x2 x3 x4) (D2 x0 x1 x2 x3 x4)
    (D3 x0 x1 x2 x3 x4) (D4 x0 x1 x2 x3 x4)

theorem superAt_iff {m : ℕ} {F0 F1 F2 g0 g1 g2 : Fun5} {x0 x1 x2 x3 x4 : ℕ} :
    superAt m F0 F1 F2 g0 g1 g2 x0 x1 x2 x3 x4 = true ↔
      x0 + x1 + x2 + x3 + x4 = 0 ∨ x0 + x1 + x2 + x3 + x4 = 59 ∨
      m * AA F0 x0 x1 x2 x3 x4 + m * BB F0 x0 x1 x2 x3 x4 + 8044296 * g0 x0 x1 x2 x3 x4 ≤
        (m * UU x0 x1 x2 x3 x4 + m * DD x0 x1 x2 x3 x4) * F0 x0 x1 x2 x3 x4 ∧
      200 * (m * AA F1 x0 x1 x2 x3 x4 + m * BB F1 x0 x1 x2 x3 x4 + 8044296 * g1 x0 x1 x2 x3 x4) +
          (101 * (m * AA F0 x0 x1 x2 x3 x4) + 100 * (m * BB F0 x0 x1 x2 x3 x4) +
            136344 * (5900 + (x0 + x1 + x2 + x3 + x4)) * g0 x0 x1 x2 x3 x4) ≤
        200 * ((m * UU x0 x1 x2 x3 x4 + m * DD x0 x1 x2 x3 x4) * F1 x0 x1 x2 x3 x4) +
          (101 * (m * UU x0 x1 x2 x3 x4) + 100 * (m * DD x0 x1 x2 x3 x4)) * F0 x0 x1 x2 x3 x4 ∧
      100 * (m * AA F2 x0 x1 x2 x3 x4 + m * BB F2 x0 x1 x2 x3 x4 + 8044296 * g2 x0 x1 x2 x3 x4) +
          2 * (101 * (m * AA F1 x0 x1 x2 x3 x4) + 100 * (m * BB F1 x0 x1 x2 x3 x4) +
            136344 * (5900 + (x0 + x1 + x2 + x3 + x4)) * g1 x0 x1 x2 x3 x4) ≤
        100 * ((m * UU x0 x1 x2 x3 x4 + m * DD x0 x1 x2 x3 x4) * F2 x0 x1 x2 x3 x4) +
          2 * ((101 * (m * UU x0 x1 x2 x3 x4) + 100 * (m * DD x0 x1 x2 x3 x4)) *
            F1 x0 x1 x2 x3 x4) ∧
      101 * (m * AA F2 x0 x1 x2 x3 x4) + 100 * (m * BB F2 x0 x1 x2 x3 x4) +
            136344 * (5900 + (x0 + x1 + x2 + x3 + x4)) * g2 x0 x1 x2 x3 x4 ≤
        (101 * (m * UU x0 x1 x2 x3 x4) + 100 * (m * DD x0 x1 x2 x3 x4)) * F2 x0 x1 x2 x3 x4 := by
  simp only [superAt, withRates, force_eq, orElse_iff, also_iff, Nat.beq_eq, Nat.ble_eq]
  exact Iff.rfl

theorem subAt_iff {F0 F1 F2 : Fun5} {x0 x1 x2 x3 x4 : ℕ} :
    subAt F0 F1 F2 x0 x1 x2 x3 x4 = true ↔
      (UU x0 x1 x2 x3 x4 + DD x0 x1 x2 x3 x4) * F0 x0 x1 x2 x3 x4 ≤
        AA F0 x0 x1 x2 x3 x4 + BB F0 x0 x1 x2 x3 x4 ∧
      200 * ((UU x0 x1 x2 x3 x4 + DD x0 x1 x2 x3 x4) * F1 x0 x1 x2 x3 x4) +
          (101 * UU x0 x1 x2 x3 x4 + 100 * DD x0 x1 x2 x3 x4) * F0 x0 x1 x2 x3 x4 ≤
        200 * (AA F1 x0 x1 x2 x3 x4 + BB F1 x0 x1 x2 x3 x4) +
          (101 * AA F0 x0 x1 x2 x3 x4 + 100 * BB F0 x0 x1 x2 x3 x4) ∧
      100 * ((UU x0 x1 x2 x3 x4 + DD x0 x1 x2 x3 x4) * F2 x0 x1 x2 x3 x4) +
          2 * ((101 * UU x0 x1 x2 x3 x4 + 100 * DD x0 x1 x2 x3 x4) * F1 x0 x1 x2 x3 x4) ≤
        100 * (AA F2 x0 x1 x2 x3 x4 + BB F2 x0 x1 x2 x3 x4) +
          2 * (101 * AA F1 x0 x1 x2 x3 x4 + 100 * BB F1 x0 x1 x2 x3 x4) ∧
      (101 * UU x0 x1 x2 x3 x4 + 100 * DD x0 x1 x2 x3 x4) * F2 x0 x1 x2 x3 x4 ≤
        101 * AA F2 x0 x1 x2 x3 x4 + 100 * BB F2 x0 x1 x2 x3 x4 := by
  simp only [subAt, withRates, force_eq, also_iff, Nat.ble_eq]
  exact Iff.rfl

theorem superAt'_iff {g : ℕ} {F0 F1 : Fun5} {x0 x1 x2 x3 x4 : ℕ} :
    superAt' g F0 F1 x0 x1 x2 x3 x4 = true ↔
      x0 + x1 + x2 + x3 + x4 = 0 ∨ x0 + x1 + x2 + x3 + x4 = 59 ∨
      AA F0 x0 x1 x2 x3 x4 + BB F0 x0 x1 x2 x3 x4 + 8044296 * g ≤
        (UU x0 x1 x2 x3 x4 + DD x0 x1 x2 x3 x4) * F0 x0 x1 x2 x3 x4 ∧
      100 * (AA F1 x0 x1 x2 x3 x4 + BB F1 x0 x1 x2 x3 x4 + 8044296 * g) +
          (101 * AA F0 x0 x1 x2 x3 x4 + 100 * BB F0 x0 x1 x2 x3 x4 +
            136344 * (5900 + (x0 + x1 + x2 + x3 + x4)) * g) ≤
        100 * ((UU x0 x1 x2 x3 x4 + DD x0 x1 x2 x3 x4) * F1 x0 x1 x2 x3 x4) +
          (101 * UU x0 x1 x2 x3 x4 + 100 * DD x0 x1 x2 x3 x4) * F0 x0 x1 x2 x3 x4 ∧
      101 * AA F1 x0 x1 x2 x3 x4 + 100 * BB F1 x0 x1 x2 x3 x4 +
            136344 * (5900 + (x0 + x1 + x2 + x3 + x4)) * g ≤
        (101 * UU x0 x1 x2 x3 x4 + 100 * DD x0 x1 x2 x3 x4) * F1 x0 x1 x2 x3 x4 := by
  simp only [superAt', withRates, force_eq, orElse_iff, also_iff, Nat.beq_eq, Nat.ble_eq]
  exact Iff.rfl

theorem allFrom_iff {x0 x1 : ℕ} {p : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} : allFrom x0 x1 p = true ↔
    ∀ x2 < 8, ∀ x3 < 16, ∀ x4 < 33, p x0 x1 x2 x3 x4 = true := by
  simp only [allFrom, allLt_iff]

/-- The functions without a source. -/
noncomputable def zero5 : Fun5 := fun _ _ _ _ _ => 0

end Fixation.G59

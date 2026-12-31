import Mathlib.Data.Nat.Bitwise

/-!
Small tools for checks that the kernel evaluates.  They are written with the recursors and with
`Nat.add`, `Nat.mul`, … because the kernel computes these directly.
-/

namespace Fixation.Eval

/-- `f x`, but `x` is evaluated first, and only once. -/
noncomputable def force {α : Type*} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x

theorem force_eq {α : Type*} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- `a` and `b`; `b` is evaluated only if `a` is true. -/
noncomputable def also (a b : Bool) : Bool := Bool.rec false b a

theorem also_iff {a b : Bool} : also a b = true ↔ a = true ∧ b = true := by
  cases a <;> simp [also]

/-- `a` or `b`; `b` is evaluated only if `a` is false. -/
noncomputable def orElse (a b : Bool) : Bool := Bool.rec b true a

theorem orElse_iff {a b : Bool} : orElse a b = true ↔ a = true ∨ b = true := by
  cases a <;> simp [orElse]

/-- `p i` for all `i < n`. -/
noncomputable def allLt (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec true (fun i b => also (p i) b) n

theorem allLt_iff {n : ℕ} {p : ℕ → Bool} : allLt n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    have h : allLt (n + 1) p = also (p n) (allLt n p) := rfl
    rw [h, also_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
      · exact h2 i h3
      · exact h1
    · exact fun h1 => ⟨h1 n n.lt_succ_self, fun i hi => h1 i (hi.trans n.lt_succ_self)⟩

/-- Entry `n` of a list, 0 beyond its end. -/
noncomputable def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun a _ ih n => Nat.rec a (fun k _ => ih k) n) l

end Fixation.Eval

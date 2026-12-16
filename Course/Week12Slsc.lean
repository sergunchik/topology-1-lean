/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 12: semilocally simply connected spaces

This file holds one definition, used by the existence of a universal cover
(`thm:universal-cover-exists`): a space is semilocally simply connected (`def:slsc`) if every point
has a neighbourhood in which every loop is null-homotopic in the whole space.

Departures from the book:
* "Neighbourhood" is read as an open neighbourhood. This loses nothing: a loop in a neighbourhood
  `N` lies in its interior, an open neighbourhood, and conversely an open neighbourhood is one.
* "A loop `γ` at `y` is null-homotopic in `X`" is read as "`γ` is path homotopic to the constant
  loop `c_y`" (that is, `[γ] = 1` in `π₁(X, y)`), the reading of every use of the definition in
  the book. A free null-homotopy of a loop gives a path homotopy to the constant loop, so the two
  readings agree, but that fact is not proved here.

New to Lean? Read `Course/README.md` first.
-/
import Course.Week06Invariance

universe u

namespace Course

/-- **`def:slsc`**: a space `X` is semilocally simply connected if every point `x` has an open
neighbourhood `U` such that every loop in `U` (at any point `y`, with all of `γ` in `U`) is
null-homotopic in `X`, that is, path homotopic to the constant loop at `y`.
Mathlib: none (grep of v4.34.1). -/
def SemilocallySimplyConnected (X : Type u) [TopSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ (y : X) (γ : Path y y), (∀ s, γ s ∈ U) → Nonempty (PathHomotopy γ (Path.refl y))

end Course

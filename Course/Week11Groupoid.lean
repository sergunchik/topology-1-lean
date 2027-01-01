/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 11: a connected groupoid and its vertex group

This file proves the first sentence of `prop:connected-groupoid` of week 11 of the book: the
inclusion of the group `𝒢(x, x)`, as a groupoid with one object, into a connected groupoid `𝒢` is
an equivalence of categories.

The book's proof (`connected_groupoid_equivalence`): the inclusion is full and faithful, being the
identity on the morphisms `x → x` (`vertexInclusion_full`, `vertexInclusion_faithful`); and
essentially surjective, since `𝒢` is connected: for each object `d` choose an arrow `x → d`, an
isomorphism because `𝒢` is a groupoid (`vertexInclusion_essSurj`). Then the course's
`prop:equivalence-criterion` (`Week11Covering.equivalence_criterion`) applies.

Departures from the book:
* The categories are Mathlib's (`CategoryTheory`); the course has none of its own, as in
  `Week11Covering`. A groupoid is Mathlib's `Groupoid` (every morphism has an inverse), connected
  means a morphism between any two objects (`def:pi1-A`).
* The group `𝒢(x, x)` is `End x`, Mathlib's monoid of endomorphisms, whose product is
  `f * g = g ≫ f` (the order of composition, so that the one-object category `SingleObj (End x)`
  has `f ≫ g` the same arrow as in `𝒢`); it is a group because `𝒢` is a groupoid
  (`vertexGroupObj_groupoid`). Mathlib's own `Groupoid.vertexGroup` has the product the other way
  round, the opposite group: the reversal of the product that the book notes for `Π₁(X, A)`.
* The second sentence of the proposition (restriction to `x` is an equivalence from the functors
  `𝒢 → Set` to the sets with an action of `𝒢(x, x)`) is not proved here: it is
  `connected_groupoid_restriction` in `Week11Completions`.

The proof was written by a Claude model, and Lean checks it.
-/
import Mathlib
import Course.Week11Covering

universe u v

namespace Week11Groupoid

open CategoryTheory Course

section

variable {C : Type u} [Groupoid.{v} C]

/-- The group `𝒢(x, x)` as a category with one object: `SingleObj (End x)`. -/
abbrev VertexGroupoid (x : C) : Type := SingleObj (End x)

/-- The one-object category of the group `𝒢(x, x)` is a groupoid: every morphism is invertible,
because every morphism of `𝒢` is. -/
@[instance_reducible] noncomputable def vertexGroupObj_groupoid (x : C) :
    Groupoid (VertexGroupoid x) :=
  Groupoid.ofIsIso fun {_ _} f =>
    ⟨⟨End.of (CategoryTheory.inv (f : End x).asHom),
      End.ext (IsIso.hom_inv_id (f : End x).asHom),
      End.ext (IsIso.inv_hom_id (f : End x).asHom)⟩⟩

/-- The inclusion of `𝒢(x, x)`, as a groupoid with one object, into `𝒢`: the one object goes to
`x`, and an arrow `x → x` to itself. -/
def vertexInclusion (x : C) : VertexGroupoid x ⥤ C where
  obj _ := x
  map f := (f : End x).asHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion is full: it is the identity on the morphisms `x → x`. -/
theorem vertexInclusion_full (x : C) : (vertexInclusion x).Full where
  map_surjective g := ⟨End.of g, rfl⟩

/-- The inclusion is faithful: it is the identity on the morphisms `x → x`. -/
theorem vertexInclusion_faithful (x : C) : (vertexInclusion x).Faithful where
  map_injective h := End.ext h

/-- The inclusion is essentially surjective, since `𝒢` is connected: every object `d` is
isomorphic to `x` by an arrow `x → d`, which is an isomorphism because `𝒢` is a groupoid. -/
theorem vertexInclusion_essSurj (hconn : ∀ a b : C, Nonempty (a ⟶ b)) (x : C) :
    (vertexInclusion x).EssSurj where
  mem_essImage d := by
    obtain ⟨f⟩ := hconn x d
    exact ⟨SingleObj.star _, ⟨(Groupoid.isoEquivHom x d).symm f⟩⟩

/-- A connected groupoid is equivalent to its vertex group (`prop:connected-groupoid`, in part: the first
sentence): let `𝒢` be a connected groupoid and `x` one of its objects. The inclusion of the group
`𝒢(x, x)`, as a groupoid with one object, is an equivalence. -/
theorem connected_groupoid_equivalence (hconn : ∀ a b : C, Nonempty (a ⟶ b)) (x : C) :
    IsEquivalenceOfCategories (vertexInclusion x) :=
  (equivalence_criterion (vertexInclusion x)).mpr
    ⟨vertexInclusion_full x, vertexInclusion_faithful x, vertexInclusion_essSurj hconn x⟩

end

end Week11Groupoid

/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 11: the clauses of lecture 11 that the first files left out

This file completes six statements of the book that `Week11Covering`, `Week11Monodromy` and
`Week11Groupoid` prove only in part. Each new statement is the book's own clause, and a docstring
that opens with the label in bold claims the whole statement.

* `def:action`: for a continuous action of a group on a space, the orbit space `X/G` has the
  quotient topology and `q : X → X/G` is continuous and open, since `q⁻¹(q(U)) = ⋃_g gU`
  (`continuousAction_orbit`).
* `def:equivalence`: "essentially surjective", the second sentence (`IsEssentiallySurjective`).
* `prop:deck-free` (week 12): a deck transformation of a covering of a locally path-connected
  space, with path-connected total space, fixing one point is the identity; and for `e, e'` in one
  fibre there is one taking `e` to `e'` exactly when `p_* π₁(E, e) = p_* π₁(E, e')` (`deck_free`).
* `prop:lifting-correspondence`: its three parts in one statement (`lifting_correspondence`); (3)
  is the bijection of the fibre with the right cosets `H\π₁(X, x)` and `|p⁻¹(x)| = [π₁(X, x) : H]`
  (`lifting_correspondence_bijection`).
* `prop:fibre-functor`: `p ↦ Φ_p` is a functor `Cov(X) → [Π₁(X), Set]` (`fibreFunctorCov`), with
  `Π₁(X)` and `Cov(X)` as Mathlib categories (`Pi1`, `Covering`), the fibre functor `Φ_p`
  (`fibreFunctor`) and the natural transformation `Φ_h` (`fibreNatTrans`).
* `prop:connected-groupoid`: the second sentence: restriction to `x` is an equivalence from
  `[𝒢, Set]` to the sets with a left action of `𝒢(x, x)` (`connected_groupoid_restriction`), by the
  book's route: composing with an equivalence is an equivalence (`precomposition_equivalence`).

Departures from the book:
* The proofs of `prop:deck-free` and `prop:lifting-correspondence` use only the course's own
  lemmas of weeks 7, 11 and 12 (path lifting, `transport`, `lifting_criterion`,
  `covering_homomorphism`); this file therefore imports `Week12Coverings`.
* As in `Week11Monodromy`, the fibre `p⁻¹(x)` is `Fibre hp x`; the groups and cosets are Mathlib's
  (`Subgroup`, `QuotientGroup.rightRel`, `Subgroup.index`, Algebra I), and so are the categories,
  the course having none: `Π₁(X)` is the type synonym `Pi1 X` with the course's `PathClass` as
  morphisms, `Cov(X)` is `Covering X`, "sets with a left action" is Mathlib's `Action`.
* `def:action` is proved for a group with a topology, not only a topological group: the proof
  uses only that each `x ↦ gx` is continuous.
* `connected_groupoid_restriction` takes the sets in the universe `max u s` (`𝒢 : Type u`), so that
  the functor category `[𝒢, Set]` and the sets with an action have their morphisms in one universe,
  as the course's `IsEquivalenceOfCategories` (`Week11Covering`) asks of both its categories.
* In `prop:lifting-correspondence` (3) the cardinals of the fibre and of the cosets are compared
  by `Cardinal.lift`, since the fibre lives in the universe of `Ẽ` and `π₁(X, x)` in that of `X`;
  "the number of sheets" is read, as in `covering_elementary`, as the common cardinality of the
  fibres over a connected base.

New to Lean? Read `Course/README.md` first.
-/
import Course.Week12Coverings
import Course.Week11Groupoid

universe u v w t

set_option warn.classDefReducibility false

namespace Course

open Set Pointwise

noncomputable section

/-! ## Deck transformations are free (`prop:deck-free`) -/

section DeckFree
variable {E : Type u} {B : Type v} [TopSpace E] [TopSpace B] {p : E → B}

/-- **`prop:deck-free`**: let `p : E → B` be a covering of a locally path-connected space, with `E`
path-connected. Then a deck transformation fixing one point of `E` is the identity (`Aut(p)` acts
freely on each fibre), and for `e, e'` in the fibre over `x` there is a deck transformation taking
`e` to `e'` if and only if `p_* π₁(E, e) = p_* π₁(E, e')`. Both sentences, with the book's
hypotheses; the deck transformations are the elements of `deckGroup p` (`def:deck`).

The book's proof. *Freeness*: a deck transformation `φ` is a lift of `p` through `p`, as is the
identity, so if they agree at one point they agree everywhere (uniqueness of lifts, here
`lift_unique`, for the path-connected `E`). *The criterion*: if `φ(e) = e'`, then `φ` lifts `p`
through `p` taking `e` to `e'`, so `H ≤ H'` (`range_le_of_lift`, the easy half of
`thm:lifting-criterion`), and `φ⁻¹`, also a deck transformation, gives `H' ≤ H`. Conversely, if
`H = H'`, `thm:covering-homomorphism` (`covering_homomorphism`) gives a covering morphism `φ` with
`φ(e) = e'` and, since `H' ≤ H` too, an inverse morphism: `φ` is a deck transformation. -/
theorem deck_free (hB : LocallyPathConnected B) (hp : IsCovering p) (hE : PathConnected E) :
    (∀ (φ : deckGroup p) (e : E), φ.1 e = e → φ = 1) ∧
    ∀ {x : B} (e e' : Fibre hp x),
      (∃ φ : deckGroup p, φ.1 e.1 = e'.1) ↔
        (induced p hp.1 e.2).range = (induced p hp.1 e'.2).range := by
  refine ⟨fun φ e he => ?_, fun {x} e e' => ?_⟩
  · -- `φ` and the identity are lifts of `p` through `p` that agree at `e`, so they are equal.
    refine Subtype.ext (Equiv.ext (congrFun (lift_unique hp hE (f := p) (deckCont φ)
      continuous_id (deckOver φ) (fun z => rfl) (y := e) he)))
  · constructor
    · -- A deck transformation `φ` with `φ(e) = e'`: `φ` lifts `p` through `p` from `e` to `e'`,
      -- so `H ≤ H'`; the same for `φ⁻¹`, from `e'` to `e`, gives `H' ≤ H`.
      rintro ⟨φ, hφe⟩
      refine le_antisymm
        (range_le_of_lift hp hp.1 e.2 e'.2 (deckCont φ) (deckOver φ) hφe) ?_
      refine range_le_of_lift hp hp.1 e'.2 e.2 (deckCont (φ⁻¹ : deckGroup p))
        (deckOver (φ⁻¹ : deckGroup p)) ?_
      show φ.1.symm e'.1 = e.1
      rw [← hφe]
      exact Equiv.symm_apply_apply φ.1 e.1
    · -- `H = H'`: by `thm:covering-homomorphism` there is a morphism `φ` with `φ(e) = e'`, and
      -- an inverse morphism; together they are a permutation of `E` in `deckGroup p`.
      intro hH
      have hcov := covering_homomorphism hB hp hp hE e.2 e'.2
      obtain ⟨φ, hφ, hφe⟩ := hcov.1.mpr hH.le
      obtain ⟨ψ, hψ, hψφ, hφψ⟩ := (hcov.2.2 hE φ hφ hφe).mpr hH
      exact ⟨⟨⟨φ, ψ, hψφ, hφψ⟩, hφ.1, hψ.1, hφ.2⟩, hφe⟩

end DeckFree

/-! ## The lifting correspondence (`prop:lifting-correspondence`) -/

section LiftingCorrespondence
variable {E : Type u} {B : Type v} [TopSpace E] [TopSpace B] {p : E → B}

/-- The fibre over `y`, as a type, is in bijection with the set `p⁻¹({y})`: the same points. -/
def fibreEquivPreimage (hp : IsCovering p) (y : B) : Fibre hp y ≃ (p ⁻¹' {y} : Set E) where
  toFun e := ⟨e.1, e.2⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- If `E` is path-connected, `Φ[a] = ` the end of the lift of `a` from `e` induces a bijection from
the right cosets `H a` of `H = p_* π₁(E, e)` in `π₁(B, x)` onto the fibre `p⁻¹(x)`, `H a ↦ Φ[a]`.
In particular the fibre has as many points as there are cosets: `|p⁻¹(x)| = [π₁(B, x) : H]`
(cardinals, and as a natural number when the index is finite; an infinite index is `0` there).
(`prop:lifting-correspondence` (3), the bijection.)

The book's proof: onto, since a path in `E` from `e` to `e'` projects to a loop whose lift ends at
`e'` (`transport_surjective`); and `Φ[a] = Φ[b]` exactly when the lift of `a · b̄` from `e` is a
loop, that is when `[a][b]⁻¹ ∈ H` (`transport_eq_iff`), which says that `a` and `b` lie in one
right coset `H a = H b`. So `Φ` is well defined on the cosets and one to one. Mathlib: the
index is `Subgroup.index`, and right and left cosets are counted alike
(`QuotientGroup.quotientRightRelEquivQuotientLeftRel`, `Subgroup.index_eq_card`). -/
theorem lifting_correspondence_bijection (hp : IsCovering p) (hE : PathConnected E) {x : B}
    (e : Fibre hp x) :
    ∃ Ψ : Quotient (QuotientGroup.rightRel (induced p hp.1 e.2).range) ≃ Fibre hp x,
      (∀ a : pi1 x, Ψ (Quotient.mk _ a) = transport hp a e) ∧
      Cardinal.lift.{v} (Cardinal.mk (Fibre hp x)) =
        Cardinal.lift.{u} (Cardinal.mk
          (Quotient (QuotientGroup.rightRel (induced p hp.1 e.2).range))) ∧
      Nat.card (Fibre hp x) = (induced p hp.1 e.2).range.index := by
  -- `Φ[a] = Φ[b]` exactly when `a b⁻¹ ∈ H` (`transport_eq_iff`), i.e. `b a⁻¹ ∈ H`, `H` being a
  -- subgroup: so `Φ` is constant on the right cosets.
  have key : ∀ a b : pi1 x, transport hp a e = transport hp b e ↔
      QuotientGroup.rightRel (induced p hp.1 e.2).range a b := by
    intro a b
    have h1 : transport hp a e = transport hp b e ↔ a * b⁻¹ ∈ (induced p hp.1 e.2).range :=
      transport_eq_iff hp a b e
    rw [h1, QuotientGroup.rightRel_apply, ← inv_mem_iff (x := a * b⁻¹), mul_inv_rev, inv_inv]
  -- The map on cosets is well defined, one to one and onto.
  let Φ : Quotient (QuotientGroup.rightRel (induced p hp.1 e.2).range) → Fibre hp x :=
    Quotient.lift (fun a : pi1 x => transport hp a e) (fun a b h => (key a b).mpr h)
  have hinj : Function.Injective Φ := by
    intro u v huv
    induction u using Quotient.ind with | _ a => ?_
    induction v using Quotient.ind with | _ b => ?_
    exact Quotient.sound ((key a b).mp huv)
  have hsurj : Function.Surjective Φ := by
    intro e'
    obtain ⟨a, ha⟩ := transport_surjective hp hE e e'
    exact ⟨Quotient.mk _ a, ha⟩
  let Ψ := Equiv.ofBijective Φ ⟨hinj, hsurj⟩
  refine ⟨Ψ, fun a => rfl, Cardinal.lift_mk_eq'.mpr ⟨Ψ.symm⟩, ?_⟩
  -- The index is the number of left cosets, which are as many as the right ones.
  rw [Subgroup.index_eq_card]
  exact (Nat.card_congr (Ψ.symm.trans (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)))

/-- **`prop:lifting-correspondence`**: let `p : Ẽ → X` be a covering, `x ∈ X` and `e ∈ p⁻¹(x)`.
(1) (*Monodromy.*) Path-homotopic paths from `x` have lifts from `e` with the same end; so
`Φ[f] = ` the end of the lift of `f` from `e` is a well defined map `π₁(X, x) → p⁻¹(x)` (it is
`transport`, the fibre functor at `e`). (2) `p_* : π₁(Ẽ, e) → π₁(X, x)` is injective, and its image
`H` consists of the classes of the loops whose lift from `e` is a loop. (3) If `Ẽ` is
path-connected, `Φ` induces a bijection from the right cosets `H\π₁(X, x)` onto `p⁻¹(x)`; in
particular `|p⁻¹(x)| = [π₁(X, x) : H]`, which is the number of sheets when `X` is connected: all
the fibres then have that cardinality.

All three parts, with the book's hypotheses, assembled from the lemmas that prove them:
(1) is `lift_end_eq` and `liftEnd_eq_of_fun`; (2) is `induced_injective` and
`transport_eq_self_iff`; (3) is `lifting_correspondence_bijection` and, for the number of sheets,
`IsCovering.card_fibre_const` (the cardinality of the fibres of a covering of a connected space,
`prop:covering-elementary`).

The book's proof. (1) A path homotopy lifts to a path homotopy with fixed ends. (2) If `p f̃` is
null-homotopic, lift the homotopy: `f̃` is null-homotopic. A loop `f` whose lift `f̃` from `e` is a
loop has `[f] = p_*[f̃]`; conversely, for a loop `g̃` at `e` the lift of `p g̃` from `e` is `g̃`
itself, and by (1) every loop of the class of `p g̃` has its lift from `e` ending where `g̃` does,
at `e`. (3) Onto: a path in `Ẽ` from `e` to `e'` projects to a loop whose lift ends at `e'`; and
`Φ[f] = Φ[g]` exactly when the lift of `f · ḡ` from `e` is a loop, that is when `[f][g]⁻¹ ∈ H`,
by (2). -/
theorem lifting_correspondence (hp : IsCovering p) {x : B} (e : Fibre hp x) :
    -- (1) lifts of path-homotopic paths from `e` end at the same point; `Φ[f]` is that end
    ((∀ {y : B} {f g : Path x y}, f.Homotopic g → ∀ a b : I → E, Continuous a → Continuous b →
        (∀ s, p (a s) = f s) → (∀ s, p (b s) = g s) → a 0 = e.1 → b 0 = e.1 → a 1 = b 1) ∧
      (∀ (f : Path x x) (a : I → E), Continuous a → (∀ s, p (a s) = f s) → a 0 = e.1 →
        (transport hp (⟦f⟧ : pi1 x) e).1 = a 1)) ∧
    -- (2) `p_*` is injective; its image is the classes of loops whose lift from `e` is a loop
    (Function.Injective (induced p hp.1 e.2) ∧
      ∀ (f : Path x x) (a : I → E), Continuous a → (∀ s, p (a s) = f s) → a 0 = e.1 →
        ((⟦f⟧ : pi1 x) ∈ (induced p hp.1 e.2).range ↔ a 1 = e.1)) ∧
    -- (3) for path-connected `E`: the bijection with the right cosets, and the index; the number
    -- of sheets, over a connected base
    (PathConnected E →
      (∃ Ψ : Quotient (QuotientGroup.rightRel (induced p hp.1 e.2).range) ≃ Fibre hp x,
        (∀ a : pi1 x, Ψ (Quotient.mk _ a) = transport hp a e) ∧
        Cardinal.lift.{v} (Cardinal.mk (Fibre hp x)) =
          Cardinal.lift.{u} (Cardinal.mk
            (Quotient (QuotientGroup.rightRel (induced p hp.1 e.2).range))) ∧
        Nat.card (Fibre hp x) = (induced p hp.1 e.2).range.index) ∧
      (Connected B → ∀ y : B, Cardinal.mk (Fibre hp y) = Cardinal.mk (Fibre hp x))) := by
  -- Every lift of `f` from `e` ends at `Φ[f]` (uniqueness of lifts of paths).
  have hend : ∀ (f : Path x x) (a : I → E), Continuous a → (∀ s, p (a s) = f s) → a 0 = e.1 →
      (transport hp (⟦f⟧ : pi1 x) e).1 = a 1 := fun f a ha hpa h0 =>
    liftEnd_eq_of_fun hp f e ha hpa h0
  refine ⟨⟨fun {y} {f g} hfg a b ha hb hpa hpb h0 h0' => ?_, hend⟩,
    ⟨induced_injective hp e, ?_⟩, ?_⟩
  · -- (1) the lifted square of a path homotopy has a constant right edge.
    exact lift_end_eq hp hfg ha hb hpa hpb (h0.trans h0'.symm)
  · -- (2) `[f] ∈ H` exactly when `Φ[f] = e`, that is, when the lift of `f` from `e` is a loop.
    intro f a ha hpa h0
    rw [← transport_eq_self_iff hp e, ← hend f a ha hpa h0]
    exact ⟨fun h => congrArg Fibre.val h, fun h => Fibre.ext h⟩
  · intro hE
    refine ⟨lifting_correspondence_bijection hp hE e, fun hB y => ?_⟩
    exact (Cardinal.mk_congr (fibreEquivPreimage hp y)).trans ((hp.card_fibre_const hB y x).trans
      (Cardinal.mk_congr (fibreEquivPreimage hp x).symm))

end LiftingCorrespondence

/-! ## The fibre functor, and its functoriality in the covering (`prop:fibre-functor`) -/

section FibreFunctor
open CategoryTheory

/-- The fundamental groupoid `Π₁(X)` as a category (`def:fundamental-groupoid`): the objects are the
points of `X`, the morphisms `x → y` are the classes `[γ]` of paths from `x` to `y`, and the
composite "`[f]` then `[g]`" (Mathlib's `[f] ≫ [g]`, the book's `[g] ∘ [f]`, see
`rem:composition-order`) is `[f · g]`, with the identities `[c_x]`. The type synonym `Pi1 X` of `X`
carries this structure, so as not to give `X` itself a category. -/
def Pi1 (X : Type v) [TopSpace X] : Type v := X

/-- The category structure of `Π₁(X)` (`def:fundamental-groupoid`): morphisms the path classes
`PathClass x y`, identity `[c_x]`, composite `[f]` then `[g]` is `[f · g]`; the laws are
`PathClass.id_comp`, `PathClass.comp_id`, `PathClass.comp_assoc` (thm:groupoid-laws). -/
instance Pi1.instCategory (X : Type v) [TopSpace X] : Category.{v} (Pi1 X) where
  Hom x y := PathClass (X := X) x y
  id x := PathClass.refl (X := X) x
  comp a b := PathClass.comp a b
  id_comp := PathClass.id_comp
  comp_id := PathClass.comp_id
  assoc := PathClass.comp_assoc

/-- Every morphism of `Π₁(X)` is invertible, by reversal of paths: `Π₁(X)` is a groupoid
(`def:fundamental-groupoid`). The category laws and the inverses are `thm:groupoid-laws`
(`PathClass.id_comp`, `PathClass.comp_id`, `PathClass.comp_assoc`, `PathClass.inv_comp`,
`PathClass.comp_inv`). -/
instance Pi1.instGroupoid (X : Type v) [TopSpace X] : Groupoid.{v} (Pi1 X) where
  inv a := PathClass.inv (X := X) a
  inv_comp a := PathClass.inv_comp a
  comp_inv a := PathClass.comp_inv a

variable {X : Type v} [TopSpace X]

/-- `prop:fibre-functor`: a covering `p : Ẽ → X` gives a functor `Φ_p : Π₁(X) → Set`, its fibre
functor. It sends a point `x` to the fibre `p⁻¹(x)` and the class of a path `γ` from `x` to `y` to
the map `p⁻¹(x) → p⁻¹(y)` that takes `e` to the end of the lift of `γ` from `e`: `transport`
(`liftEnd_congr`: path-homotopic paths have lifts with the same end). That it is a functor is
`transport_refl` (the lift of a constant path is constant) and `transport_comp` (the lift of a
concatenation is the concatenation of the lifts). -/
def fibreFunctor {E : Type u} [TopSpace E] {p : E → X} (hp : IsCovering p) : Pi1 X ⥤ Type u where
  obj x := Fibre hp x
  map c := TypeCat.ofHom (transport hp c)
  map_id x := by
    ext e
    exact congrArg Fibre.val (transport_refl hp x e)
  map_comp a b := by
    ext e
    exact congrArg Fibre.val (transport_comp hp a b e)

/-- Unfolding: `Φ_p[γ](e)` is the end of the lift of `γ` from `e` (`prop:fibre-functor`): if `a` is
a lift of the path `γ` with `a(0) = e`, then `Φ_p[γ](e) = a(1)`. -/
theorem fibreFunctor_map_val {E : Type u} [TopSpace E] {p : E → X} (hp : IsCovering p) {x y : X}
    (γ : Path x y) (e : Fibre hp x) (a : I → E) (ha : Continuous a) (hpa : ∀ s, p (a s) = γ s)
    (h0 : a 0 = e.1) :
    (((fibreFunctor hp).map (⟦γ⟧ : PathClass x y) e : Fibre hp y)).1 = a 1 :=
  liftEnd_eq_of_fun hp γ e ha hpa h0

/-- A covering of `X`: a space `Ẽ` with a covering map `p : Ẽ → X`, an object of `Cov(X)`. -/
structure Covering.{u', v'} (X : Type v') [TopSpace X] : Type (max (u' + 1) v') where
  /-- The total space `Ẽ`. -/
  E : Type u'
  /-- Its topology. -/
  [top : TopSpace E]
  /-- The covering map `p : Ẽ → X`. -/
  p : E → X
  /-- `p` is a covering map. -/
  isCovering : IsCovering p

attribute [instance] Covering.top

/-- A map of coverings from `p : Ẽ → X` to `p' : Ẽ' → X`: a continuous map `h : Ẽ → Ẽ'` with
`p' ∘ h = p`, a morphism of `Cov(X)` (see `Covering.instCategory`). -/
@[ext] structure Covering.Hom {X : Type v} [TopSpace X] (c c' : Covering.{u, v} X) where
  /-- The map `h`. -/
  toFun : c.E → c'.E
  /-- `h` is continuous. -/
  continuous : Continuous toFun
  /-- `p' ∘ h = p`. -/
  commutes : ∀ e, c'.p (toFun e) = c.p e

/-- **`def:covering-category`**: a map of coverings from `p : Ẽ → X` to `p' : Ẽ' → X` is a map
`h : Ẽ → Ẽ'` with `p' h = p` (`Covering.Hom`); the coverings of `X` and their maps form a category
`Cov(X)`: the identity and the composite of maps of coverings are again maps of coverings, and the
category laws hold because maps of total spaces compose associatively. -/
instance Covering.instCategory : Category.{u} (Covering.{u, v} X) where
  Hom c c' := Covering.Hom c c'
  id c := ⟨id, continuous_id, fun _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.continuous.comp f.continuous,
    fun e => (g.commutes (f.toFun e)).trans (f.commutes e)⟩

/-- A map of coverings `h` from `p` to `p'` gives a natural transformation `Φ_h : Φ_p → Φ_{p'}`
(`prop:fibre-functor`), whose components are the restrictions of `h` to the fibres (`fibreMap`).
Naturality: `h` carries `Φ_p[γ](e)` to `Φ_{p'}[γ](h(e))`, because `h ∘ (the lift of γ from e)` is
the lift of `γ` from `h(e)` (`map_transport`). -/
def fibreNatTrans {c c' : Covering.{u, v} X} (h : c ⟶ c') :
    fibreFunctor c.isCovering ⟶ fibreFunctor c'.isCovering where
  app x := TypeCat.ofHom (fibreMap c.isCovering c'.isCovering h.toFun h.commutes)
  naturality x y a := by
    ext e
    exact map_transport c.isCovering c'.isCovering h.continuous h.commutes a e

/-- Unfolding: the component of `Φ_h` at `x` is the restriction of `h` to the fibre `p⁻¹(x)`:
`Φ_h(e) = h(e)` (`prop:fibre-functor`). -/
theorem fibreNatTrans_app_val {c c' : Covering.{u, v} X} (h : c ⟶ c') (x : X)
    (e : Fibre c.isCovering x) :
    ((fibreNatTrans h).app x e).1 = h.toFun e.1 := rfl

/-- **`prop:fibre-functor`**: `p ↦ Φ_p` is a functor `Cov(X) → [Π₁(X), Set]`: it sends a covering
`p` to its fibre functor `Φ_p` (`fibreFunctor`) and a map of coverings `h` to the natural
transformation `Φ_h` (`fibreNatTrans`), the restriction of `h` to the fibres. Identities and
composites of maps of coverings give those of natural transformations: `Φ_{1} = 1` and
`Φ_{h' ∘ h} = Φ_{h'} ∘ Φ_h`, since the components are the restrictions to the fibres.

With the two functors of `Π₁(X) → Set` (`fibreFunctor`) and the naturality of `Φ_h` (the field
`naturality` of `fibreNatTrans`, from `map_transport`), this is the whole of the proposition. The
book's last sentence of the proof, composites and identities, is the proof of the two laws of
this functor, each checked on the components, where it is the equation of maps `h' ∘ h` and `id`
of the total spaces. The course has no categories of its own, so `Cov(X)`, `Π₁(X)` and the
functor category are Mathlib's `Category`; `Cov(X)` and `Π₁(X)` are defined above. -/
def fibreFunctorCov : Covering.{u, v} X ⥤ (Pi1 X ⥤ Type u) where
  obj c := fibreFunctor c.isCovering
  map h := fibreNatTrans h
  map_id c := by
    ext x e
    exact Fibre.ext rfl
  map_comp f g := by
    ext x e
    exact Fibre.ext rfl

end FibreFunctor

/-! ## The orbit space of a continuous action (`def:action`) -/

section OrbitSpace
variable {G : Type w} {X : Type u} [Group G] [TopSpace G] [TopSpace X] [MulAction G X]

/-- For each `g`, the map `x ↦ g x` of a continuous action is continuous: it is the continuous map
`G × X → X`, `(g, x) ↦ gx`, restricted to `{g} × X`. -/
theorem ContinuousAction.continuous_smul_left [ContinuousAction G X] (g : G) :
    Continuous (fun x : X => g • x) :=
  ContinuousAction.continuous_smul.comp (continuous_prodMk.mpr ⟨continuous_const, continuous_id⟩)

/-- For a continuous action, a translate `gU` of an open set is open: it is the preimage of `U`
under the continuous map `x ↦ g⁻¹ x`. -/
theorem ContinuousAction.isOpen_smul [ContinuousAction G X] {U : Set X} (hU : IsOpen U) (g : G) :
    IsOpen (g • U) := by
  have : g • U = (fun x : X => g⁻¹ • x) ⁻¹' U := by
    ext x
    exact Set.mem_smul_set_iff_inv_smul_mem
  rw [this]
  exact ContinuousAction.continuous_smul_left g⁻¹ U hU

omit [TopSpace G] [TopSpace X] in
/-- The saturation of `U` is the union of its translates: `q⁻¹(q(U)) = ⋃_g gU`, `q : X → X/G` being
the projection to the orbit space (`def:action`). A point is in `q⁻¹(q(U))` when it is in the
orbit of a point `u` of `U`, that is, in `gu` for some `g`. -/
theorem orbitProj_preimage_image (U : Set X) :
    orbitProj G X ⁻¹' (orbitProj G X '' U) = ⋃ g : G, g • U := by
  ext y
  simp only [mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨u, hu, huy⟩
    obtain ⟨g, hg⟩ := orbitProj_eq_iff.mp huy
    exact ⟨g⁻¹, u, hu, by rw [← hg]; simp⟩
  · rintro ⟨g, u, hu, rfl⟩
    exact ⟨u, hu, (orbitProj_eq_iff.mpr ⟨g, rfl⟩).symm⟩

omit [TopSpace G] in
/-- A subset of the orbit space `X/G` is open if and only if its preimage in `X` is: `X/G` carries
the quotient topology of `def:quotient` (`def:action`). -/
theorem isOpen_orbitSpace_iff (V : Set (Quotient (MulAction.orbitRel G X))) :
    IsOpen V ↔ IsOpen (orbitProj G X ⁻¹' V) :=
  isOpen_quotient_iff

/-- **`def:action`**: let a group `G` act continuously on a space `X`, that is, `(g, x) ↦ gx` is
continuous (`ContinuousAction`, with `ex = x` and `g(hx) = (gh)x` those of `MulAction`). The orbit
space `X/G`, the set of orbits `Quotient (MulAction.orbitRel G X)`, carries the quotient topology,
and the projection `q : X → X/G` is continuous and open, since `q⁻¹(q(U)) = ⋃_g gU`.

With the first sentence, `ContinuousAction`, this is the whole definition. The book takes `G` a
topological group; the proof does not use that: only that each `x ↦ gx` is continuous, so that
each `gU` is open, as `gU` is the preimage of `U` under `x ↦ g⁻¹x`. The book's proof: `q` is open
iff `q⁻¹(q(U))` is open (`isOpen_quotient_iff`) for `U` open, and that is the union of the open
sets `gU`. Here `q⁻¹(q(U)) = ⋃_g gU` is the first clause of the conclusion. -/
theorem continuousAction_orbit [ContinuousAction G X] :
    Continuous (orbitProj G X) ∧ IsOpenMap (orbitProj G X) ∧
      ∀ U : Set X, orbitProj G X ⁻¹' (orbitProj G X '' U) = ⋃ g : G, g • U := by
  refine ⟨continuous_quotient_mk, fun U hU => ?_, orbitProj_preimage_image⟩
  -- `q(U)` is open iff `q⁻¹(q(U)) = ⋃_g gU` is, and each `gU` is open.
  rw [isOpen_orbitSpace_iff, orbitProj_preimage_image]
  exact isOpen_iUnion fun g => ContinuousAction.isOpen_smul hU g

end OrbitSpace

/-! ## Restriction to a vertex (`prop:connected-groupoid`, the second sentence) -/

section Restriction
open CategoryTheory

universe s u₁ u₂ v₁

/-- An equivalence of categories `e : C ≌ D` (Mathlib's bundled form of the data of
def:equivalence: functors `e.functor`, `e.inverse` and natural isomorphisms) has `e.functor` an
equivalence in the course's sense: its inverse functor is `e.inverse`, and the two natural
isomorphisms are `e.unitIso` and `e.counitIso`. -/
theorem isEquivalenceOfCategories_functor {C : Type u} {D : Type v} [Category.{w} C]
    [Category.{w} D] (e : C ≌ D) : IsEquivalenceOfCategories e.functor :=
  ⟨e.inverse, ⟨e.unitIso.symm⟩, ⟨e.counitIso⟩⟩

/-- A composite of equivalences of categories is an equivalence: by `equivalence_criterion`, a
functor is an equivalence iff it is full, faithful and essentially surjective, and each of these
passes to composites. -/
theorem IsEquivalenceOfCategories.comp {C : Type u} {D : Type v} {E : Type t} [Category.{w} C]
    [Category.{w} D] [Category.{w} E] {F : C ⥤ D} {G : D ⥤ E} (hF : IsEquivalenceOfCategories F)
    (hG : IsEquivalenceOfCategories G) : IsEquivalenceOfCategories (F ⋙ G) := by
  obtain ⟨h1, h2, h3⟩ := (equivalence_criterion F).mp hF
  obtain ⟨h1', h2', h3'⟩ := (equivalence_criterion G).mp hG
  exact (equivalence_criterion (F ⋙ G)).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- Composing with an equivalence of categories `i : H → G` is an equivalence
`[G, Set] → [H, Set]`, `K ↦ K ∘ i` (the book's proof of `prop:connected-groupoid`, second
sentence): if `r` and natural isomorphisms `α : ri ≅ 1` and `β : ir ≅ 1` are given, composing with
`r` is a functor the other way, and applying a functor `K` to those isomorphisms gives natural
isomorphisms `K r i ≅ K` and `K i r ≅ K`. (Here `Set` is any category of sets in a universe large
enough for the functor categories to have morphisms in the one universe `w`; in Mathlib's
`Functor.whiskeringLeft`, `(whiskeringLeft H G Set).obj i` is `K ↦ i ⋙ K`.) -/
theorem precomposition_equivalence {H : Type u₁} {G' : Type u₂} [Category.{v₁} H]
    [Category.{v₁} G'] {i : H ⥤ G'} (hi : IsEquivalenceOfCategories i) :
    IsEquivalenceOfCategories
      ((Functor.whiskeringLeft H G' (Type (max u₁ u₂ s))).obj i) := by
  obtain ⟨r, ⟨α⟩, ⟨β⟩⟩ := hi
  refine ⟨(Functor.whiskeringLeft G' H (Type (max u₁ u₂ s))).obj r, ⟨?_⟩, ⟨?_⟩⟩
  · -- `K ∘ i ∘ r ≅ K`, by `K` applied to `β : ir ≅ 1`.
    exact NatIso.ofComponents
      (fun K => (Functor.associator r i K).symm ≪≫ Functor.isoWhiskerRight β K ≪≫
        Functor.leftUnitor K)
      (fun {K K'} f => by
        ext x
        simp)
  · -- `K ∘ r ∘ i ≅ K`, by `K` applied to `α : ri ≅ 1`.
    exact NatIso.ofComponents
      (fun K => (Functor.associator i r K).symm ≪≫ Functor.isoWhiskerRight α K ≪≫
        Functor.leftUnitor K)
      (fun {K K'} f => by
        ext x
        simp)

section ConnectedGroupoid
variable {C : Type u} [Groupoid.{v} C]

/-- Restriction to the vertex `x` (`prop:connected-groupoid`): a functor `F : 𝒢 → Set` goes to the
set `F(x)` with the left action of the group `𝒢(x, x) = End x` by `g · a = F(g)(a)`, and a natural
transformation `η` to its component `η_x`, which commutes with the actions by naturality. It is the
restriction of `F` along the inclusion of the group `𝒢(x, x)`, as a groupoid with one object
(`Week11Groupoid.vertexInclusion`), followed by the identification of the functors on a one-object
category with the sets with an action of its monoid (Mathlib's `Action`, the category of sets with
a monoid action: `Action.FunctorCategoryEquivalence.inverse`). -/
def vertexRestriction (x : C) :
    (C ⥤ Type (max u s)) ⥤ Action (Type (max u s)) (End x) :=
  (Functor.whiskeringLeft _ _ _).obj (Week11Groupoid.vertexInclusion x) ⋙
    Action.FunctorCategoryEquivalence.inverse

/-- Unfolding: the set of `vertexRestriction x F` is `F(x)`. -/
theorem vertexRestriction_obj_V (x : C) (F : C ⥤ Type (max u s)) :
    ((vertexRestriction.{u, v, s} x).obj F).V = F.obj x := rfl

/-- Unfolding: `g ∈ 𝒢(x, x)` acts on `F(x)` by `F(g)`. -/
theorem vertexRestriction_obj_ρ (x : C) (F : C ⥤ Type (max u s)) (g : End x) :
    ((vertexRestriction.{u, v, s} x).obj F).ρ g = F.map (show x ⟶ x from g) := rfl

/-- Unfolding: the image of a natural transformation `η` is its component `η_x`. -/
theorem vertexRestriction_map_hom (x : C) {F F' : C ⥤ Type (max u s)} (η : F ⟶ F') :
    ((vertexRestriction.{u, v, s} x).map η).hom = η.app x := rfl

/-- **`prop:connected-groupoid`**: let `𝒢` be a connected groupoid and `x` one of its objects. The
inclusion of the group `𝒢(x, x)`, as a groupoid with one object, is an equivalence. So restriction
to `x` is an equivalence from `[𝒢, Set]` to the category of sets with a left action of `𝒢(x, x)`.

The first sentence is `Week11Groupoid.connected_groupoid_equivalence`; the second is this
statement, `vertexRestriction`, the restriction to `x`. The book's proof, for the second sentence:
if `i : ℋ → 𝒢` is an equivalence, composing with `i` is an equivalence
`[𝒢, Set] → [ℋ, Set]` (`precomposition_equivalence`: composing with `r` is the functor the other
way, and a functor `K` applied to the isomorphisms `ri ≅ 1`, `ir ≅ 1` gives `Kri ≅ K`,
`Kir ≅ K`); here `ℋ` is the one-object groupoid of `𝒢(x, x)`, and functors from it to sets are the
sets with a left action of `𝒢(x, x)`, an equivalence of categories again
(`Action.functorCategoryEquivalence`, Mathlib), so the composite is an equivalence
(`IsEquivalenceOfCategories.comp`). The sets of the functor categories are taken in the universe
`max u s`, so that all three categories have their morphisms in that one universe. -/
theorem connected_groupoid_restriction (hconn : ∀ a b : C, Nonempty (a ⟶ b)) (x : C) :
    IsEquivalenceOfCategories (vertexRestriction.{u, v, s} x) :=
  (precomposition_equivalence (Week11Groupoid.connected_groupoid_equivalence hconn x)).comp
    (isEquivalenceOfCategories_functor (Action.functorCategoryEquivalence _ _).symm)

end ConnectedGroupoid

end Restriction

/-! ## Equivalence of categories: essential surjectivity (`def:equivalence`) -/

section EssSurj
open CategoryTheory

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]

/-- **`def:equivalence`**: a functor `F : C ⥤ D` is *essentially surjective* if every object `d` of
`D` is isomorphic to `F(c)` for some object `c` of `C`. This is the second sentence of the
definition; its first sentence, that `F` is an equivalence of categories if there are a functor
`G : D ⥤ C` and natural isomorphisms `GF ≅ 1_C` and `FG ≅ 1_D`, is
`IsEquivalenceOfCategories` (`Week11Covering`). Mathlib: `Functor.EssSurj` (see
`isEssentiallySurjective_iff`). -/
def IsEssentiallySurjective (F : C ⥤ D) : Prop :=
  ∀ d : D, ∃ c : C, Nonempty (F.obj c ≅ d)

/-- The course's essential surjectivity is Mathlib's `Functor.EssSurj`: Mathlib's class says that
every object lies in the essential image, the objects isomorphic to some `F(c)`. This is the
bridge used in `equivalence_criterion` (def:equivalence). -/
theorem isEssentiallySurjective_iff (F : C ⥤ D) : IsEssentiallySurjective F ↔ F.EssSurj :=
  ⟨fun h => ⟨fun d => h d⟩, fun h d => h.mem_essImage d⟩

end EssSurj

end

end Course

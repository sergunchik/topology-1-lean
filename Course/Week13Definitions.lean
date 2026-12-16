/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 13: six small definitions of lectures 11, 12 and 13

This file states, in the course's own foundation, six definitions that the lectures give and the
other Lean files do not have. Each is a definition, with a few one-line checks.

* `def:full-faithful` (lecture 11): a functor is faithful, full, fully faithful if its maps on
  hom-sets are injective, surjective, bijective (`IsFaithful`, `IsFull`, `IsFullyFaithful`).
* `def:local-system` (lecture 12): a local system of abelian groups on `X` is a functor
  `Π₁(X) → Ab` (`LocalSystem`).
* `ex:local-systems` (lecture 12), in part: the constant local system `ℤ`
  (`constantLocalSystem`) and the local system of a covering, its fibre functor followed by the
  free abelian group functor (`coveringLocalSystem`).
* `def:proper-action` (lecture 12): a continuous action of a topological group `G` on `X` is
  proper if `(g, x) ↦ (gx, x)` is a proper map `G × X → X × X` (`IsProperAction`), where a map is
  proper if the preimage of every compact set is compact (`IsProperMap`).
* `def:mapping-cone` (lecture 13): the mapping cone `C_f = M_f/(X × {0})` of `f : X → Y`, the
  mapping cylinder with its free end crushed to a point (`MappingCone`).
* `def:bump` (lecture 13), in part: an affine disc in `Iⁿ`, its sign, and the bump map of a
  family of affine discs with disjoint images (`AffineDisc`, `AffineDisc.sign`, `bumpMap`).

Departures from the book:
* The course has no categories of its own, so "functor", "hom-set", `Ab` and the free abelian
  group are Mathlib's (`CategoryTheory.Functor`, `AddCommGrpCat`, `AddCommGrpCat.free`);
  `Π₁(X)` is `Pi1 X` of `Week11Completions`.
* "Compact subset `K`" is read as "`K` with the subspace topology is a compact space"
  (`IsCompactSet`, from the course's `IsCompactSpace`). The preimage condition of `def:proper`
  is stated literally; no bridge to Mathlib's `IsProperMap` (closed with compact fibres) or
  `ProperSMul` is claimed, since the two definitions agree only under hypotheses on the target.
* `ex:local-systems`: the last sentence (on `S¹`, `ℤ` with the generator of `π₁` acting by `-1` is
  a local system not isomorphic to the constant one) is not formalised.
* `def:mapping-cone`: the second description `Y ∪_f CX` is given as a definition
  (`MappingConeGlued`); that it is homeomorphic to `C_f` is not proved.
* `def:bump`: the data `D`, `S`, `q`, `s₀` of the book's model (lecture 13, "The model": `S` is the
  boundary of an `(n+1)`-simplex, `D` half of a facet, `q` the crushing map) are not constructed:
  they are parameters of the definition (the definition takes no hypothesis on them; that `q`
  sends the boundary of `D` to `s₀`, which the book uses, is assumed only in
  `bumpMap_eq_of_not_mem_interior`). `bumpMap` accepts any family of affine discs, and where two
  images overlap the first by choice is used; disjointness is assumed only in `bumpMap_toFun`.
  `ℝⁿ` is `Fin n → ℝ` with the course's product topology, and a bump map is defined on all of
  `ℝⁿ` (it is `s₀` outside the discs); its restriction to `Iⁿ` is the book's. Continuity of `β`,
  which the book proves by the gluing lemma, is not stated.

New to Lean? Read `Course/README.md` first.
-/
import Course.Week11Completions
import Mathlib.Algebra.Category.Grp.Adjunctions

universe u v w u₁ u₂ v₁ v₂

namespace Course

open Set

noncomputable section

/-! ## Full and faithful functors (`def:full-faithful`) -/

section FullFaithful
open CategoryTheory

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- A functor `F : 𝒞 → 𝒟` is *faithful* if each map `𝒞(c, c') → 𝒟(Fc, Fc')`, `f ↦ F(f)`, is
injective (`def:full-faithful`, the first clause). Mathlib: `Functor.Faithful`
(see `isFaithful_iff`). -/
def IsFaithful (F : C ⥤ D) : Prop :=
  ∀ c c' : C, Function.Injective (fun f : c ⟶ c' => F.map f)

/-- A functor `F : 𝒞 → 𝒟` is *full* if each map `𝒞(c, c') → 𝒟(Fc, Fc')`, `f ↦ F(f)`, is
surjective (`def:full-faithful`, the second clause). Mathlib: `Functor.Full`
(see `isFull_iff`). -/
def IsFull (F : C ⥤ D) : Prop :=
  ∀ c c' : C, Function.Surjective (fun f : c ⟶ c' => F.map f)

/-- **Full and faithful functors** (`def:full-faithful`): a functor `F : 𝒞 → 𝒟` is faithful if
each map `𝒞(c, c') → 𝒟(Fc, Fc')`, `f ↦ F(f)`, is injective (`IsFaithful`), full if each is
surjective (`IsFull`), and *fully faithful* if each is a bijection. Here `𝒞(c, c')` is the set of
morphisms `c ⟶ c'`. Mathlib: `Functor.Faithful`, `Functor.Full`, and the structure
`Functor.FullyFaithful` (which also carries the inverse `preimage`; see
`isFullyFaithful_iff_nonempty`). -/
def IsFullyFaithful (F : C ⥤ D) : Prop :=
  ∀ c c' : C, Function.Bijective (fun f : c ⟶ c' => F.map f)

/-- The course's faithfulness is Mathlib's `Functor.Faithful`: `F.map_injective` is the
injectivity of each hom-set map (def:full-faithful). -/
theorem isFaithful_iff (F : C ⥤ D) : IsFaithful F ↔ F.Faithful :=
  ⟨fun h => ⟨fun {c c'} => h c c'⟩, fun _h _ _ => F.map_injective⟩

/-- The course's fullness is Mathlib's `Functor.Full`: `F.map_surjective` is the surjectivity of
each hom-set map (def:full-faithful). -/
theorem isFull_iff (F : C ⥤ D) : IsFull F ↔ F.Full :=
  ⟨fun h => ⟨fun {c c'} => h c c'⟩, fun _h _ _ => F.map_surjective⟩

/-- Fully faithful means full and faithful: a map is a bijection iff it is injective and
surjective (def:full-faithful). -/
theorem isFullyFaithful_iff (F : C ⥤ D) : IsFullyFaithful F ↔ IsFaithful F ∧ IsFull F :=
  ⟨fun h => ⟨fun c c' => (h c c').1, fun c c' => (h c c').2⟩,
    fun h c c' => ⟨h.1 c c', h.2 c c'⟩⟩

/-- A functor is fully faithful in the course's sense iff Mathlib has a `Functor.FullyFaithful`
structure on it (def:full-faithful): a structure is a choice of a preimage for each morphism
`Fc → Fc'`, and exists exactly when `F` is full and faithful. -/
theorem isFullyFaithful_iff_nonempty (F : C ⥤ D) : IsFullyFaithful F ↔ Nonempty F.FullyFaithful :=
  ⟨fun h => by
    have : F.Faithful := (isFaithful_iff F).1 ((isFullyFaithful_iff F).1 h).1
    have : F.Full := (isFull_iff F).1 ((isFullyFaithful_iff F).1 h).2
    exact ⟨Functor.FullyFaithful.ofFullyFaithful F⟩,
   fun ⟨h⟩ c c' => ⟨fun _ _ hfg => h.map_injective hfg, h.map_surjective⟩⟩

/-- Check: the identity functor is fully faithful (def:full-faithful). -/
theorem isFullyFaithful_id : IsFullyFaithful (𝟭 C) :=
  fun _ _ => Function.bijective_id

end FullFaithful

/-! ## Local systems (`def:local-system`, `ex:local-systems`) -/

section LocalSystem
open CategoryTheory

variable {X : Type v} [TopSpace X]

/-- **`def:local-system`**: a *local system of abelian groups* on a space `X` is a functor
`Π₁(X) → Ab`. It needs no base point and no connectedness. Lean: `Pi1 X` is the fundamental
groupoid of `Week11Completions`, and `Ab` is Mathlib's category `AddCommGrpCat` of additive
commutative groups, that is, abelian groups written additively; `w` is the universe of the
groups. A local system is thus a point `L` of the functor category `[Π₁(X), Ab]`. Mathlib:
`FundamentalGroupoid X ⥤ AddCommGrpCat` (the same, with Mathlib's fundamental groupoid). -/
abbrev LocalSystem (X : Type v) [TopSpace X] : Type _ := Pi1 X ⥤ AddCommGrpCat.{w}

/-- A local system assigns to each path class `γ` from `x` to `y` an isomorphism
`L(x) → L(y)` (def:local-system): `L(γ)`, invertible because every morphism of `Π₁(X)` is
(`Pi1.instGroupoid`). -/
def LocalSystem.transport (L : LocalSystem.{v, w} X) {x y : Pi1 X} (γ : x ⟶ y) :
    L.obj x ≅ L.obj y :=
  L.mapIso ((Groupoid.isoEquivHom x y).symm γ)

/-- Unfolding: the isomorphism `L.transport γ` has `L(γ)` as its forward map
(def:local-system). -/
theorem LocalSystem.transport_hom (L : LocalSystem.{v, w} X) {x y : Pi1 X} (γ : x ⟶ y) :
    (L.transport γ).hom = L.map γ := rfl

/-- The constant local system `ℤ` on `X`: it sends every point to `ℤ` and every path class to the
identity (`ex:local-systems`, in part: its first sentence). -/
def constantLocalSystem (X : Type v) [TopSpace X] : LocalSystem.{v, 0} X where
  obj _ := AddCommGrpCat.of ℤ
  map _ := 𝟙 (AddCommGrpCat.of ℤ)
  map_id _ := rfl
  map_comp _ _ := by simp

/-- Check: the constant local system is Mathlib's constant functor with value `ℤ`
(`ex:local-systems`, in part). -/
theorem constantLocalSystem_eq (X : Type v) [TopSpace X] :
    constantLocalSystem X = (Functor.const (Pi1 X)).obj (AddCommGrpCat.of ℤ) := rfl

/-- The local system of a covering `p : Ẽ → X`: it sends `x` to the free abelian group on the
fibre `p⁻¹(x)`, and a path class to the homomorphism induced by `Φ_p[γ]`: the fibre functor
followed by the free abelian group functor (`ex:local-systems`, in part: its second sentence).
Mathlib: `AddCommGrpCat.free`. -/
def coveringLocalSystem {E : Type u} [TopSpace E] {p : E → X} (hp : IsCovering p) :
    LocalSystem.{v, u} X :=
  fibreFunctor hp ⋙ AddCommGrpCat.free

/-- Check: the group at `x` of the local system of a covering is the free abelian group on the
fibre over `x` (`ex:local-systems`, in part). -/
theorem coveringLocalSystem_obj {E : Type u} [TopSpace E] {p : E → X} (hp : IsCovering p) (x : X) :
    (coveringLocalSystem hp).obj x = AddCommGrpCat.of (FreeAbelianGroup (Fibre hp x)) := rfl

end LocalSystem

/-! ## Proper actions (`def:proper-action`) -/

section ProperAction

variable {X : Type u} {Y : Type v}

/-- A compact subset (`def:proper-action`, a helper): `K ⊆ X` is compact if `K`, with the
subspace topology, is a compact space (`IsCompactSpace`, every open covering has a finite
subcovering). Mathlib: `IsCompact`. -/
def IsCompactSet [TopSpace X] (K : Set X) : Prop := IsCompactSpace ↥K

/-- The course's compact sets are Mathlib's (def:proper-action, a helper): `K` with the subspace
topology is a compact space iff `K` is compact in Mathlib's sense, for the course's topology
turned into Mathlib's (`TopSpace.toMathlib`). Mathlib: `isCompact_iff_compactSpace`. -/
theorem isCompactSet_iff_mathlib [t : TopSpace X] (K : Set X) :
    IsCompactSet K ↔ @IsCompact X t.toMathlib K := by
  unfold IsCompactSet
  rw [isCompactSpace_iff_mathlib]
  let _ := t.toMathlib
  rw [isCompact_iff_compactSpace, subspace_toMathlib]

/-- A proper map (`def:proper-action`, a helper): a continuous `f : X → Y` is proper if `f⁻¹(K)`
is compact for every compact `K ⊆ Y`, as in the book's `def:proper` (week 3), which is not
claimed here. Mathlib: `IsProperMap`, which is *closed with compact fibres*; the two agree when `Y`
is Hausdorff and compactly generated (`isProperMap_iff_isCompact_preimage`), and no bridge is
proved here. -/
def IsProperMap [TopSpace X] [TopSpace Y] (f : X → Y) : Prop :=
  Continuous f ∧ ∀ K : Set Y, IsCompactSet K → IsCompactSet (f ⁻¹' K)

/-- Check: the identity map is proper (def:proper-action, a helper): it is continuous and
`id⁻¹(K) = K`. -/
theorem isProperMap_id [TopSpace X] : IsProperMap (id : X → X) :=
  ⟨continuous_id, fun K hK => by simpa using hK⟩

variable {G : Type w} [Group G] [TopSpace G] [TopGroup G] [TopSpace X] [MulAction G X]
  [ContinuousAction G X]

/-- **Proper action** (`def:proper-action`): a continuous action of a topological group `G` on `X`
is *proper* if the map `G × X → X × X`, `(g, x) ↦ (gx, x)`, is proper (`IsProperMap`). Lean: the
product `G × X` and `X × X` carry the course's product topology (`thm:product-top`), the action is
`g • x` (`MulAction`), and its continuity is the class `ContinuousAction` of `Week11Covering`.
Mathlib: `ProperSMul`, defined by Mathlib's `IsProperMap`. -/
def IsProperAction (G : Type w) (X : Type u) [Group G] [TopSpace G] [TopGroup G] [TopSpace X]
    [MulAction G X] [ContinuousAction G X] : Prop :=
  IsProperMap (fun p : G × X => ((p.1 • p.2, p.2) : X × X))

/-- Unfolding: an action is proper iff the preimage of every compact set of `X × X` under
`(g, x) ↦ (gx, x)` is compact, and the map is continuous (def:proper-action). -/
theorem isProperAction_iff :
    IsProperAction G X ↔ Continuous (fun p : G × X => ((p.1 • p.2, p.2) : X × X)) ∧
      ∀ K : Set (X × X), IsCompactSet K →
        IsCompactSet ((fun p : G × X => ((p.1 • p.2, p.2) : X × X)) ⁻¹' K) :=
  Iff.rfl

end ProperAction

/-! ## The mapping cone (`def:mapping-cone`) -/

section MappingCone

variable {X : Type u} {Y : Type w} [TopSpace X] [TopSpace Y]

/-- The relation that crushes the free end (`def:mapping-cone`, a helper): two points of the
mapping cylinder `M_f` are related if they are equal, or both lie in the free end `X × {0}`,
the image of `MappingCylinder.incl`. -/
def mappingConeRel (f : X → Y) (p q : MappingCylinder f) : Prop :=
  p = q ∨ (p ∈ range (MappingCylinder.incl f) ∧ q ∈ range (MappingCylinder.incl f))

/-- `mappingConeRel` is an equivalence relation (`def:mapping-cone`, a helper): the classes are
the points outside `X × {0}`, and `X × {0}` as one class. The same proof as for `coneSetoid`. -/
def mappingConeSetoid (f : X → Y) : Setoid (MappingCylinder f) where
  r := mappingConeRel f
  iseqv := by
    -- Reflexive (`p = p`) and symmetric (swap the two halves); it remains to show transitive.
    refine ⟨fun p => Or.inl rfl, fun h => h.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr ⟨h.2, h.1⟩), ?_⟩
    -- If `p ∼ q` and `q ∼ r`, four cases: each relation is an equality or "both in the end".
    rintro p q r (rfl | ⟨hp, hq⟩) (rfl | ⟨hq', hr⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hq', hr⟩
    · exact Or.inr ⟨hp, hq⟩
    · exact Or.inr ⟨hp, hr⟩

/-- **The mapping cone** (`def:mapping-cone`): the mapping cone of `f : X → Y` is
`C_f = M_f/(X × {0})`, the mapping cylinder `M_f` (`MappingCylinder`) with its free end
`X × {0}` crushed to a point. Lean: the quotient of `M_f` by `mappingConeSetoid f`, with the
course's quotient topology (`def:quotient`). The book's second description, `Y ∪_f CX`, is the
definition `MappingConeGlued` (the course's `Cone X` has its apex at `s = 1`, the cylinder its free
end at `s = 0`); that the two spaces are homeomorphic is not proved here. -/
abbrev MappingCone (f : X → Y) : Type _ := Quotient (mappingConeSetoid f)

/-- The projection `M_f → C_f` (def:mapping-cone, a helper). -/
def MappingCone.mk (f : X → Y) (p : MappingCylinder f) : MappingCone f :=
  Quotient.mk (mappingConeSetoid f) p

omit [TopSpace X] [TopSpace Y] in
/-- Check: all points of the free end `X × {0}` of the cylinder become one point of `C_f`
(def:mapping-cone). -/
theorem MappingCone.mk_incl (f : X → Y) (x x' : X) :
    MappingCone.mk f (MappingCylinder.incl f x) = MappingCone.mk f (MappingCylinder.incl f x') :=
  Quotient.sound (Or.inr ⟨⟨x, rfl⟩, ⟨x', rfl⟩⟩)

/-- The inclusion `Y → C_f` of the target (def:mapping-cone, a helper): `y ↦ [y]`. -/
def MappingCone.inr (f : X → Y) (y : Y) : MappingCone f :=
  MappingCone.mk f (Pushout.inr y)

/-- The second description of the mapping cone (def:mapping-cone): `Y ∪_f CX`, the cone `CX`
glued to `Y` along its base `X × {0}` by `f`, the pushout of `CX ← X → Y`,
`[x, 0] ↤ x ↦ f(x)`. That it is homeomorphic to `C_f` (the book's "equivalently") is not
proved here. -/
abbrev MappingConeGlued (f : X → Y) : Type _ := Pushout (fun x : X => (Cone.mk x 0 : Cone X)) f

end MappingCone

/-! ## Affine discs and bump maps (`def:bump`) -/

section Bump

variable {n k : ℕ}

/-- The open cube `int Iⁿ = (0, 1)ⁿ` in `ℝⁿ` (`def:bump`, a helper). Lean: `ℝⁿ` is `Fin n → ℝ`
with the course's product topology (see `thm:product-top`); a point is its list of coordinates. -/
def openCube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i ∧ x i < 1}

/-- An affine disc in `Iⁿ` (`def:bump`, the first sentence): a map `e : D → int Iⁿ`,
`e(v) = c + Av`, with `A ∈ GL_n(ℝ)`. Lean: `D` is the fixed subset of `ℝⁿ` (in the book a
simplex), the disc is its data `c` and `A` with the proof that `e` maps `D` into the open cube.
The book's `e` is the function `AffineDisc.toFun`. Mathlib: none. -/
structure AffineDisc (n : ℕ) (D : Set (Fin n → ℝ)) where
  /-- The translation `c ∈ ℝⁿ`. -/
  c : Fin n → ℝ
  /-- The invertible matrix `A ∈ GL_n(ℝ)`. -/
  A : Matrix.GeneralLinearGroup (Fin n) ℝ
  /-- `e` takes values in the open cube: `c + Av ∈ int Iⁿ` for `v ∈ D`. -/
  maps_into : ∀ v ∈ D, c + Matrix.mulVec (A : Matrix (Fin n) (Fin n) ℝ) v ∈ openCube n

namespace AffineDisc
variable {D : Set (Fin n → ℝ)}

/-- The affine map `e(v) = c + Av` of an affine disc (`def:bump`), defined on all of `ℝⁿ`. -/
def toFun (e : AffineDisc n D) (v : Fin n → ℝ) : Fin n → ℝ :=
  e.c + Matrix.mulVec (e.A : Matrix (Fin n) (Fin n) ℝ) v

/-- The inverse affine map `e⁻¹(x) = A⁻¹(x - c)` (`def:bump`), defined on all of `ℝⁿ`; it is the
inverse of `e` (`invFun_toFun`), so on `e(D)` it is the book's `e⁻¹`. -/
def invFun (e : AffineDisc n D) (x : Fin n → ℝ) : Fin n → ℝ :=
  Matrix.mulVec ((e.A⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
    (x - e.c)

/-- The sign of an affine disc (`def:bump`): the sign of `det A`, as an element of
`{-1, 0, 1}` (`SignType`); it is `±1` since `A` is invertible (`sign_ne_zero`). -/
def sign (e : AffineDisc n D) : SignType :=
  SignType.sign (Matrix.det (e.A : Matrix (Fin n) (Fin n) ℝ))

/-- Check: the sign of an affine disc is `+1` or `-1`, never `0`, because `det A ≠ 0` for
`A ∈ GL_n(ℝ)` (`def:bump`). -/
theorem sign_ne_zero (e : AffineDisc n D) : e.sign ≠ 0 := by
  -- `det A ≠ 0`: a unit matrix has a unit determinant.
  have h : Matrix.det (e.A : Matrix (Fin n) (Fin n) ℝ) ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 e.A.isUnit).ne_zero
  exact fun h0 => h (sign_eq_zero_iff.1 h0)

/-- Check: `e⁻¹ ∘ e = id` (`def:bump`): `A⁻¹(c + Av - c) = v`. -/
theorem invFun_toFun (e : AffineDisc n D) (v : Fin n → ℝ) : e.invFun (e.toFun v) = v := by
  -- `(c + Av) - c = Av`, then `A⁻¹ (A v) = v`.
  simp [invFun, toFun, Matrix.mulVec_mulVec]

/-- Check: `e ∘ e⁻¹ = id` (`def:bump`): `c + A(A⁻¹(x - c)) = x`, so `e` is onto. -/
theorem toFun_invFun (e : AffineDisc n D) (x : Fin n → ℝ) : e.toFun (e.invFun x) = x := by
  -- `A A⁻¹ = 1`, then `c + (x - c) = x`.
  have h : (e.A : Matrix (Fin n) (Fin n) ℝ) *
      ((e.A⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel]
    rfl
  simp only [toFun, invFun, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  abel

end AffineDisc

open scoped Classical in
/-- The bump map of affine discs `e_1, …, e_k` (`def:bump`, in part: `D`, `S`, `q`, `s₀` are
parameters): the map `β : ℝⁿ → S`, which is `q ∘ e_i⁻¹` on `e_i(D)` for each `i`, and `s₀`
off `⋃ e_i(D)`.
Lean: `D ⊆ ℝⁿ`, the space `S`, the map `q : D → S` and the point `s₀ ∈ S` are parameters (in the
book they are the simplex model of lecture 13, not constructed here). `x ∈ e_i(D)` is read as
`e_i⁻¹(x) ∈ D` (`AffineDisc.invFun`), and when some `x` lies in more than one `e_i(D)` the first
(by choice) is used; for discs with disjoint images there is only one (`bumpMap_toFun`). The book
puts `s₀` off `⋃ e_i(int D)`: that is the same if `q` sends the rest of `D` to `s₀`
(`bumpMap_eq_of_not_mem_interior`). -/
def bumpMap {D : Set (Fin n → ℝ)} {S : Type v} (q : D → S) (s₀ : S) (e : Fin k → AffineDisc n D)
    (x : Fin n → ℝ) : S :=
  if h : ∃ i, (e i).invFun x ∈ D then
    q ⟨(e (Classical.choose h)).invFun x, Classical.choose_spec h⟩
  else s₀

section BumpChecks
variable {D : Set (Fin n → ℝ)} {S : Type v} (q : D → S) (s₀ : S) (e : Fin k → AffineDisc n D)

/-- Check: off the discs the bump map is `s₀` (`def:bump`). -/
theorem bumpMap_eq_of_not_mem {x : Fin n → ℝ} (hx : ∀ i, (e i).invFun x ∉ D) :
    bumpMap q s₀ e x = s₀ := by
  classical
  have h : ¬ ∃ i, (e i).invFun x ∈ D := fun ⟨i, hi⟩ => hx i hi
  simp [bumpMap, h]

/-- Check: on the disc `e_i(D)` of a family with disjoint images, the bump map is `q ∘ e_i⁻¹`
(`def:bump`): `β(e_i(v)) = q(v)` for `v ∈ D`. -/
theorem bumpMap_toFun (hdisj : Pairwise fun i j => Disjoint ((e i).toFun '' D) ((e j).toFun '' D))
    (i : Fin k) (v : D) : bumpMap q s₀ e ((e i).toFun v) = q v := by
  classical
  -- `e_i⁻¹(e_i v) = v ∈ D`, so the first branch is taken, with some index `j`.
  have hi : (e i).invFun ((e i).toFun v) ∈ D := by rw [AffineDisc.invFun_toFun]; exact v.2
  have h : ∃ j, (e j).invFun ((e i).toFun v) ∈ D := ⟨i, hi⟩
  -- By disjointness `j = i`: otherwise `e_i v = e_j (e_j⁻¹ e_i v)` would lie in `e_j(D)`.
  have hj : Classical.choose h = i := by
    by_contra hne
    have hjD := Classical.choose_spec h
    refine Set.disjoint_left.1 (hdisj hne).symm ⟨v, v.2, rfl⟩ ⟨_, hjD, ?_⟩
    -- Lean: `e_j (e_j⁻¹ x) = x`, since `e_j` is onto.
    exact AffineDisc.toFun_invFun _ _
  simp only [bumpMap, h, ↓reduceDIte]
  congr 1
  apply Subtype.ext
  show (e (Classical.choose h)).invFun ((e i).toFun v) = v
  rw [hj]
  exact AffineDisc.invFun_toFun _ _

/-- Check: a bump map sends the boundary of the cube to `s₀` (`def:bump`): the discs lie in the
open cube, so no point outside the open cube is in a disc, and the bump map is `s₀` there. -/
theorem bumpMap_eq_of_not_mem_openCube {x : Fin n → ℝ} (hx : x ∉ openCube n) :
    bumpMap q s₀ e x = s₀ := by
  refine bumpMap_eq_of_not_mem q s₀ e fun i hi => hx ?_
  -- If `e_i⁻¹(x) ∈ D` then `x = e_i(e_i⁻¹ x)` lies in the open cube.
  have := (e i).maps_into _ hi
  rwa [← AffineDisc.toFun_invFun (e i) x]

/-- Check: the book's description (`def:bump`): if `q` sends `D` minus its interior to `s₀`,
then the bump map is `s₀` off `⋃ e_i(int D)` (the interior is the course's `interior`). -/
theorem bumpMap_eq_of_not_mem_interior (hq : ∀ v : D, (v : Fin n → ℝ) ∉ interior D → q v = s₀)
    {x : Fin n → ℝ} (hx : ∀ i, (e i).invFun x ∉ interior D) : bumpMap q s₀ e x = s₀ := by
  classical
  by_cases h : ∃ i, (e i).invFun x ∈ D
  · -- In some disc: the value is `q` of a point of `D` outside the interior.
    simp only [bumpMap, h, ↓reduceDIte]
    exact hq _ (hx _)
  · exact bumpMap_eq_of_not_mem q s₀ e fun i hi => h ⟨i, hi⟩

end BumpChecks

end Bump

end

end Course

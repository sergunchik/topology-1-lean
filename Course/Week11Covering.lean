/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 11: groups acting, coverings, equivalence of categories (the first small statements)

This file proves the first small statements of week 11 of the book. A plan until the lecture.

* Topological groups acting (`prop:G-mod-H`, `prop:orbit-stabiliser`, `def:action`; the book's
  proofs, with Analysis I's facts on Hausdorff spaces through the bridges): `G → G/H` is
  open, `G` acts continuously on `G/H`, and `G/H` is Hausdorff iff `H` is closed; for `G` compact
  and `X` Hausdorff, `G/Gₓ ≅ Gx`.
* Covering space actions (`def:covering-space-action`, `prop:quotient-covering`): the quotient map
  `E → E/Γ` is a covering map, with the sheets `gU` of the book's proof.
* Coverings, the elementary properties (`prop:covering-elementary`): a covering map is a local
  homeomorphism and open, and over a connected base its fibres have one cardinality.
* Equivalence of categories (`prop:equivalence-criterion`): an equivalence in the book's sense (an
  inverse functor and two natural isomorphisms) is the same as a fully faithful, essentially
  surjective functor.
* Deck transformations (`prop:deck-free`, from week 12, whose first sentence needs only unique
  lifting): a deck transformation with a fixed point is the identity.

Departures from the book:
* "Hausdorff" is Mathlib's `T2Space` for the course topology (`toMathlib`); the course has no
  definition of it. So is the orbit's topology (`subspace_toMathlib`), and compactness is
  `IsCompactSpace` of week 1.
* The action of `G` on `X` is a Mathlib `MulAction`; its continuity is the class
  `ContinuousAction` below (`def:action`).
* `prop:equivalence-criterion` is about Mathlib's categories (`CategoryTheory`); the course has
  no categories of its own.

New to Lean? Read `Course/README.md` first.
-/
import Course.Week07Covering
import Course.Week03Hot
import Course.Week02Glue
import Course.Week01Examples
import Course.Week04More
import Mathlib.CategoryTheory.Equivalence

universe u v w

set_option warn.classDefReducibility false

namespace Course

open Set Pointwise

noncomputable section

/-! ## Coverings, the elementary properties (`prop:covering-elementary`) -/

section Elementary
variable {E : Type u} {B : Type v} [TopSpace E] [TopSpace B] {p : E → B}

/-- A local homeomorphism (the definition before prop:covering-elementary): every point has an
open neighbourhood `V` such that `f(V)` is open and `f` restricts to a homeomorphism
`V → f(V)` (`MapsHomeomorphically`, week 7). -/
def IsLocalHomeo (f : E → B) : Prop :=
  ∀ y : E, ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ IsOpen (f '' V) ∧ MapsHomeomorphically f V (f '' V)

/-- Over an evenly covered open set the fibres all have the cardinality of the set of sheets, so
the same cardinality as each other: the one point of each sheet over `y`. -/
theorem EvenlyCovered.card_fibre {U : Set B} (hU : EvenlyCovered p U) {y y' : B} (hy : y ∈ U)
    (hy' : y' ∈ U) : Cardinal.mk (p ⁻¹' {y}) = Cardinal.mk (p ⁻¹' {y'}) := by
  obtain ⟨-, 𝒮, -, hdisj, hpre, hhom⟩ := hU
  -- For `z ∈ U`, the fibre over `z` is in bijection with the sheets: each sheet has exactly one
  -- point over `z`.
  have key : ∀ z ∈ U, Cardinal.mk (p ⁻¹' {z}) = Cardinal.mk 𝒮 := by
    intro z hz
    have hex : ∀ S : 𝒮, ∃ e, e ∈ (S : Set E) ∧ p e = z := fun S => by
      have := (hhom S S.2).2.1 ▸ hz
      obtain ⟨e, he, hez⟩ := this
      exact ⟨e, he, hez⟩
    choose g hgS hgz using hex
    let g' : 𝒮 → p ⁻¹' {z} := fun S => ⟨g S, hgz S⟩
    have hinj : Function.Injective g' := by
      intro S T hST
      by_contra hne
      have hne' : (S : Set E) ≠ T := fun h => hne (Subtype.ext h)
      have := hdisj S S.2 T T.2 hne'
      have hg : g S = g T := congrArg Subtype.val hST
      exact Set.disjoint_left.mp this (hgS S) (hg ▸ hgS T)
    have hsurj : Function.Surjective g' := by
      rintro ⟨e, he⟩
      have hez : p e = z := he
      have hmem : e ∈ p ⁻¹' U := by rw [Set.mem_preimage, hez]; exact hz
      rw [hpre] at hmem
      obtain ⟨S, hS, heS⟩ := hmem
      -- `e` and `g S` both lie in the sheet `S` over `z`, so they are equal (`p` is one to one
      -- on `S`).
      refine ⟨⟨S, hS⟩, Subtype.ext ?_⟩
      exact (hhom S hS).1 (hgS ⟨S, hS⟩) heS ((hgz ⟨S, hS⟩).trans hez.symm)
    exact (Cardinal.mk_congr (Equiv.ofBijective g' ⟨hinj, hsurj⟩)).symm
  rw [key y hy, key y' hy']

/-- A covering map is a local homeomorphism: a point `e` lies in a sheet `S` over an evenly
covered `U`, which is open, and `p` maps `S` homeomorphically onto `U = p(S)`. -/
theorem IsCovering.isLocalHomeo (hp : IsCovering p) : IsLocalHomeo p := by
  intro e
  obtain ⟨U, hU, hUev⟩ := hp.2 (p e)
  obtain ⟨hUo, 𝒮, hopen, -, hpre, hhom⟩ := hUev
  have he : e ∈ ⋃₀ 𝒮 := hpre ▸ hU
  obtain ⟨S, hS, heS⟩ := he
  have himg : p '' S = U := (hhom S hS).2.1
  refine ⟨S, hopen S hS, heS, himg ▸ hUo, himg ▸ hhom S hS⟩

/-- A covering map is open: for `W` open and `b = p(e)` with `e ∈ W`, take a sheet `S ∋ e`; then
`p(W ∩ S)` is open, because `S ∩ p⁻¹(p(W ∩ S)) = W ∩ S` (`p` is one to one on `S`), contains `b`,
and lies in `p(W)`. Mathlib: `IsCoveringMap.isOpenMap`. -/
theorem IsCovering.isOpenMap (hp : IsCovering p) : IsOpenMap p := by
  intro W hW
  apply isOpen_of_forall_nhd
  rintro b ⟨e, heW, rfl⟩
  obtain ⟨U, hU, hUev⟩ := hp.2 (p e)
  obtain ⟨hUo, 𝒮, hopen, -, hpre, hhom⟩ := hUev
  have he : e ∈ ⋃₀ 𝒮 := hpre ▸ hU
  obtain ⟨S, hS, heS⟩ := he
  obtain ⟨hinj, himg, hiff⟩ := hhom S hS
  have hsub : p '' (W ∩ S) ⊆ U := himg ▸ image_mono inter_subset_right
  refine ⟨p '' (W ∩ S), ?_, ⟨e, ⟨heW, heS⟩, rfl⟩, image_mono inter_subset_left⟩
  rw [hiff _ hsub]
  have : S ∩ p ⁻¹' (p '' (W ∩ S)) = W ∩ S := by
    ext x
    constructor
    · rintro ⟨hxS, y, hy, hyx⟩
      exact ⟨hinj hy.2 hxS hyx ▸ hy.1, hxS⟩
    · rintro ⟨hxW, hxS⟩
      exact ⟨hxS, x, ⟨hxW, hxS⟩, rfl⟩
  rw [this]
  exact (hW.inter (hopen S hS))

/-- Over a connected base, `x ↦ |p⁻¹(x)|` is locally constant (`EvenlyCovered.card_fibre`), so
constant: the set of `x` with `|p⁻¹(x)| = |p⁻¹(x₀)|` and its complement are both open, the
complement being a union of the sets where the cardinality is some other value. -/
theorem IsCovering.card_fibre_const (hp : IsCovering p) (hB : Connected B) (x y : B) :
    Cardinal.mk (p ⁻¹' {x}) = Cardinal.mk (p ⁻¹' {y}) := by
  -- Every point has an open neighbourhood on which the cardinality is constant.
  have loc : ∀ b : B, ∃ W : Set B, IsOpen W ∧ b ∈ W ∧
      ∀ z ∈ W, Cardinal.mk (p ⁻¹' {z}) = Cardinal.mk (p ⁻¹' {b}) := by
    intro b
    obtain ⟨U, hbU, hUev⟩ := hp.2 b
    exact ⟨U, hUev.1, hbU, fun z hz => hUev.card_fibre hz hbU⟩
  set A : Set B := {z | Cardinal.mk (p ⁻¹' {z}) = Cardinal.mk (p ⁻¹' {x})} with hA
  have hAo : IsOpen A := by
    apply isOpen_of_forall_nhd
    intro b hb
    obtain ⟨W, hWo, hbW, hW⟩ := loc b
    refine ⟨W, hWo, hbW, fun z hz => ?_⟩
    exact (hW z hz).trans hb
  have hAco : IsOpen Aᶜ := by
    apply isOpen_of_forall_nhd
    intro b hb
    obtain ⟨W, hWo, hbW, hW⟩ := loc b
    refine ⟨W, hWo, hbW, fun z hz hzA => hb ?_⟩
    exact ((hW b hbW).symm.trans ((hW z hz).symm.trans hzA) : _)
  rcases hB A Aᶜ hAo hAco (by simp) disjoint_compl_right with h | h
  · exact absurd h (Set.nonempty_iff_ne_empty.mp ⟨x, rfl⟩)
  · have : y ∈ A := by
      by_contra hy
      have : y ∈ Aᶜ := hy
      rw [h] at this
      exact this
    exact this.symm

/-- **`prop:covering-elementary`**: a covering map is a local homeomorphism and an open map, and
if the base is connected all the fibres have the same cardinality (the number of sheets).
Mathlib: `IsCoveringMap.isLocalHomeomorph`, `IsCoveringMap.isOpenMap`. -/
theorem covering_elementary (hp : IsCovering p) :
    IsLocalHomeo p ∧ IsOpenMap p ∧
      (Connected B → ∀ x y : B, Cardinal.mk (p ⁻¹' {x}) = Cardinal.mk (p ⁻¹' {y})) :=
  ⟨hp.isLocalHomeo, hp.isOpenMap, fun hB => hp.card_fibre_const hB⟩

end Elementary

/-! ## Deck transformations (`prop:deck-free`) -/

section Deck
variable {E : Type u} {B : Type v} [TopSpace E] [TopSpace B] {p : E → B}

/-- `prop:deck-free`: in part, its first sentence only: a deck transformation `φ` of a covering
`p : E → B` (def:deck: a homeomorphism with `p ∘ φ = p`) with a fixed point is the identity, when `E` is
connected. The book's proof: `φ` and the identity are two lifts of `p` through `p`, and two lifts
from a connected space that agree at a point agree (`IsCovering.eq_of_lift`, week 7,
lem:unique-lift). The book also assumes `B` locally path-connected and `E` path-connected;
only the connectedness of `E` is used here, which a path-connected space has.

The second sentence (for `e, e'` in one fibre, a deck transformation carries `e` to `e'` iff
`p_* π₁(E, e) = p_* π₁(E, e')`) needs thm:covering-homomorphism: it is `deck_free` in
`Week11Completions`, which also has the book's hypotheses for the first. -/
theorem deck_fixed_point_eq_id (hp : IsCovering p) (hE : Connected E) (φ : Homeomorph E E)
    (hφ : ∀ e, p (φ.toEquiv e) = p e) {e : E} (he : φ.toEquiv e = e) :
    φ.toEquiv = Equiv.refl E := by
  ext x
  exact hp.eq_of_lift hE (f₁ := φ.toEquiv) (f₂ := id) φ.continuous_toFun continuous_id
    (fun y => by simpa using hφ y) (y₀ := e) (by simpa using he) x

end Deck

/-! ## Covering space actions (`def:covering-space-action`, `prop:quotient-covering`) -/

section QuotientCovering
variable {Γ : Type w} {E : Type u} [Group Γ] [MulAction Γ E] [TopSpace E]

/-- **`def:covering-space-action`**: an action of `Γ` on `E` by homeomorphisms (each `x ↦ g • x` is
continuous; its inverse is `x ↦ g⁻¹ • x`) such that every point has an open neighbourhood `U` with
`gU ∩ U = ∅` for all `g ≠ e`. (Lean: `g • U` is the image of `U` under `x ↦ g • x`.) -/
def IsCoveringSpaceAction (Γ : Type w) (E : Type u) [Group Γ] [MulAction Γ E] [TopSpace E] :
    Prop :=
  (∀ g : Γ, Continuous (fun x : E => g • x)) ∧
    ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ g : Γ, g ≠ 1 → Disjoint (g • U) U

/-- A translate `gU` of an open set is open: it is the preimage of `U` under `x ↦ g⁻¹ • x`. -/
theorem IsCoveringSpaceAction.isOpen_smul (h : IsCoveringSpaceAction Γ E) {U : Set E}
    (hU : IsOpen U) (g : Γ) : IsOpen (g • U) := by
  have : g • U = (fun x : E => g⁻¹ • x) ⁻¹' U := by
    ext x
    exact Set.mem_smul_set_iff_inv_smul_mem
  rw [this]
  exact h.1 g⁻¹ U hU

/-- The projection `q : E → E/Γ` to the orbit space (def:action), whose topology is the quotient
topology (def:quotient). -/
abbrev orbitProj (Γ : Type w) (E : Type u) [Group Γ] [MulAction Γ E] :
    E → Quotient (MulAction.orbitRel Γ E) :=
  Quotient.mk (MulAction.orbitRel Γ E)

omit [TopSpace E] in
theorem orbitProj_eq_iff {x y : E} : orbitProj Γ E x = orbitProj Γ E y ↔ ∃ g : Γ, g • y = x := by
  rw [orbitProj, Quotient.eq]
  exact Iff.rfl

/-- `def:action`: in part, its last claim, for a group acting by homeomorphisms (not for a
continuous action of a topological group): the orbit projection `q : E → E/Γ` is open, as
`q⁻¹(q(U)) = ⋃_g gU` is open. -/
theorem IsCoveringSpaceAction.isOpenMap_orbitProj (h : IsCoveringSpaceAction Γ E) :
    IsOpenMap (orbitProj Γ E) := by
  intro U hU
  -- `V = q(U)` is open iff `q⁻¹(V)` is (`isOpen_quotient_iff`), and `q⁻¹(V) = ⋃_g gU`.
  rw [isOpen_quotient_iff]
  have : orbitProj Γ E ⁻¹' (orbitProj Γ E '' U) = ⋃ g : Γ, g • U := by
    ext y
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, hu, huy⟩
      obtain ⟨g, hg⟩ := orbitProj_eq_iff.mp huy
      exact ⟨g⁻¹, u, hu, by rw [← hg]; simp⟩
    · rintro ⟨g, u, hu, rfl⟩
      exact ⟨u, hu, (orbitProj_eq_iff.mpr ⟨g, rfl⟩).symm⟩
  rw [this]
  exact isOpen_iUnion fun g => h.isOpen_smul hU g

/-- **`prop:quotient-covering`**: for a covering space action, `q : E → E/Γ` is a covering map.
The book's proof: for `x ∈ E` and `U` as in the definition, `q(U)` is open because `q` is; its
preimage is the disjoint union of the translates `gU`; and `q` maps each `gU` bijectively,
continuously and openly onto `q(U)`, hence homeomorphically. Here the sheets are the sets `gU`,
`g ∈ Γ`. Mathlib: `IsQuotientCoveringMap`. -/
theorem quotient_covering (h : IsCoveringSpaceAction Γ E) : IsCovering (orbitProj Γ E) := by
  refine ⟨continuous_quotient_mk, ?_⟩
  intro b
  induction b using Quotient.ind with
  | _ x =>
  obtain ⟨U, hU, hxU, hdisj⟩ := h.2 x
  -- Two points of `gU` in one orbit are equal.
  have hinj : ∀ g : Γ, InjOn (orbitProj Γ E) (g • U) := by
    rintro g _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hq
    obtain ⟨k, hk⟩ := orbitProj_eq_iff.mp hq
    -- `u₁ = (g⁻¹kg) u₂` lies in `U` and in `(g⁻¹kg)U`, so `g⁻¹kg = 1`, so `k = 1`.
    have hk' : (g⁻¹ * k * g) • u₂ = u₁ := by
      have := congrArg (fun z => g⁻¹ • z) hk
      simpa [smul_smul, mul_assoc] using this
    have hk1 : g⁻¹ * k * g = 1 := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj _ hne) ⟨u₂, hu₂, hk'⟩ hu₁
    have hk2 : k = 1 := by
      calc k = g * (g⁻¹ * k * g) * g⁻¹ := by group
        _ = 1 := by rw [hk1]; simp
    rw [hk1, one_smul] at hk'
    show g • u₁ = g • u₂
    rw [← hk']
  refine ⟨orbitProj Γ E '' U, ⟨x, hxU, rfl⟩, h.isOpenMap_orbitProj U hU |> fun hq => ?_⟩
  refine ⟨hq, range fun g : Γ => g • U, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩; exact h.isOpen_smul hU g
  · -- distinct translates are disjoint: `gU ∩ g'U ≠ ∅` gives `g'⁻¹g U ∩ U ≠ ∅`, so `g = g'`.
    rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ hne
    by_cases hg : g'⁻¹ * g = 1
    · exact absurd (by rw [inv_mul_eq_one.mp hg]) hne
    · rw [Set.disjoint_left]
      rintro y ⟨u, hu, rfl⟩ ⟨u', hu', hu'e⟩
      refine Set.disjoint_left.mp (hdisj _ hg) ⟨u, hu, ?_⟩ hu'
      have : g' • u' = g • u := hu'e
      calc (g'⁻¹ * g) • u = g'⁻¹ • (g • u) := mul_smul _ _ _
        _ = g'⁻¹ • (g' • u') := by rw [this]
        _ = u' := by simp
  · -- `q⁻¹(q(U)) = ⋃_g gU`.
    ext y
    simp only [mem_preimage, mem_image, mem_sUnion, mem_range]
    constructor
    · rintro ⟨u, hu, huy⟩
      obtain ⟨g, hg⟩ := orbitProj_eq_iff.mp huy.symm
      exact ⟨_, ⟨g, rfl⟩, u, hu, hg⟩
    · rintro ⟨_, ⟨g, rfl⟩, u, hu, rfl⟩
      exact ⟨u, hu, (orbitProj_eq_iff.mpr ⟨g, rfl⟩).symm⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨hinj g, ?_, ?_⟩
    · -- `q(gU) = q(U)`.
      ext b
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, orbitProj_eq_iff.mpr ⟨g, rfl⟩ |>.symm⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨g • u, ⟨u, hu, rfl⟩, orbitProj_eq_iff.mpr ⟨g, rfl⟩⟩
    · -- `W ⊆ q(U)` is open iff `gU ∩ q⁻¹(W)` is: one way `q` is continuous; the other `W` is
      -- the image under the open map `q` of the open set `gU ∩ q⁻¹(W)`.
      intro W hW
      constructor
      · intro hWo
        exact (h.isOpen_smul hU g).inter (continuous_quotient_mk W hWo)
      · intro hWo
        have : W = orbitProj Γ E '' (g • U ∩ orbitProj Γ E ⁻¹' W) := by
          ext b
          constructor
          · intro hb
            obtain ⟨u, hu, rfl⟩ := hW hb
            have e : orbitProj Γ E (g • u) = orbitProj Γ E u := orbitProj_eq_iff.mpr ⟨g, rfl⟩
            exact ⟨g • u, ⟨⟨u, hu, rfl⟩, by show orbitProj Γ E (g • u) ∈ W; rw [e]; exact hb⟩, e⟩
          · rintro ⟨y, ⟨-, hy⟩, rfl⟩
            exact hy
        rw [this]
        exact h.isOpenMap_orbitProj _ hWo

end QuotientCovering

/-! ## Topological groups acting (`def:action`, `prop:G-mod-H`, `prop:orbit-stabiliser`) -/

section GroupAction

/-- `def:action`: in part, the first sentence only: a continuous action of a group `G` with a
topology (not asked to be a topological group) on a space `X` is a `MulAction` for which
`G × X → X`, `(g, x) ↦ g x` is continuous (course product topology, thm:product-top). The axioms
`ex = x` and `g(hx) = (gh)x` are those of `MulAction`. The orbit space and the openness of
`q : X → X/G` are not part of this class (`continuousAction_orbit` in `Week11Completions` has
them for any continuous action; for covering space actions see
`IsCoveringSpaceAction.isOpenMap_orbitProj`). -/
class ContinuousAction (G X : Type*) [Group G] [TopSpace G] [TopSpace X] [MulAction G X] :
    Prop where
  continuous_smul : Continuous (fun p : G × X => p.1 • p.2)

variable {G : Type u} [Group G] [TopSpace G]

/-- The space of left cosets `G/H`, with the quotient topology of `g ∼ g'` iff `g⁻¹g' ∈ H`
(def:quotient). Mathlib: `QuotientGroup.instTopologicalSpace`. -/
instance instTopSpaceQuotientSubgroup (H : Subgroup G) : TopSpace (G ⧸ H) :=
  quotient (QuotientGroup.leftRel H)

/-- **Bridge.** The topology of `G/H` is Mathlib's. -/
theorem quotientSubgroup_toMathlib (H : Subgroup G) :
    (instTopSpaceQuotientSubgroup H).toMathlib =
      @QuotientGroup.instTopologicalSpace G (‹TopSpace G›).toMathlib _ H :=
  quotient_toMathlib

/-- A product of two open maps is open: an open `W ⊆ X × Y` contains an open rectangle `U × V`
about each of its points (`isOpen_prod_iff`), and the image of `W` contains `f(U) × g(V)`, which
is an open rectangle about `(f x, g y)`. Mathlib: `IsOpenMap.prodMap`. -/
theorem isOpenMap_prodMap {X' : Type u} {Y' : Type v} {X'' : Type w} {Y'' : Type w}
    [TopSpace X'] [TopSpace Y'] [TopSpace X''] [TopSpace Y'']
    {f : X' → X''} {g : Y' → Y''} (hf : IsOpenMap f) (hg : IsOpenMap g) :
    IsOpenMap (Prod.map f g) := by
  intro W hW
  rw [isOpen_prod_iff]
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  obtain ⟨U, V, hU, hV, hmem, hsub⟩ := (isOpen_prod_iff.mp hW) (x, y) hxy
  refine ⟨f '' U, g '' V, hf U hU, hg V hV, ⟨⟨x, hmem.1, rfl⟩, ⟨y, hmem.2, rfl⟩⟩, ?_⟩
  rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  exact ⟨(a, b), hsub ⟨ha, hb⟩, rfl⟩

/-- If `q` is an open continuous surjection (so a quotient map) and `φ ∘ q` is continuous, then
`φ` is: `φ⁻¹(V) = q(q⁻¹(φ⁻¹(V)))` is the image of an open set under an open map. This is the
step "`id × q` is open" of the book's proof of prop:G-mod-H. Mathlib: `IsOpenMap.isQuotientMap`,
`Topology.IsQuotientMap.continuous_iff`. -/
theorem continuous_of_openMap_comp {A : Type u} {B : Type v} {Z : Type w} [TopSpace A] [TopSpace B]
    [TopSpace Z] {q : A → B} (hq : IsOpenMap q) (hs : Function.Surjective q) {φ : B → Z}
    (hφ : Continuous (φ ∘ q)) : Continuous φ := by
  intro V hV
  have e : φ ⁻¹' V = q '' ((φ ∘ q) ⁻¹' V) := by
    rw [preimage_comp, image_preimage_eq _ hs]
  rw [e]
  exact hq _ (hφ V hV)

/-- The quotient map `q : G → G/H` is open (`prop:G-mod-H`, first claim): for `U` open,
`q⁻¹(q(U)) = UH = ⋃_{h ∈ H} Uh` is open, as right multiplication is continuous; here `UH` is
written `⋃_h {g | g h⁻¹ ∈ U}`. -/
theorem isOpenMap_quotientMk [TopGroup G] (H : Subgroup G) :
    IsOpenMap (QuotientGroup.mk : G → G ⧸ H) := by
  intro U hU
  rw [isOpen_quotient_iff]
  have : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' (QuotientGroup.mk '' U) =
      ⋃ h : H, (fun g : G => g * (h : G)⁻¹) ⁻¹' U := by
    ext g
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, hu, huq⟩
      have : u⁻¹ * g ∈ H := QuotientGroup.eq.mp huq
      exact ⟨⟨u⁻¹ * g, this⟩, by simpa using hu⟩
    · rintro ⟨⟨h, hh⟩, hgh⟩
      exact ⟨g * h⁻¹, hgh, QuotientGroup.eq.mpr (by simpa using H.inv_mem hh)⟩
  rw [this]
  refine isOpen_iUnion fun h => ?_
  exact (TopGroup.continuous_mul.comp (continuous_prodMk.mpr
    ⟨continuous_id, continuous_const (y := (h : G)⁻¹)⟩)) U hU

/-- **`prop:G-mod-H`**: for a subgroup `H` of a topological group `G`, the quotient map
`q : G → G/H` onto the left cosets is open, `G` acts continuously on `G/H` by left multiplication,
and `G/H` is Hausdorff if and only if `H` is closed.

The book's proof, followed step by step. (1) `q` is open (`isOpenMap_quotientMk`). (2) The action
`G × G/H → G/H` is continuous because `G × G → G → G/H` is, and `id × q` is open
(`isOpenMap_prodMap`, `continuous_of_openMap_comp`). (3) If `G/H` is Hausdorff, points are closed,
so `H = q⁻¹(eH)` is closed. Conversely, if `H` is closed then `R = {(x, y) | x⁻¹y ∉ H}` is open in
`G × G`, being the preimage of the open `G ∖ H` under a continuous map; `(q × q)(R)` is open, as
`q × q` is open (`isOpenMap_prodMap`), and it is exactly the complement of the diagonal of `G/H`
(`x⁻¹y ∉ H` iff `xH ≠ yH`); so the diagonal is closed.

From Analysis I, entering through the bridges, as in week 4: "Hausdorff" (Leung 4.4) is Mathlib's
`T2Space` for the course topology, and the facts that a point of a Hausdorff space is closed and
that a space is Hausdorff iff its diagonal is closed (Mathlib: `isClosed_singleton`,
`t2_iff_isClosed_diagonal`; Leung 4.11, an exercise of week 2). -/
theorem G_mod_H [TopGroup G] (H : Subgroup G) :
    IsOpenMap (QuotientGroup.mk : G → G ⧸ H) ∧
    Continuous (fun p : G × (G ⧸ H) => p.1 • p.2) ∧
    (@T2Space (G ⧸ H) (instTopSpaceQuotientSubgroup H).toMathlib ↔ IsClosed (H : Set G)) := by
  have hq := isOpenMap_quotientMk H
  have hqs : Function.Surjective (QuotientGroup.mk : G → G ⧸ H) := QuotientGroup.mk_surjective
  refine ⟨hq, ?_, ?_⟩
  · -- `G` acts continuously on `G/H`.
    refine continuous_of_openMap_comp (q := Prod.map (id : G → G) (QuotientGroup.mk : G → G ⧸ H))
      (isOpenMap_prodMap (fun U hU => by simpa using hU) hq) ?_ ?_
    · rintro ⟨g, a⟩
      obtain ⟨g', rfl⟩ := hqs a
      exact ⟨(g, g'), rfl⟩
    · exact continuous_quotient_mk.comp TopGroup.continuous_mul
  · -- Hausdorff iff closed.
    constructor
    · intro hT2
      let _ : TopologicalSpace (G ⧸ H) := (instTopSpaceQuotientSubgroup H).toMathlib
      have h1 : IsClosed ({((1 : G) : G ⧸ H)} : Set (G ⧸ H)) :=
        isClosed_of_mathlib_eq rfl (isClosed_singleton (X := G ⧸ H))
      have h2 : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {((1 : G) : G ⧸ H)} = (H : Set G) := by
        ext g
        simp [QuotientGroup.eq]
      rw [← h2]
      exact continuous_iff_isClosed.mp continuous_quotient_mk _ h1
    · intro hC
      -- `R = {(x, y) | x⁻¹y ∉ H}` is open, and `(q × q)(R)` is the complement of the diagonal.
      have hR : IsOpen {p : G × G | p.1⁻¹ * p.2 ∉ (H : Set G)} := by
        have hc : Continuous (fun p : G × G => p.1⁻¹ * p.2) :=
          TopGroup.continuous_mul.comp (continuous_prodMk.mpr
            ⟨TopGroup.continuous_inv.comp (continuous_prodMk.mp continuous_id).1,
             (continuous_prodMk.mp continuous_id).2⟩)
        exact hc _ hC
      have himg : Prod.map (QuotientGroup.mk : G → G ⧸ H) QuotientGroup.mk ''
          {p : G × G | p.1⁻¹ * p.2 ∉ (H : Set G)} = (Set.diagonal (G ⧸ H))ᶜ := by
        ext ⟨a, b⟩
        constructor
        · rintro ⟨⟨x, y⟩, hxy, h⟩
          simp only [Prod.map_apply, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          intro hd
          exact hxy (QuotientGroup.eq.mp hd)
        · intro hab
          obtain ⟨x, rfl⟩ := hqs a
          obtain ⟨y, rfl⟩ := hqs b
          exact ⟨(x, y), fun hm => hab (QuotientGroup.eq.mpr hm), rfl⟩
      have hdiag : IsClosed (Set.diagonal (G ⧸ H)) := by
        unfold IsClosed
        rw [← himg]
        exact isOpenMap_prodMap hq hq _ hR
      let _ : TopologicalSpace (G ⧸ H) := (instTopSpaceQuotientSubgroup H).toMathlib
      refine t2_iff_isClosed_diagonal.mpr ?_
      have := (isClosed_iff_mathlib _).mp hdiag
      rw [prod_toMathlib] at this
      exact this

/-- **`prop:orbit-stabiliser`**: if `G` is compact and `X` Hausdorff, with `G` acting continuously,
then for each `x` the map `G/Gₓ → Gx`, `gGₓ ↦ gx`, is a homeomorphism onto the orbit (with the
subspace topology), where `Gₓ` is the stabiliser. In Lean, the homeomorphism `h` exists and sends
the class of `g` to `g x`.

The book's proof: it is a well defined continuous bijection from a compact space to a Hausdorff
one (Analysis I 5.3). Here: the bijection is Mathlib's `MulAction.orbitEquivQuotientStabilizer`
(an algebraic fact, from algebra); it is continuous because `g ↦ g x` is and `G → G/Gₓ` is a
quotient map (`continuous_quotient_iff`, week 2); `G/Gₓ` is compact as the image of `G`
(`IsCompactSpace.of_surjective`, week 1); a continuous map from a compact space to a Hausdorff one
is closed, which is Analysis I 5.3 (Mathlib `Continuous.isClosedMap`, through the bridges, as in
week 4: the orbit, a subspace of a Hausdorff space, is Hausdorff); and a closed continuous
bijection is a homeomorphism (`isOpenMap_iff_isClosedMap`, `homeomorph_iff_isOpenMap`, week 1).
"Hausdorff" is Mathlib's `T2Space` for the course topology, and "compact" is `IsCompactSpace`
(week 1). -/
theorem orbit_stabiliser {X : Type v} [TopSpace X] [MulAction G X] [ContinuousAction G X]
    (hG : IsCompactSpace G) (hX : @T2Space X (‹TopSpace X›).toMathlib) (x : X) :
    ∃ h : Homeomorph (G ⧸ MulAction.stabilizer G x) (MulAction.orbit G x),
      ∀ g : G, ((h.toEquiv (g : G ⧸ MulAction.stabilizer G x) : MulAction.orbit G x) : X) =
        g • x := by
  let S := MulAction.stabilizer G x
  -- The bijection `gS ↦ gx` (algebra).
  let f : G ⧸ S ≃ MulAction.orbit G x := (MulAction.orbitEquivQuotientStabilizer G x).symm
  have hfq : ∀ g : G, ((f (g : G ⧸ S) : MulAction.orbit G x) : X) = g • x := fun g => rfl
  -- It is continuous: `f ∘ q` is `g ↦ gx`, and `q` is a quotient map.
  have hf : Continuous f := by
    rw [continuous_quotient_iff]
    have hk : Continuous (fun g : G => g • x) :=
      ContinuousAction.continuous_smul.comp (continuous_prodMk.mpr ⟨continuous_id, continuous_const⟩)
    intro V hV
    obtain ⟨U, hU, rfl⟩ := hV
    exact hk U hU
  -- `G/S` is compact, as the image of `G`.
  have hcpt : IsCompactSpace (G ⧸ S) :=
    hG.of_surjective continuous_quotient_mk QuotientGroup.mk_surjective
  -- It is closed (Analysis I 5.3), by the bridges.
  have hclosed : IsClosedMap f := by
    let mX : TopologicalSpace X := (‹TopSpace X›).toMathlib
    let mQ : TopologicalSpace (G ⧸ S) := (instTopSpaceQuotientSubgroup S).toMathlib
    let mO : TopologicalSpace (MulAction.orbit G x) :=
      (subspace (MulAction.orbit G x)).toMathlib
    have hmO : mO = (instTopologicalSpaceSubtype : TopologicalSpace (MulAction.orbit G x)) :=
      subspace_toMathlib _
    have : CompactSpace (G ⧸ S) := (isCompactSpace_iff_mathlib).mp hcpt
    have : T2Space X := hX
    have hT2 : @T2Space (MulAction.orbit G x) mO := by
      rw [hmO]; infer_instance
    exact isClosedMap_of_mathlib_eq rfl rfl
      (@Continuous.isClosedMap _ _ mQ mO _ _ f (mathlib_continuous_of_eq rfl rfl hf))
  -- A closed continuous bijection is a homeomorphism (week 1).
  obtain ⟨h, hh⟩ := (homeomorph_iff_isOpenMap hf f.bijective).mpr
    ((isOpenMap_iff_isClosedMap f.bijective).mpr hclosed)
  exact ⟨h, fun g => by rw [hh]; rfl⟩

end GroupAction

/-! ## Equivalence of categories (`def:equivalence`, `prop:equivalence-criterion`) -/

section Equivalence
open CategoryTheory

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]

/-- `def:equivalence`: in part, its first sentence only: a functor `F : C ⥤ D` is an equivalence of
categories if there are a functor `G : D ⥤ C` and natural isomorphisms `GF ≅ 1_C` and `FG ≅ 1_D`.
(Lean: `F ⋙ G` is the composite `G ∘ F`; "essentially surjective", the second sentence, is
Mathlib's `Functor.EssSurj`, used in `equivalence_criterion`, and is stated as
`IsEssentiallySurjective` in `Week11Completions`.) Mathlib: `Functor.IsEquivalence`, which is *defined* as the conjunction below;
`Functor.IsEquivalence.mk'` is the book's definition. -/
def IsEquivalenceOfCategories (F : C ⥤ D) : Prop :=
  ∃ G : D ⥤ C, Nonempty (F ⋙ G ≅ 𝟭 C) ∧ Nonempty (G ⋙ F ≅ 𝟭 D)

/-- If `GF ≅ 1`, then `F` is faithful: `f = α⁻¹ ∘ GF(f) ∘ α'` by naturality of `α`, so `F f = F f'`
gives `f = f'`. This is the book's argument. -/
theorem faithful_of_comp_iso (F : C ⥤ D) (G : D ⥤ C) (α : F ⋙ G ≅ 𝟭 C) : F.Faithful where
  map_injective {c c'} f f' h := by
    have key : ∀ f : c ⟶ c', f = α.inv.app c ≫ G.map (F.map f) ≫ α.hom.app c' := by
      intro f
      have := α.hom.naturality f
      simp only [Functor.comp_map, Functor.id_map] at this
      rw [this]
      simp
    rw [key f, key f', h]

/-- **`prop:equivalence-criterion`**: a functor is an equivalence if and only if it is fully
faithful and essentially surjective.

The book's proof, forward: `d ≅ F(G(d))` by `β_d`, so `F` is essentially surjective; `F` and `G`
are faithful (`faithful_of_comp_iso`); and given `g : F(c) → F(c')`, put
`f = α_{c'} ∘ G(g) ∘ α_c⁻¹`; naturality of `α` gives `GF(f) = G(g)`, so `F(f) = g` as `G` is
faithful. Converse, as in the book: for each `d` choose `G(d)` and `β_d : F(G(d)) ≅ d` (essential
surjectivity and choice); `G(g)` is the one morphism with `F(G(g)) = β_{d'}⁻¹ ∘ g ∘ β_d`, which
exists as `F` is full and is unique as `F` is faithful, so `G` is a functor (`map_id`, `map_comp`
by faithfulness) and `β` is natural; finally `β_{F(c)}` is `F` of exactly one morphism
`α_c : GF(c) → c`, an isomorphism (its inverse found the same way) and natural, as `F` is
faithful. No Mathlib construction (`Functor.inv`, `asEquivalence`) is used. The category theory
itself (categories, functors, natural isomorphisms) is Mathlib's, as the course has none; "fully
faithful" is the two classes `Functor.Full` and `Functor.Faithful`, "essentially surjective" is
`Functor.EssSurj`. -/
theorem equivalence_criterion (F : C ⥤ D) :
    IsEquivalenceOfCategories F ↔ F.Full ∧ F.Faithful ∧ F.EssSurj := by
  constructor
  · rintro ⟨G, ⟨α⟩, ⟨β⟩⟩
    have hF : F.Faithful := faithful_of_comp_iso F G α
    have hG : G.Faithful := faithful_of_comp_iso G F β
    refine ⟨⟨fun {c c'} g => ?_⟩, hF, ⟨fun d => ⟨G.obj d, ⟨β.app d⟩⟩⟩⟩
    refine ⟨α.inv.app c ≫ G.map g ≫ α.hom.app c', ?_⟩
    apply hG.map_injective
    have := α.hom.naturality (α.inv.app c ≫ G.map g ≫ α.hom.app c')
    simp only [Functor.comp_map, Functor.id_map] at this
    rw [← cancel_mono (α.hom.app c')]
    simpa using this
  · rintro ⟨h1, h2, h3⟩
    -- For each object `d` choose an object `G(d)` and an isomorphism `β_d : F(G(d)) ≅ d`
    -- (essential surjectivity, and the axiom of choice).
    choose Gobj hβ using fun d : D => h3.mem_essImage d
    let β : ∀ d, F.obj (Gobj d) ≅ d := fun d => (hβ d).some
    -- Since `F` is full, a morphism `F(a) → F(b)` is `F` of a morphism `a → b`, unique as `F`
    -- is faithful.
    let lift : ∀ {a b : C}, (F.obj a ⟶ F.obj b) → (a ⟶ b) :=
      fun g => Classical.choose (h1.map_surjective g)
    have lift_spec : ∀ {a b : C} (g : F.obj a ⟶ F.obj b), F.map (lift g) = g :=
      fun g => Classical.choose_spec (h1.map_surjective g)
    -- `G(g)` is the one morphism with `F(G(g)) = β_{d'}⁻¹ ∘ g ∘ β_d`; uniqueness makes `G` a
    -- functor.
    let G : D ⥤ C :=
      { obj := Gobj
        map := fun {d d'} g => lift ((β d).hom ≫ g ≫ (β d').inv)
        map_id := fun d => by
          apply h2.map_injective
          rw [lift_spec, F.map_id]
          simp
        map_comp := fun {d d' d''} f g => by
          apply h2.map_injective
          rw [F.map_comp, lift_spec, lift_spec, lift_spec]
          simp }
    have hG : ∀ {d d' : D} (g : d ⟶ d'), F.map (G.map g) = (β d).hom ≫ g ≫ (β d').inv :=
      fun g => lift_spec _
    -- `β` is natural.
    let βi : G ⋙ F ≅ 𝟭 D :=
      NatIso.ofComponents β (fun {d d'} g => by
        simp only [Functor.comp_map, Functor.id_map]
        rw [hG]
        simp)
    -- `β_{F(c)}` is `F` of exactly one morphism `α_c : GF(c) → c`, an isomorphism, whose inverse
    -- is found the same way.
    let αi : F ⋙ G ≅ 𝟭 C :=
      NatIso.ofComponents
        (fun c => ⟨lift (β (F.obj c)).hom, lift (β (F.obj c)).inv, by
            apply h2.map_injective
            simp [lift_spec], by
            apply h2.map_injective
            simp [lift_spec]⟩)
        (fun {c c'} f => by
          -- natural because `F` is faithful.
          apply h2.map_injective
          simp only [Functor.comp_map, Functor.id_map, F.map_comp, lift_spec]
          rw [hG]
          simp)
    exact ⟨G, ⟨αi⟩, ⟨βi⟩⟩

end Equivalence

end

end Course

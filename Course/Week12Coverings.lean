/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 12: maps of coverings, the universal cover, deck transformations, `π₁` of an orbit space

This file proves the statements of week 12 of the book that follow from the lifting criterion
of `Week11Monodromy`. A plan until the lecture.

* Maps of coverings (`def:covering-morphism`, `thm:covering-homomorphism`): for pointed coverings
  `p_i : (E_i, e_i) → (B, x)` of a locally path-connected `B` with `E₁` path-connected, there is a
  morphism `φ : E₁ → E₂` with `φ(e₁) = e₂` iff `H₁ ⊆ H₂`, and it is unique; if `E₂` is
  path-connected too, it is an isomorphism iff `H₁ = H₂`.
* The universal cover (`cor:universal`), relative to a given universal cover `(U, u)`: there is
  exactly one morphism `U → E` taking `u` to a given `e`; a second universal cover is isomorphic
  to `U`, by a unique isomorphism once the base points are fixed.
* Deck transformations (`def:deck`, `thm:deck-group`): `Aut(p) ≅ N(H)/H`. The fibre `p⁻¹(x)` is a
  transitive right `π₁(B, x)`-set with the stabiliser `H = p_* π₁(E, e)` of `e`
  (`Week11Monodromy`), a deck transformation acts on it by an automorphism, every automorphism
  is of this kind (`thm:covering-homomorphism`), and `Week12Deck.deck_group` computes the
  automorphisms of such a set.
* `π₁(E/Γ) ≅ Γ` (`thm:pi1-quotient`).

Departures from the book:
* `Aut(p)` is the subgroup `deckGroup p` of the permutations `φ` of `E` with `φ` and `φ⁻¹`
  continuous and `p ∘ φ = p` (Mathlib's `Equiv.Perm` and `Subgroup`, from Algebra I); the
  course's `Homeomorph` is a structure, not a group.
* `thm:deck-group` is proved by the route stated in the task, not the book's route through
  `thm:fibre-functor-ff` (not formalised): the restriction of a deck transformation to the fibre
  is an automorphism of the `π₁`-set (`Week11Monodromy.map_transport`, which is the naturality of
  the fibre functor), it is injective (`lift_unique`), and every automorphism arises
  (`thm:covering-homomorphism`, `Week12Deck.deck_group`). The last sentences of the theorem
  (normal iff `H` normal; `Aut ≅ π₁/H`; `Aut ≅ π₁` for a universal cover) are in
  `Week12Completions` (`deck_group_book`); here `Aut(p) ≅ π₁(B, x)` when `H = 1` is proved
  (`deck_group_trivial`), as `thm:pi1-quotient` needs.
* `thm:pi1-quotient` is proved for the quotient `Quotient (orbitRel Γ E)` of week 11, and gives an
  isomorphism `Γ ≃* π₁(E/Γ, q x₀)` for each `x₀`.
* The last part of `cor:universal` (the morphism is a covering, and onto, for connected `E`) is
  `tut-11:core-2` in the book; it is proved in `Week12Completions` (`covering_morphism_isCovering`),
  which also states the isomorphisms of `def:covering-morphism` (`IsCoveringIsomorphism`) and puts
  the clauses of `cor:universal` together (`universal_cover_book`).

New to Lean? Read `Course/README.md` first.
-/
import Course.Week11Monodromy
import Course.Week12Deck

universe u v w t

set_option warn.classDefReducibility false

namespace Course

open Set

noncomputable section

/-! ## A covering of a locally path-connected space is locally path-connected -/

section LPC
variable {E : Type u} {B : Type v} [TopSpace E] [TopSpace B] {p : E → B}

/-- The preimage under an open continuous surjection of a locally path-connected space... the
other way round: an open continuous surjection `q : A → C` from a locally path-connected `A`
has locally path-connected image `C`: `q` of a path-connected open set is path-connected and
open. -/
theorem locallyPathConnected_of_openMap {A : Type u} {C : Type v} [TopSpace A] [TopSpace C]
    {q : A → C} (hq : Continuous q) (hopen : IsOpenMap q) (hsurj : Function.Surjective q)
    (hA : LocallyPathConnected A) : LocallyPathConnected C := by
  intro c W hW hcW
  obtain ⟨a, rfl⟩ := hsurj c
  obtain ⟨V, hVo, haV, hVW, hpath⟩ := hA a (q ⁻¹' W) (hq W hW) hcW
  refine ⟨q '' V, hopen V hVo, ⟨a, haV, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hVW hv
  · rintro _ ⟨a', ha', rfl⟩ _ ⟨b', hb', rfl⟩
    obtain ⟨γ, hγ⟩ := hpath a' ha' b' hb'
    exact ⟨γ.map hq rfl rfl, fun s => ⟨γ s, hγ s, rfl⟩⟩

/-- A covering of a locally path-connected space is locally path-connected (the book uses this
in the proof of thm:covering-homomorphism: "`X̃₁`, like `X`, locally path-connected"). The book's argument:
a covering is a local homeomorphism. For an open `W ∋ e`, take the sheet `S ∋ e`; the set
`p(S ∩ W)` is open, so contains a path-connected open `V ∋ p(e)` of `B`, and `S ∩ p⁻¹(V)` is an
open neighbourhood of `e` inside `W`; two of its points are joined by the lift (in `S`) of a path
in `V` (`MapsHomeomorphically.exists_lift`). -/
theorem IsCovering.locallyPathConnected (hp : IsCovering p) (hB : LocallyPathConnected B) :
    LocallyPathConnected E := by
  intro e W hW heW
  obtain ⟨U, hU, hUo, 𝒮, hSo, -, hpre, hhom⟩ := hp.2 (p e)
  obtain ⟨S, hS𝒮, heS⟩ : e ∈ ⋃₀ 𝒮 := hpre ▸ hU
  obtain ⟨hinj, himg, -⟩ := hhom S hS𝒮
  have hsubU : p '' (S ∩ W) ⊆ U := himg ▸ image_mono inter_subset_left
  have hW' : IsOpen (p '' (S ∩ W)) := hp.isOpenMap _ ((hSo S hS𝒮).inter hW)
  obtain ⟨V, hVo, hpV, hVW', hVpath⟩ := hB (p e) _ hW' ⟨e, ⟨heS, heW⟩, rfl⟩
  refine ⟨S ∩ p ⁻¹' V, (hSo S hS𝒮).inter (hp.1 V hVo), ⟨heS, hpV⟩, ?_, ?_⟩
  · rintro x ⟨hxS, hxV⟩
    obtain ⟨s, ⟨hsS, hsW⟩, hsp⟩ := hVW' hxV
    rw [← hinj hsS hxS hsp]
    exact hsW
  · rintro a ⟨haS, haV⟩ b ⟨hbS, hbV⟩
    obtain ⟨η, hη⟩ := hVpath _ haV _ hbV
    obtain ⟨σ, hσc, hσS, hσp⟩ := MapsHomeomorphically.exists_lift (hhom S hS𝒮) (hSo S hS𝒮)
      (h := fun s : I => η s) η.continuous (fun s => hsubU (hVW' (hη s)))
    have h0 : σ 0 = a := hinj (hσS 0) haS ((hσp 0).trans η.source)
    have h1 : σ 1 = b := hinj (hσS 1) hbS ((hσp 1).trans η.target)
    refine ⟨⟨σ, hσc, h0, h1⟩, fun s => ⟨hσS s, ?_⟩⟩
    show p (σ s) ∈ V
    rw [hσp s]
    exact hη s

end LPC

/-! ## Maps of coverings (`def:covering-morphism`, `thm:covering-homomorphism`) -/

section Morphisms
variable {B : Type v} [TopSpace B] {E₁ : Type u} {E₂ : Type w} [TopSpace E₁] [TopSpace E₂]
  {p₁ : E₁ → B} {p₂ : E₂ → B}

/-- `def:covering-morphism`: in part, a map of coverings from `p₁` to `p₂` is a continuous
`φ : E₁ → E₂` with `p₂ ∘ φ = p₁`. (An isomorphism, a morphism with an inverse morphism, is
`Week12Completions.IsCoveringIsomorphism`, which states the whole definition.) -/
def IsCoveringMorphism (p₁ : E₁ → B) (p₂ : E₂ → B) (φ : E₁ → E₂) : Prop :=
  Continuous φ ∧ ∀ e, p₂ (φ e) = p₁ e

/-- `thm:covering-homomorphism`: in part, let `B` be locally path-connected,
`p_i : (E_i, e_i) → (B, x)` coverings, `H_i = p_{i*} π₁(E_i, e_i)`, with `E₁` path-connected. There is a morphism
`φ : E₁ → E₂` with `φ(e₁) = e₂` if and only if `H₁ ⊆ H₂`, and then it is unique. If `E₂` is
path-connected too, such a `φ` is an isomorphism (has an inverse morphism) if and only if
`H₁ = H₂`.

(In part: the isomorphism is written inline, as a morphism with an inverse morphism. The whole
statement, with `IsCoveringIsomorphism`, is `Week12Completions.covering_homomorphism_iso`; the
sentences after the theorem are `Week12Completions.covering_morphism_isCovering` and
`Week12Completions.isomorphic_iff_conjugate`.)

The book's proof: a morphism is exactly a lift of `p₁` through `p₂`; the lifting criterion,
`thm:lifting-criterion`, applies to `E₁`, path-connected and, like `B`, locally path-connected
(`IsCovering.locallyPathConnected`). If `H₁ = H₂` there are morphisms both ways, and the two
composites are lifts of `p_i` through itself fixing `e_i`, hence identities by uniqueness.
Conversely an inverse `ψ` is a lift of `p₂` through `p₁`, so `H₂ ⊆ H₁`. -/
theorem covering_homomorphism (hB : LocallyPathConnected B) (hp₁ : IsCovering p₁)
    (hp₂ : IsCovering p₂) (hE₁ : PathConnected E₁) {x : B} {e₁ : E₁} {e₂ : E₂}
    (h₁ : p₁ e₁ = x) (h₂ : p₂ e₂ = x) :
    ((∃ φ : E₁ → E₂, IsCoveringMorphism p₁ p₂ φ ∧ φ e₁ = e₂) ↔
      (induced p₁ hp₁.1 h₁).range ≤ (induced p₂ hp₂.1 h₂).range) ∧
    (∀ φ φ' : E₁ → E₂, IsCoveringMorphism p₁ p₂ φ → IsCoveringMorphism p₁ p₂ φ' →
      φ e₁ = e₂ → φ' e₁ = e₂ → φ = φ') ∧
    (PathConnected E₂ → ∀ φ : E₁ → E₂, IsCoveringMorphism p₁ p₂ φ → φ e₁ = e₂ →
      ((∃ ψ : E₂ → E₁, IsCoveringMorphism p₂ p₁ ψ ∧ (∀ e, ψ (φ e) = e) ∧ ∀ e, φ (ψ e) = e) ↔
        (induced p₁ hp₁.1 h₁).range = (induced p₂ hp₂.1 h₂).range)) := by
  have hL₁ := hp₁.locallyPathConnected hB
  have hcrit := lifting_criterion hp₂ hE₁ hL₁ hp₁.1 h₁ h₂
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨φ, ⟨hc, hpφ⟩, hφe⟩
    exact hcrit.1.mp ⟨φ, hc, hpφ, hφe⟩
  · intro hle
    obtain ⟨g, hg, hpg, hge⟩ := hcrit.1.mpr hle
    exact ⟨g, ⟨hg, hpg⟩, hge⟩
  · intro φ φ' hφ hφ' h h'
    exact hcrit.2 φ φ' hφ.1 hφ'.1 hφ.2 hφ'.2 h h'
  · intro hE₂ φ hφ hφe
    have hL₂ := hp₂.locallyPathConnected hB
    constructor
    · rintro ⟨ψ, hψ, hψφ, hφψ⟩
      refine le_antisymm (hcrit.1.mp ⟨φ, hφ.1, hφ.2, hφe⟩) ?_
      exact range_le_of_lift hp₁ hp₂.1 h₂ h₁ hψ.1 hψ.2 (by rw [← hφe, hψφ])
    · intro hrange
      have hcrit' := lifting_criterion hp₁ hE₂ hL₂ hp₂.1 h₂ h₁
      obtain ⟨ψ, hψc, hψp, hψe⟩ := hcrit'.1.mpr hrange.ge
      refine ⟨ψ, ⟨hψc, hψp⟩, fun e => ?_, fun e => ?_⟩
      · have := lift_unique hp₁ hE₁ (f := p₁) (g₁ := fun e => ψ (φ e)) (g₂ := id)
          (hψc.comp hφ.1) continuous_id (fun z => by rw [hψp, hφ.2]) (fun z => rfl) (y := e₁)
          (by show ψ (φ e₁) = e₁; rw [hφe, hψe])
        exact congrFun this e
      · have := lift_unique hp₂ hE₂ (f := p₂) (g₁ := fun e => φ (ψ e)) (g₂ := id)
          (hφ.1.comp hψc) continuous_id (fun z => by rw [hφ.2, hψp]) (fun z => rfl) (y := e₂)
          (by show φ (ψ e₂) = e₂; rw [hψe, hφe])
        exact congrFun this e

/-- `cor:universal`: in part, relative to a given universal cover `(U, u)` of `B` (`B` is
path-connected by `IsUniversalCover`, and is assumed locally path-connected), with `u` over `x`:
for every covering `p₂` and `e` over `x` there is exactly one morphism `U → E₂` taking `u` to `e`
(`(U, u)` is initial among the pointed coverings of `(B, x)`). The subgroup of `(U, u)` is trivial,
so contained in that of `(E₂, e)`, and `thm:covering-homomorphism` applies. (The whole corollary is
`Week12Completions.universal_cover_book`.) -/
theorem universal_cover_initial (hB : LocallyPathConnected B) {q : E₁ → B}
    (hq : IsUniversalCover q) {u : E₁} {x : B} (hu : q u = x) (hp : IsCovering p₂) {e : E₂}
    (he : p₂ e = x) : ∃! φ : E₁ → E₂, IsCoveringMorphism q p₂ φ ∧ φ u = e := by
  have hcov := covering_homomorphism hB hq.1 hp hq.2.1.1 hu he
  have hle : (induced q hq.1.1 hu).range ≤ (induced p₂ hp.1 he).range := by
    rintro _ ⟨a, rfl⟩
    rw [hq.2.1.2 u a, map_one]
    exact one_mem _
  obtain ⟨φ, hφ⟩ := hcov.1.mpr hle
  exact ⟨φ, hφ, fun φ' hφ' => hcov.2.1 φ' φ hφ'.1 hφ.1 hφ'.2 hφ.2⟩

/-- `cor:universal`: in part, the last sentence: a universal cover is unique up to isomorphism,
and up to a unique one once base points over `x` are fixed. Given universal covers `q : E₁ → B`,
`q' : E₂ → B` and `u` over `x`, there is a point `u'` of `E₂` over `x` (lift a path in `B` from
the image of any point of `E₂` to `x`), and for each such `u'` a unique morphism taking `u` to `u'`,
which has an inverse morphism. (The whole corollary is `Week12Completions.universal_cover_book`,
which writes the inverse morphism as `IsCoveringIsomorphism`.) -/
theorem universal_cover_unique (hB : LocallyPathConnected B) {q : E₁ → B}
    (hq : IsUniversalCover q) {q' : E₂ → B} (hq' : IsUniversalCover q') {u : E₁} {x : B}
    (hu : q u = x) :
    (∃ u' : E₂, q' u' = x) ∧ ∀ u' : E₂, q' u' = x →
      ∃ φ : E₁ → E₂, (IsCoveringMorphism q q' φ ∧ φ u = u' ∧
        ∃ ψ : E₂ → E₁, IsCoveringMorphism q' q ψ ∧ (∀ e, ψ (φ e) = e) ∧ ∀ e, φ (ψ e) = e) ∧
        ∀ φ' : E₁ → E₂, IsCoveringMorphism q q' φ' → φ' u = u' → φ' = φ := by
  refine ⟨?_, fun u' hu' => ?_⟩
  · obtain ⟨u''⟩ := hq'.2.1.1.1
    obtain ⟨γ⟩ := hq.2.2.2 (q' u'') x
    obtain ⟨g, hg, hpg, hg0⟩ := hq'.1.exists_lift_path γ.continuous u'' γ.source.symm
    exact ⟨g 1, (hpg 1).trans γ.target⟩
  · have hcov := covering_homomorphism hB hq.1 hq'.1 hq.2.1.1 hu hu'
    have hle : (induced q hq.1.1 hu).range ≤ (induced q' hq'.1.1 hu').range := by
      rintro _ ⟨a, rfl⟩
      rw [hq.2.1.2 u a, map_one]
      exact one_mem _
    have hle' : (induced q' hq'.1.1 hu').range ≤ (induced q hq.1.1 hu).range := by
      rintro _ ⟨a, rfl⟩
      rw [hq'.2.1.2 u' a, map_one]
      exact one_mem _
    obtain ⟨φ, hφ⟩ := hcov.1.mpr hle
    exact ⟨φ, ⟨hφ.1, hφ.2, (hcov.2.2 hq'.2.1.1 φ hφ.1 hφ.2).mpr (le_antisymm hle hle')⟩,
      fun φ' hφ' h' => hcov.2.1 φ' φ hφ' hφ.1 h' hφ.2⟩

end Morphisms

/-! ## Deck transformations (`def:deck`, `thm:deck-group`) -/

section Deck
variable {E : Type u} {B : Type v} [TopSpace E] [TopSpace B] {p : E → B}

/-- **`def:deck`**: the group `Aut(p)` of deck transformations of `p : E → B`: the permutations `φ`
of `E` such that `φ` and `φ⁻¹` are continuous (a homeomorphism) and `p ∘ φ = p`. -/
def deckGroup (p : E → B) : Subgroup (Equiv.Perm E) where
  carrier := {φ | Continuous φ ∧ Continuous φ.symm ∧ ∀ e, p (φ e) = p e}
  mul_mem' := by
    rintro a b ⟨ha, ha', ha''⟩ ⟨hb, hb', hb''⟩
    refine ⟨ha.comp hb, hb'.comp ha', fun e => ?_⟩
    exact (ha'' (b e)).trans (hb'' e)
  one_mem' := ⟨continuous_id, continuous_id, fun _ => rfl⟩
  inv_mem' := by
    rintro a ⟨ha, ha', ha''⟩
    refine ⟨ha', ha, fun e => ?_⟩
    have := ha'' (a.symm e)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

omit [TopSpace B] in
theorem deckCont (φ : deckGroup p) : Continuous φ.1 := φ.2.1
omit [TopSpace B] in
theorem deckOver (φ : deckGroup p) (e : E) : p (φ.1 e) = p e := φ.2.2.2 e

variable (hp : IsCovering p)

/-- A deck transformation restricts to a permutation of each fibre. -/
def deckRestrict (x : B) (φ : deckGroup p) : Equiv.Perm (Fibre hp x) where
  toFun e := ⟨φ.1 e.1, (deckOver φ e.1).trans e.2⟩
  invFun e := ⟨(φ⁻¹ : deckGroup p).1 e.1, (deckOver (φ⁻¹ : deckGroup p) e.1).trans e.2⟩
  left_inv e := Fibre.ext (Equiv.symm_apply_apply φ.1 e.1)
  right_inv e := Fibre.ext (Equiv.apply_symm_apply φ.1 e.1)

theorem deckRestrict_val (x : B) (φ : deckGroup p) (e : Fibre hp x) :
    (deckRestrict hp x φ e).1 = φ.1 e.1 := rfl

/-- Restriction to the fibre is a homomorphism `Aut(p) → Perm (p⁻¹(x))`. -/
def deckRestrictHom (x : B) : deckGroup p →* Equiv.Perm (Fibre hp x) where
  toFun := deckRestrict hp x
  map_one' := Equiv.ext fun _ => Fibre.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Fibre.ext rfl

/-- A deck transformation restricts to an automorphism of the right `π₁(B, x)`-set `p⁻¹(x)`:
it carries the lift of a path from `e` to the lift from `φ(e)`
(`Week11Monodromy.map_transport`, the naturality of the fibre functor). -/
theorem deckRestrict_smul (x : B) (φ : deckGroup p) (a : (pi1 x)ᵐᵒᵖ) (e : Fibre hp x) :
    deckRestrict hp x φ (a • e) = a • deckRestrict hp x φ e :=
  map_transport hp hp (deckCont φ) (deckOver φ) a.unop e

/-- `thm:deck-group`: in part, let `p : (E, e) → (B, x)` be a covering of a locally path-connected
space with `E` path-connected, `H = p_* π₁(E, e)` and `N(H)` its normaliser in `π₁(B, x)`. Then
`Aut(p) ≅ N(H)/H`.

The route: restriction to the fibre `p⁻¹(x)` is an injective homomorphism from `Aut(p)` into the
automorphisms of the transitive right `π₁(B, x)`-set `p⁻¹(x)` of stabiliser `H`
(`transport_eq_self_iff`, `monodromy_isPretransitive`); it is onto, because an automorphism `α`
sends `e` to `α(e)`, whose stabiliser is again `H` (`α` commutes with the action), so by
`thm:covering-homomorphism` there is a deck transformation taking `e` to `α(e)`, which agrees with
`α` on the whole fibre by transitivity; and `Week12Deck.deck_group` identifies those automorphisms
with `N(H)/H`. (The other clauses of the theorem, and the whole of it, are
`Week12Completions.deck_group_book`.) -/
theorem deck_group (hB : LocallyPathConnected B) (hE : PathConnected E) {x : B}
    (e : Fibre hp x) :
    Nonempty (deckGroup p ≃*
      (Subgroup.normalizer ((induced p hp.1 e.2).range : Set (pi1 x)) ⧸
        (induced p hp.1 e.2).range.subgroupOf
          (Subgroup.normalizer ((induced p hp.1 e.2).range : Set (pi1 x))))) := by
  have := monodromy_isPretransitive hp hE x
  obtain ⟨iso⟩ := Week12Deck.deck_group (G := pi1 x) (X := Fibre hp x) e
    (induced p hp.1 e.2).range (fun g => (transport_eq_self_iff hp e g).symm)
  let C := Subgroup.centralizer (Set.range (MulAction.toPermHom (pi1 x)ᵐᵒᵖ (Fibre hp x)))
  have hmem : ∀ φ : deckGroup p, deckRestrictHom hp x φ ∈ C := by
    intro φ
    rw [Week12Deck.deck_centralizer_iff]
    intro g y
    exact deckRestrict_smul hp x φ (MulOpposite.op g) y
  let f : deckGroup p →* C := (deckRestrictHom hp x).codRestrict C hmem
  have hinj : Function.Injective f := by
    intro φ ψ h
    have h1 : deckRestrict hp x φ = deckRestrict hp x ψ := congrArg Subtype.val h
    have h2 : φ.1 e.1 = ψ.1 e.1 := congrArg Fibre.val (Equiv.congr_fun h1 e)
    exact Subtype.ext (Equiv.ext (congrFun (lift_unique hp hE (f := p) (deckCont φ) (deckCont ψ)
      (deckOver φ) (deckOver ψ) h2)))
  have hsurj : Function.Surjective f := by
    rintro ⟨α, hα⟩
    have hcomm := (Week12Deck.deck_centralizer_iff α).mp hα
    have hH : (induced p hp.1 (α e).2).range = (induced p hp.1 e.2).range := by
      ext g
      rw [← transport_eq_self_iff hp (α e) g, ← transport_eq_self_iff hp e g]
      have hc : α (transport hp g e) = transport hp g (α e) := hcomm g e
      rw [← hc]
      exact α.injective.eq_iff
    have hcov := covering_homomorphism hB hp hp hE e.2 (α e).2
    obtain ⟨φ, hφ, hφe⟩ := hcov.1.mpr hH.ge
    obtain ⟨ψ, hψ, hψφ, hφψ⟩ := (hcov.2.2 hE φ hφ hφe).mpr hH.symm
    let Φ : Equiv.Perm E := ⟨φ, ψ, hψφ, hφψ⟩
    have hΦ : Φ ∈ deckGroup p := ⟨hφ.1, hψ.1, hφ.2⟩
    refine ⟨⟨Φ, hΦ⟩, Subtype.ext (Equiv.ext fun e' => ?_)⟩
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq (pi1 x)ᵐᵒᵖ e e'
    have h1 : deckRestrict hp x ⟨Φ, hΦ⟩ e = α e := Fibre.ext hφe
    have h2 : α (a • e) = a • α e := by
      have := hcomm a.unop e
      rwa [MulOpposite.op_unop] at this
    show deckRestrict hp x ⟨Φ, hΦ⟩ (a • e) = α (a • e)
    rw [deckRestrict_smul, h1, h2]
  exact ⟨(MulEquiv.ofBijective f ⟨hinj, hsurj⟩).trans iso⟩

/-- `thm:deck-group`: in part, `Aut(p) ≅ π₁(B, x)` when `H = p_* π₁(E, e)` is trivial (the universal
cover): the normaliser of `1` is everything, and `N(1)/1 = π₁(B, x)`. (For a universal cover
itself: `Week12Completions.deck_group_universal`.) -/
theorem deck_group_trivial (hB : LocallyPathConnected B) (hE : PathConnected E) {x : B}
    (e : Fibre hp x) (hH : ∀ a : pi1 x, a ∈ (induced p hp.1 e.2).range → a = 1) :
    Nonempty (deckGroup p ≃* pi1 x) := by
  obtain ⟨iso⟩ := deck_group hp hB hE e
  have hbot : (induced p hp.1 e.2).range = ⊥ :=
    le_antisymm (fun a ha => (Subgroup.mem_bot).mpr (hH a ha)) bot_le
  set H := (induced p hp.1 e.2).range with hHdef
  have hN : Subgroup.normalizer (H : Set (pi1 x)) = ⊤ := by
    rw [hbot]
    exact Subgroup.normalizer_eq_top_iff.mpr inferInstance
  set N := Subgroup.normalizer (H : Set (pi1 x)) with hNdef
  have hsurj : Function.Surjective N.subtype := fun g => ⟨⟨g, by rw [hN]; exact Subgroup.mem_top g⟩, rfl⟩
  have hker : H.subgroupOf N = N.subtype.ker := by
    ext n
    rw [Subgroup.mem_subgroupOf, hbot, MonoidHom.mem_ker, Subgroup.mem_bot]
    rfl
  exact ⟨iso.trans ((QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective N.subtype hsurj))⟩

end Deck

/-! ## The fundamental group of an orbit space (`thm:pi1-quotient`) -/

section Quotient
variable {Γ : Type t} {E : Type u} [Group Γ] [MulAction Γ E] [TopSpace E]

/-- **`thm:pi1-quotient`**: let `Γ` act on a simply connected, locally path-connected space `E`
by a covering space action. Then `π₁(E/Γ) ≅ Γ`: for every `x₀ ∈ E`, `π₁(E/Γ, q x₀) ≅ Γ`.

The book's proof: `q : E → E/Γ` is a covering (`quotient_covering`) and `E` is simply connected, so
`π₁(E/Γ) ≅ Aut(q)` (`deck_group_trivial`), which needs `E/Γ` locally path-connected: it is the
image of `E` under the open map `q` (`locallyPathConnected_of_openMap`). Each `g ∈ Γ` is a deck
transformation, `g ↦ g` is injective because `Γ` acts freely (if `gx₀ = x₀` then
`x₀ ∈ gU ∩ U`, so `g = 1`), and onto: a deck transformation `φ` has `φ(x₀) = g x₀` for some `g`,
and `φ`, `g` are lifts of `q` agreeing at `x₀` (`lift_unique`). -/
theorem pi1_quotient (hΓ : IsCoveringSpaceAction Γ E) (hE : SimplyConnected E)
    (hL : LocallyPathConnected E) (x₀ : E) :
    Nonempty (Γ ≃* pi1 (orbitProj Γ E x₀)) := by
  have hq := quotient_covering hΓ
  have hLq : LocallyPathConnected (Quotient (MulAction.orbitRel Γ E)) :=
    locallyPathConnected_of_openMap hq.1 hΓ.isOpenMap_orbitProj
      (fun b => Quotient.inductionOn b fun x => ⟨x, rfl⟩) hL
  let e : Fibre hq (orbitProj Γ E x₀) := ⟨x₀, rfl⟩
  obtain ⟨iso⟩ := deck_group_trivial hq hLq hE.1 e (fun a ha => by
    obtain ⟨g, rfl⟩ := ha
    rw [hE.2 x₀ g, map_one])
  have hmem : ∀ g : Γ, MulAction.toPermHom Γ E g ∈ deckGroup (orbitProj Γ E) := by
    intro g
    refine ⟨hΓ.1 g, hΓ.1 g⁻¹, fun y => ?_⟩
    exact (orbitProj_eq_iff.mpr ⟨g, rfl⟩ : orbitProj Γ E (g • y) = orbitProj Γ E y)
  let f : Γ →* deckGroup (orbitProj Γ E) := (MulAction.toPermHom Γ E).codRestrict _ hmem
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hgx : g • x₀ = x₀ := by
      have := congrArg (fun φ : deckGroup (orbitProj Γ E) => φ.1 x₀) hg
      exact this
    obtain ⟨U, hUo, hxU, hdisj⟩ := hΓ.2 x₀
    by_contra hg1
    exact Set.disjoint_left.mp (hdisj g hg1) ⟨x₀, hxU, hgx⟩ (hgx ▸ hxU)
  have hsurj : Function.Surjective f := by
    intro φ
    obtain ⟨g, hg⟩ := orbitProj_eq_iff.mp (deckOver φ x₀)
    refine ⟨g, Subtype.ext (Equiv.ext fun y => ?_)⟩
    have := lift_unique hq hE.1 (f := orbitProj Γ E) (g₁ := fun y => g • y)
      (g₂ := φ.1) (hΓ.1 g) (deckCont φ) (fun y => orbitProj_eq_iff.mpr ⟨g, rfl⟩)
      (fun y => deckOver φ y) (y := x₀) hg
    exact congrFun this y
  exact ⟨(MulEquiv.ofBijective f ⟨hinj, hsurj⟩).trans iso⟩

end Quotient

end

end Course

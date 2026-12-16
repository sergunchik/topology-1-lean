/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 12, completed: isomorphisms of coverings, normal coverings, the deck group of a normal one

This file adds the clauses of week 12 that `Week12Coverings` and `Week12Deck` leave out, on the
same foundation (`Week11Monodromy`: path lifting, the fibre functor, the monodromy action, the
lifting criterion). A plan until the lecture.

* Isomorphisms of coverings (`def:covering-morphism`): an isomorphism is a morphism with an
  inverse morphism (`IsCoveringIsomorphism`); the identity, the inverse and the composite of
  isomorphisms are isomorphisms, and the isomorphisms of `p` with itself are the deck
  transformations (`mem_deckGroup_iff`).
* Maps of coverings (`thm:covering-homomorphism`): the sentences after the theorem. A morphism
  `φ : Ẽ₁ → Ẽ₂` with `Ẽ₁` non-empty and `Ẽ₂` connected is itself a covering, and onto
  (`covering_morphism_isCovering`); and two path-connected coverings with points over `x` are
  isomorphic as unpointed coverings exactly when their subgroups are conjugate
  (`isomorphic_iff_conjugate`). With `covering_homomorphism_iso` the theorem is stated here
  with its isomorphisms in the new vocabulary.
* Deck transformations (`def:normal-covering`, `thm:deck-group`): a normal covering is one whose
  deck group is transitive on each fibre (`IsNormalCovering`); a deck transformation carries `e`
  to `e'` only if their subgroups are equal and, for `Ẽ` path-connected, if they are
  (`deck_range_eq`, `exists_deck_of_range_eq`: the second sentence of `prop:deck-free`, whose
  whole statement is `deck_free` in `Week11Completions`); `p` is normal exactly when
  `H = p_* π₁(Ẽ, e)` is normal (`isNormalCovering_iff`), and then `Aut(p) ≅ π₁(B, x)/H`
  (`deck_group_of_normal`); for the universal cover `Aut(p) ≅ π₁(B, x)`
  (`deck_group_universal`). `deck_group_book` puts the clauses of the theorem together.
* The universal cover (`cor:universal`): `universal_cover_book` puts together the clauses of the
  corollary, of which `Week12Coverings` has all but "the morphism is itself a covering, and onto"
  and the statement of "unique up to isomorphism" with `IsCoveringIsomorphism`.

Departures from the book:
* The statements are those of the book, with the hypotheses of `Week12Coverings`: `B` locally
  path-connected, `Ẽ` path-connected, a point `e` of the fibre over `x`. A normal covering is
  defined for any `p : E → B`, by the condition on pairs of points of one fibre; the book
  defines it for a covering.
* "Conjugate subgroups" (`isomorphic_iff_conjugate`) is stated as `H₁ = c⁻¹ H₂ c` for some
  `c ∈ π₁(B, x)`, the form the book's text produces (`g⁻¹ H₂ g` is the subgroup of `e₂ · g`).
* The proof of `thm:deck-group` is the route of `Week12Coverings.deck_group`, not the book's
  route through the full faithfulness of the fibre functor (`thm:fibre-functor-ff`), which is
  not formalised; so is that of `isNormalCovering_iff`, where the book's "a deck transformation
  carries the lifts of a path to lifts of the same path" is `Week11Monodromy.map_transport`.

New to Lean? Read `Course/README.md` first.
-/
import Course.Week11Monodromy
import Course.Week12Deck
import Course.Week12Coverings

universe u v w

set_option warn.classDefReducibility false

namespace Course

open Set

noncomputable section

/-! ## Isomorphisms of coverings (`def:covering-morphism`) -/

section Iso
variable {B : Type v} {E₁ : Type u} {E₂ : Type w} [TopSpace E₁] [TopSpace E₂]
  {p₁ : E₁ → B} {p₂ : E₂ → B}

/-- **`def:covering-morphism`**: a map of coverings from `p₁ : Ẽ₁ → X` to `p₂ : Ẽ₂ → X`
(`def:covering-category`: a map `φ` with `p₂ φ = p₁`), also called a morphism or homomorphism of
coverings (`IsCoveringMorphism`), is an *isomorphism* if it has an inverse morphism: a map of
coverings `ψ` from `p₂` to `p₁` with `ψ φ = id` and `φ ψ = id`. -/
def IsCoveringIsomorphism (p₁ : E₁ → B) (p₂ : E₂ → B) (φ : E₁ → E₂) : Prop :=
  IsCoveringMorphism p₁ p₂ φ ∧ ∃ ψ : E₂ → E₁, IsCoveringMorphism p₂ p₁ ψ ∧
    (∀ e, ψ (φ e) = e) ∧ ∀ e, φ (ψ e) = e

/-- The identity is an isomorphism of a covering with itself. (def:covering-morphism.) -/
theorem IsCoveringIsomorphism.refl (p₁ : E₁ → B) : IsCoveringIsomorphism p₁ p₁ id :=
  ⟨⟨continuous_id, fun _ => rfl⟩, id, ⟨continuous_id, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-- An inverse morphism is an isomorphism too: if `φ` is an isomorphism from `p₁` to `p₂` with
inverse `ψ`, then `ψ` is an isomorphism from `p₂` to `p₁`, with inverse `φ`.
(def:covering-morphism.) -/
theorem IsCoveringIsomorphism.symm {φ : E₁ → E₂} (h : IsCoveringIsomorphism p₁ p₂ φ) :
    ∃ ψ : E₂ → E₁, IsCoveringIsomorphism p₂ p₁ ψ ∧ (∀ e, ψ (φ e) = e) ∧ ∀ e, φ (ψ e) = e := by
  obtain ⟨hφ, ψ, hψ, hψφ, hφψ⟩ := h
  exact ⟨ψ, ⟨hψ, φ, hφ, hφψ, hψφ⟩, hψφ, hφψ⟩

/-- The composite of isomorphisms is an isomorphism: the composite of the inverses, in the other
order, is its inverse. (def:covering-morphism.) -/
theorem IsCoveringIsomorphism.trans {E₃ : Type*} [TopSpace E₃] {p₃ : E₃ → B} {φ : E₁ → E₂}
    {χ : E₂ → E₃} (h : IsCoveringIsomorphism p₁ p₂ φ) (h' : IsCoveringIsomorphism p₂ p₃ χ) :
    IsCoveringIsomorphism p₁ p₃ (χ ∘ φ) := by
  obtain ⟨⟨hφc, hφp⟩, ψ, ⟨hψc, hψp⟩, hψφ, hφψ⟩ := h
  obtain ⟨⟨hχc, hχp⟩, ω, ⟨hωc, hωp⟩, hωχ, hχω⟩ := h'
  refine ⟨⟨hχc.comp hφc, fun e => by simp only [Function.comp, hχp, hφp]⟩, ψ ∘ ω,
    ⟨hψc.comp hωc, fun e => by simp only [Function.comp, hψp, hωp]⟩, fun e => ?_, fun e => ?_⟩
  · simp only [Function.comp, hωχ, hψφ]
  · simp only [Function.comp, hφψ, hχω]

/-- An isomorphism of coverings is a bijection (its inverse morphism is its two-sided inverse).
(def:covering-morphism.) -/
theorem IsCoveringIsomorphism.bijective {φ : E₁ → E₂} (h : IsCoveringIsomorphism p₁ p₂ φ) :
    Function.Bijective φ := by
  obtain ⟨-, ψ, -, hψφ, hφψ⟩ := h
  exact ⟨Function.LeftInverse.injective hψφ, Function.RightInverse.surjective hφψ⟩

end Iso

section IsoDeck
variable {E : Type u} {B : Type v} [TopSpace E] [TopSpace B] {p : E → B}

omit [TopSpace B] in
/-- A permutation `φ` of `E` is a deck transformation of `p` (def:deck: a homeomorphism with
`p φ = p`) exactly when it is an isomorphism of the covering `p` with itself
(def:covering-morphism). -/
theorem mem_deckGroup_iff (φ : Equiv.Perm E) :
    φ ∈ deckGroup p ↔ IsCoveringIsomorphism p p φ := by
  constructor
  · rintro ⟨hc, hc', hp⟩
    exact ⟨⟨hc, hp⟩, φ.symm, ⟨hc', fun e => by
      have := hp (φ.symm e)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm⟩, φ.symm_apply_apply, φ.apply_symm_apply⟩
  · rintro ⟨⟨hc, hp⟩, ψ, ⟨hψc, -⟩, hψφ, hφψ⟩
    have hψ : ψ = φ.symm := funext fun e => by
      have := hψφ (φ.symm e)
      rw [Equiv.apply_symm_apply] at this
      exact this
    exact ⟨hc, hψ ▸ hψc, hp⟩

end IsoDeck

/-! ## A map of coverings is a covering, and onto (`thm:covering-homomorphism`) -/

section Morphism
variable {B : Type v} [TopSpace B] {E₁ : Type u} {E₂ : Type w} [TopSpace E₁] [TopSpace E₂]
  {p₁ : E₁ → B} {p₂ : E₂ → B}

/-- If `p` maps the sheet `S` homeomorphically onto `U` and `V ⊆ U`, then `p` maps
`S ∩ p⁻¹(V)` homeomorphically onto `V`: the part of the sheet over a smaller set is a sheet over
it. (Used for `thm:covering-homomorphism`, to shrink the evenly covered sets of two coverings to
one set `V`.) -/
theorem MapsHomeomorphically.restrict {E : Type u} {B : Type v} [TopSpace E] [TopSpace B]
    {p : E → B} {S : Set E} {U V : Set B} (h : MapsHomeomorphically p S U) (hV : V ⊆ U) :
    MapsHomeomorphically p (S ∩ p ⁻¹' V) V := by
  obtain ⟨hinj, himg, hiff⟩ := h
  refine ⟨hinj.mono inter_subset_left, ?_, fun W hW => ?_⟩
  · -- `p(S ∩ p⁻¹ V) = V`: every `v ∈ V ⊆ U = p(S)` is `p s` for an `s ∈ S`, and then `s ∈ p⁻¹ V`.
    ext v
    constructor
    · rintro ⟨s, ⟨-, hs⟩, rfl⟩
      exact hs
    · intro hv
      obtain ⟨s, hs, hsv⟩ : v ∈ p '' S := himg ▸ hV hv
      exact ⟨s, ⟨hs, show p s ∈ V by rw [hsv]; exact hv⟩, hsv⟩
  · -- For `W ⊆ V`, `S ∩ p⁻¹ V ∩ p⁻¹ W = S ∩ p⁻¹ W`, so the criterion for `U` gives that for `V`.
    have : S ∩ p ⁻¹' V ∩ p ⁻¹' W = S ∩ p ⁻¹' W := by
      ext s
      constructor
      · rintro ⟨⟨hs, -⟩, hw⟩
        exact ⟨hs, hw⟩
      · rintro ⟨hs, hw⟩
        exact ⟨⟨hs, hW hw⟩, hw⟩
    rw [this]
    exact hiff W (hW.trans hV)

/-- Let `φ` be a map of coverings from `p₁` to `p₂`, and `p₁`, `p₂` map the open sets `S`, `T₀`
homeomorphically onto the open `U₁`, `U₂`. Let `V ⊆ U₁ ∩ U₂` be such that two points of `V` are
joined by a path inside `V`, and let `e, s ∈ S` lie over `V`. If `φ(e) ∈ T₀`, then `φ(s) ∈ T₀`:
the part of a sheet of `p₁` over a path-connected `V` goes into a single sheet of `p₂`.
(`thm:covering-homomorphism`.)

The proof: join `p₁ e` to `p₁ s` by a path `η` in `V`. Its lift `σ` into `S` from `e` ends at
`s`, and its lift `τ` into `T₀` starts at `φ(e)`. Both `φ σ` and `τ` are lifts of `η` through
`p₂` from `φ(e)`, so they are equal (`IsCovering.lift_path_unique`), and `φ(s) = τ(1) ∈ T₀`. -/
theorem morphism_sheet_stays (hp₂ : IsCovering p₂) {φ : E₁ → E₂}
    (hφ : IsCoveringMorphism p₁ p₂ φ) {U₁ U₂ V : Set B} {S : Set E₁} {T₀ : Set E₂}
    (hS : MapsHomeomorphically p₁ S U₁) (hSo : IsOpen S)
    (hT : MapsHomeomorphically p₂ T₀ U₂) (hTo : IsOpen T₀) (hV₁ : V ⊆ U₁) (hV₂ : V ⊆ U₂)
    (hVpath : ∀ a ∈ V, ∀ b ∈ V, ∃ γ : Path a b, ∀ s, γ s ∈ V)
    {e s : E₁} (he : e ∈ S) (hs : s ∈ S) (heV : p₁ e ∈ V) (hsV : p₁ s ∈ V) (hφe : φ e ∈ T₀) :
    φ s ∈ T₀ := by
  -- A path `η` in `V` from `p₁ e` to `p₁ s`, and its lifts `σ` (into `S`) and `τ` (into `T₀`).
  obtain ⟨η, hη⟩ := hVpath _ heV _ hsV
  obtain ⟨σ, hσc, hσS, hσp⟩ := MapsHomeomorphically.exists_lift hS hSo (h := fun t : I => η t)
    η.continuous (fun t => hV₁ (hη t))
  obtain ⟨τ, hτc, hτT, hτp⟩ := MapsHomeomorphically.exists_lift hT hTo (h := fun t : I => η t)
    η.continuous (fun t => hV₂ (hη t))
  have hσ0 : σ 0 = e := hS.1 (hσS 0) he ((hσp 0).trans (by rw [η.source]))
  have hσ1 : σ 1 = s := hS.1 (hσS 1) hs ((hσp 1).trans (by rw [η.target]))
  have hτ0 : τ 0 = φ e :=
    hT.1 (hτT 0) hφe ((hτp 0).trans (by rw [η.source, hφ.2 e]))
  -- `φ ∘ σ` and `τ` are lifts of `η` through `p₂` from `φ(e)`: they are equal.
  have heq : (fun t => φ (σ t)) = τ :=
    hp₂.lift_path_unique (hφ.1.comp hσc) hτc
      (fun t => by rw [hφ.2, hσp t, hτp t]) (by simp only [hσ0, hτ0])
  have h1 : φ (σ 1) = τ 1 := congrFun heq 1
  rw [← hσ1, h1]
  exact hτT 1

/-- Let `S'` and `T` be sheets over `V` of `p₁` and `p₂` (open, mapped homeomorphically onto `V`),
`φ` a map of coverings from `p₁` to `p₂` and `φ(S') ⊆ T`. Then `φ` maps `S'` homeomorphically
onto `T`. (`thm:covering-homomorphism`.)

The proof: `φ` is one to one on `S'` because `p₁ = p₂ φ` is. It is onto `T`: for `t ∈ T`, the
point `s ∈ S'` over `p₂ t` has `φ(s) ∈ T` over `p₂ t`, so `φ(s) = t` (`p₂` is one to one on
`T`). It is continuous, and open, because a subset `W ⊆ T` is the set of points of `T` over
`p₁(S' ∩ φ⁻¹ W)`, which is open (`IsCovering.isOpenMap`). -/
theorem morphism_mapsHomeomorphically (hp₁ : IsCovering p₁) (hp₂ : IsCovering p₂)
    {φ : E₁ → E₂} (hφ : IsCoveringMorphism p₁ p₂ φ) {V : Set B} {S' : Set E₁} {T : Set E₂}
    (hS' : MapsHomeomorphically p₁ S' V) (hS'o : IsOpen S')
    (hT : MapsHomeomorphically p₂ T V) (hTo : IsOpen T) (hsub : φ '' S' ⊆ T) :
    MapsHomeomorphically φ S' T := by
  -- `φ(S') = T`: "onto" is the new half.
  have himg : φ '' S' = T := by
    refine Subset.antisymm hsub fun t ht => ?_
    have hpt : p₂ t ∈ V := hT.2.1 ▸ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hsp⟩ : p₂ t ∈ p₁ '' S' := hS'.2.1 ▸ hpt
    exact ⟨s, hs, hT.1 (hsub ⟨s, hs, rfl⟩) ht (by rw [hφ.2, hsp])⟩
  refine ⟨fun a ha b hb hab => hS'.1 ha hb ?_, himg, fun W hW => ?_⟩
  · -- one to one
    rw [← hφ.2 a, ← hφ.2 b, hab]
  · constructor
    · intro hWo
      exact hS'o.inter (hφ.1 W hWo)
    · intro hO
      -- `W` is the set of points of `T` lying over the open set `p₁(S' ∩ φ⁻¹ W)`.
      have hW' : W = T ∩ p₂ ⁻¹' (p₁ '' (S' ∩ φ ⁻¹' W)) := by
        ext w
        constructor
        · intro hw
          obtain ⟨s, hs, hsw⟩ : w ∈ φ '' S' := himg ▸ hW hw
          refine ⟨hW hw, s, ⟨hs, ?_⟩, ?_⟩
          · show φ s ∈ W
            rw [hsw]
            exact hw
          · rw [← hsw, hφ.2]
        · rintro ⟨hwT, s, ⟨hs, hsW⟩, hsp⟩
          have hφs : φ s = w := hT.1 (hsub ⟨s, hs, rfl⟩) hwT (by rw [hφ.2, hsp])
          rw [← hφs]
          exact hsW
      rw [hW']
      exact hTo.inter (hp₂.1 _ (hp₁.isOpenMap _ hO))

/-- A map of coverings `φ` from `p₁` to `p₂` over a locally path-connected `B` is itself a
covering. (`thm:covering-homomorphism`, the sentence after the theorem; no connectedness is
needed for this part.)

The book leaves it to the tutorial (`tut-11:core-2`); the proof: for `z ∈ Ẽ₂` take a path-connected
open `V ∋ p₂ z` inside evenly covered sets of both `p₁` and `p₂`, the sheet `T` of `p₂` over `V`
containing `z`, and the sheets `S'` of `p₁` over `V`. Each `S'` is path-connected, so `φ(S')`
lies in one sheet of `p₂` over `V` (`morphism_sheet_stays`); the `S'` that go into `T` are mapped
homeomorphically onto `T` (`morphism_mapsHomeomorphically`) and are all of `φ⁻¹(T)`. -/
theorem covering_morphism_isCovering_aux (hB : LocallyPathConnected B) (hp₁ : IsCovering p₁)
    (hp₂ : IsCovering p₂) {φ : E₁ → E₂} (hφ : IsCoveringMorphism p₁ p₂ φ) : IsCovering φ := by
  refine ⟨hφ.1, fun z => ?_⟩
  -- Evenly covered neighbourhoods `U₁`, `U₂` of `p₂ z`, and the sheet `T₀ ∋ z` over `U₂`.
  obtain ⟨U₁, hxU₁, hU₁o, 𝒮₁, hS₁o, hS₁d, hpre₁, hhom₁⟩ := hp₁.2 (p₂ z)
  obtain ⟨U₂, hxU₂, hU₂o, 𝒮₂, hS₂o, hS₂d, hpre₂, hhom₂⟩ := hp₂.2 (p₂ z)
  obtain ⟨T₀, hT₀𝒮, hzT₀⟩ : z ∈ ⋃₀ 𝒮₂ := hpre₂ ▸ hxU₂
  -- A path-connected open `V ∋ p₂ z` inside `U₁ ∩ U₂` (`B` is locally path-connected).
  obtain ⟨V, hVo, hxV, hVsub, hVpath⟩ := hB (p₂ z) (U₁ ∩ U₂) (hU₁o.inter hU₂o) ⟨hxU₁, hxU₂⟩
  have hV₁ : V ⊆ U₁ := fun v hv => (hVsub hv).1
  have hV₂ : V ⊆ U₂ := fun v hv => (hVsub hv).2
  have hT₀o : IsOpen T₀ := hS₂o T₀ hT₀𝒮
  have hTo : IsOpen (T₀ ∩ p₂ ⁻¹' V) := hT₀o.inter (hp₂.1 V hVo)
  have hT : MapsHomeomorphically p₂ (T₀ ∩ p₂ ⁻¹' V) V := (hhom₂ T₀ hT₀𝒮).restrict hV₂
  refine ⟨T₀ ∩ p₂ ⁻¹' V, ⟨hzT₀, hxV⟩, hTo, {S' | ∃ S ∈ 𝒮₁, S' = S ∩ p₁ ⁻¹' V ∧
    φ '' S' ⊆ T₀ ∩ p₂ ⁻¹' V}, ?_, ?_, ?_, ?_⟩
  · -- The sheets are open.
    rintro _ ⟨S, hS, rfl, -⟩
    exact (hS₁o S hS).inter (hp₁.1 V hVo)
  · -- Different sheets are disjoint, those of `p₁` being so.
    rintro _ ⟨S, hS, rfl, -⟩ _ ⟨S', hS', rfl, -⟩ hne
    have hSS' : S ≠ S' := fun h => hne (h ▸ rfl)
    exact (hS₁d S hS S' hS' hSS').mono inter_subset_left inter_subset_left
  · -- `φ⁻¹(T)` is the union of the sheets that `φ` takes into `T`.
    ext e
    constructor
    · rintro ⟨heT, heV⟩
      have hpe : p₁ e ∈ V := by
        have : p₂ (φ e) ∈ V := heV
        rwa [hφ.2] at this
      obtain ⟨S, hS, heS⟩ : e ∈ ⋃₀ 𝒮₁ := hpre₁ ▸ hV₁ hpe
      refine ⟨S ∩ p₁ ⁻¹' V, ⟨S, hS, rfl, ?_⟩, heS, hpe⟩
      rintro _ ⟨s, ⟨hsS, hsV⟩, rfl⟩
      refine ⟨morphism_sheet_stays hp₂ hφ (hhom₁ S hS) (hS₁o S hS) (hhom₂ T₀ hT₀𝒮) hT₀o hV₁ hV₂
        hVpath heS hsS hpe hsV heT, ?_⟩
      show p₂ (φ s) ∈ V
      rw [hφ.2]
      exact hsV
    · rintro ⟨_, ⟨S, hS, rfl, hsub⟩, he⟩
      exact hsub ⟨e, he, rfl⟩
  · -- Each such sheet is mapped homeomorphically onto `T`.
    rintro _ ⟨S, hS, rfl, hsub⟩
    exact morphism_mapsHomeomorphically hp₁ hp₂ hφ ((hhom₁ S hS).restrict hV₁)
      ((hS₁o S hS).inter (hp₁.1 V hVo)) hT hTo hsub

/-- The range of a covering map `φ : E₁ → E₂` is closed: a point `z` outside it has an evenly
covered open neighbourhood `T`, and `T` does not meet the range (a point of `T` in the range
would lie under a sheet, which is mapped onto all of `T`, so `z` would be in the range).
(`thm:covering-homomorphism`.) -/
theorem IsCovering.isOpen_compl_range {φ : E₁ → E₂} (hφ : IsCovering φ) :
    IsOpen (range φ)ᶜ := by
  apply isOpen_of_forall_nhd
  intro z hz
  obtain ⟨T, hzT, hTo, 𝒮, hSo, -, hpre, hhom⟩ := hφ.2 z
  refine ⟨T, hTo, hzT, ?_⟩
  rintro t htT ⟨e, rfl⟩
  obtain ⟨S, hS, heS⟩ : e ∈ ⋃₀ 𝒮 := hpre ▸ htT
  obtain ⟨-, himg, -⟩ := hhom S hS
  obtain ⟨s, -, hsz⟩ : z ∈ φ '' S := himg ▸ hzT
  exact hz ⟨s, hsz⟩

/-- **`thm:covering-homomorphism`**, the sentence after the theorem: a morphism of coverings
`φ : Ẽ₁ → Ẽ₂` of `X`, with `Ẽ₁` non-empty, `Ẽ₂` connected and `X` locally path-connected, is itself
a covering, and onto.

The proof: `φ` is a covering by `covering_morphism_isCovering_aux`, so open
(`IsCovering.isOpenMap`) and with closed range (`IsCovering.isOpen_compl_range`); its range is
non-empty because `Ẽ₁` is, and `Ẽ₂` is connected, so the range is all of `Ẽ₂`. (Without the
hypotheses it need not be onto: `X ↪ X ⊔ X`.) -/
theorem covering_morphism_isCovering (hB : LocallyPathConnected B) (hp₁ : IsCovering p₁)
    (hp₂ : IsCovering p₂) (hE₁ : Nonempty E₁) (hE₂ : Connected E₂) {φ : E₁ → E₂}
    (hφ : IsCoveringMorphism p₁ p₂ φ) : IsCovering φ ∧ Function.Surjective φ := by
  have hcov := covering_morphism_isCovering_aux hB hp₁ hp₂ hφ
  refine ⟨hcov, ?_⟩
  have hopen : IsOpen (range φ) := by
    rw [← image_univ]
    exact hcov.isOpenMap _ isOpen_univ
  rcases hE₂ (range φ) (range φ)ᶜ hopen hcov.isOpen_compl_range (union_compl_self _)
      disjoint_compl_right with h | h
  · obtain ⟨e⟩ := hE₁
    exact absurd h (Set.Nonempty.ne_empty ⟨φ e, e, rfl⟩)
  · rw [compl_empty_iff] at h
    exact Set.range_eq_univ.mp h

end Morphism

/-! ## The theorem with isomorphisms, and unpointed isomorphism (`thm:covering-homomorphism`) -/

section Conjugate
variable {B : Type v} [TopSpace B] {E₁ : Type u} {E₂ : Type w} [TopSpace E₁] [TopSpace E₂]
  {p₁ : E₁ → B} {p₂ : E₂ → B}

/-- **`thm:covering-homomorphism`**: let `X` be locally path-connected,
`p_i : (Ẽ_i, e_i) → (X, x)` coverings, `H_i = p_{i*} π₁(Ẽ_i, e_i)`, with `Ẽ₁` path-connected.
There is a morphism of coverings `φ : Ẽ₁ → Ẽ₂` with `φ(e₁) = e₂` if and only if `H₁ ⊆ H₂`, and
then it is unique. If `Ẽ₂` is path-connected too, it is an isomorphism (`IsCoveringIsomorphism`,
`def:covering-morphism`) if and only if `H₁ = H₂`.

This is `Week12Coverings.covering_homomorphism` with the isomorphism written by the definition
`IsCoveringIsomorphism` instead of inline, and so the book's statement whole. The sentences after
the theorem are `covering_morphism_isCovering` (a morphism of coverings is a covering, and onto)
and `isomorphic_iff_conjugate` (isomorphic as unpointed coverings iff the subgroups are
conjugate). The book's proof is that of `covering_homomorphism`. -/
theorem covering_homomorphism_iso (hB : LocallyPathConnected B) (hp₁ : IsCovering p₁)
    (hp₂ : IsCovering p₂) (hE₁ : PathConnected E₁) {x : B} {e₁ : E₁} {e₂ : E₂}
    (h₁ : p₁ e₁ = x) (h₂ : p₂ e₂ = x) :
    ((∃ φ : E₁ → E₂, IsCoveringMorphism p₁ p₂ φ ∧ φ e₁ = e₂) ↔
      (induced p₁ hp₁.1 h₁).range ≤ (induced p₂ hp₂.1 h₂).range) ∧
    (∀ φ φ' : E₁ → E₂, IsCoveringMorphism p₁ p₂ φ → IsCoveringMorphism p₁ p₂ φ' →
      φ e₁ = e₂ → φ' e₁ = e₂ → φ = φ') ∧
    (PathConnected E₂ → ∀ φ : E₁ → E₂, IsCoveringMorphism p₁ p₂ φ → φ e₁ = e₂ →
      (IsCoveringIsomorphism p₁ p₂ φ ↔
        (induced p₁ hp₁.1 h₁).range = (induced p₂ hp₂.1 h₂).range)) := by
  obtain ⟨hex, huniq, hiso⟩ := covering_homomorphism hB hp₁ hp₂ hE₁ h₁ h₂
  refine ⟨hex, huniq, fun hE₂ φ hφ hφe => ?_⟩
  rw [← hiso hE₂ φ hφ hφe]
  exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩

/-- **`thm:covering-homomorphism`**, the paragraph after the theorem: two path-connected coverings
`p_i : Ẽ_i → X` of a locally path-connected `X`, with points `e_i` over `x`, are isomorphic as
*unpointed* coverings (there is an isomorphism `Ẽ₁ → Ẽ₂`, taking `e₁` to some point) exactly when
their subgroups `H_i = p_{i*} π₁(Ẽ_i, e_i)` are conjugate: `H₁ = c⁻¹ H₂ c` for some
`c ∈ π₁(X, x)`, that is, `a ∈ H₁` iff `c a c⁻¹ ∈ H₂`.

The book's argument: changing `e₂` within the fibre replaces `H₂` by a conjugate, and every
conjugate arises, as the subgroup of `e₂ · c` (`stabiliser_conj`, `transport_surjective`). So an
isomorphism `φ` is an isomorphism of pointed coverings `(Ẽ₁, e₁) → (Ẽ₂, φ(e₁))`, whence
`H₁ = H(φ(e₁)) = c⁻¹ H₂ c` if `φ(e₁) = e₂ · c`; and conversely, if `H₁ = c⁻¹ H₂ c`, that is the
subgroup of `e₂ · c`, `thm:covering-homomorphism` gives an isomorphism
`(Ẽ₁, e₁) → (Ẽ₂, e₂ · c)`. -/
theorem isomorphic_iff_conjugate (hB : LocallyPathConnected B) (hp₁ : IsCovering p₁)
    (hp₂ : IsCovering p₂) (hE₁ : PathConnected E₁) (hE₂ : PathConnected E₂) {x : B}
    (e₁ : Fibre hp₁ x) (e₂ : Fibre hp₂ x) :
    (∃ φ : E₁ → E₂, IsCoveringIsomorphism p₁ p₂ φ) ↔
      ∃ c : pi1 x, ∀ a : pi1 x, a ∈ (induced p₁ hp₁.1 e₁.2).range ↔
        c * a * c⁻¹ ∈ (induced p₂ hp₂.1 e₂.2).range := by
  constructor
  · -- An isomorphism `φ` is a pointed isomorphism to `e₂' = φ(e₁)`, a point of the fibre over `x`,
    -- so `H₁` is the subgroup of `e₂'`; and `e₂' = e₂ · c` for some `c` (transitivity).
    rintro ⟨φ, hφ⟩
    let e₂' : Fibre hp₂ x := ⟨φ e₁.1, (hφ.1.2 e₁.1).trans e₁.2⟩
    have hH := ((covering_homomorphism hB hp₁ hp₂ hE₁ e₁.2 e₂'.2).2.2 hE₂ φ hφ.1 rfl).mp hφ.2
    obtain ⟨c, hc⟩ := transport_surjective hp₂ hE₂ e₂ e₂'
    refine ⟨c, fun a => ?_⟩
    rw [hH, stabiliser_conj hp₂ e₂ e₂' c hc a]
  · -- If `H₁ = c⁻¹ H₂ c`, the subgroup of `e₂ · c`, there is a pointed isomorphism to `e₂ · c`.
    rintro ⟨c, hc⟩
    let e₂' : Fibre hp₂ x := transport hp₂ c e₂
    have hH : (induced p₁ hp₁.1 e₁.2).range = (induced p₂ hp₂.1 e₂'.2).range := by
      ext a
      rw [hc a, stabiliser_conj hp₂ e₂ e₂' c rfl a]
    have hcov := covering_homomorphism hB hp₁ hp₂ hE₁ e₁.2 e₂'.2
    obtain ⟨φ, hφ, hφe⟩ := hcov.1.mpr hH.le
    exact ⟨φ, hφ, (hcov.2.2 hE₂ φ hφ hφe).mpr hH⟩

end Conjugate

/-! ## The universal cover as an initial covering (`cor:universal`) -/

section Universal
variable {B : Type v} [TopSpace B] {E₁ : Type u} {E₂ : Type w} {E₃ : Type*} [TopSpace E₁]
  [TopSpace E₂] [TopSpace E₃] {p₂ : E₂ → B}

/-- **`cor:universal`**: let `X` be path-connected and locally path-connected, and `(U, u)` a
universal cover of `X`, with `u` over `x`. For every covering `(Ẽ, e)` of `(X, x)` there is a
unique morphism `U → Ẽ` taking `u` to `e`: `(U, u)` is an initial object among pointed coverings
of `(X, x)`. When `Ẽ` is connected, this morphism is itself a covering, and onto. So a universal
cover of `X`, if it exists, is unique up to isomorphism (`IsCoveringIsomorphism`), and up to a
unique one once base points over `x` are fixed.

The three parts are `Week12Coverings.universal_cover_initial`, `covering_morphism_isCovering` (the
subgroup of `(U, u)` is trivial, so `thm:covering-homomorphism` applies, `U` being non-empty) and
`Week12Coverings.universal_cover_unique`, whose inverse morphisms are packed as
`IsCoveringIsomorphism`. `X` is path-connected because `IsUniversalCover` says so. The existence
of a universal cover is `thm:universal-cover-exists`, not asserted here. -/
theorem universal_cover_book (hB : LocallyPathConnected B) {q : E₁ → B}
    (hq : IsUniversalCover q) {u : E₁} {x : B} (hu : q u = x) :
    (IsCovering p₂ → ∀ {e : E₂}, p₂ e = x →
      (∃! φ : E₁ → E₂, IsCoveringMorphism q p₂ φ ∧ φ u = e) ∧
      (Connected E₂ → ∀ φ : E₁ → E₂, IsCoveringMorphism q p₂ φ →
        IsCovering φ ∧ Function.Surjective φ)) ∧
    (∀ {q' : E₃ → B}, IsUniversalCover q' →
      (∃ u' : E₃, q' u' = x) ∧ ∀ u' : E₃, q' u' = x →
        ∃ φ : E₁ → E₃, (IsCoveringIsomorphism q q' φ ∧ φ u = u') ∧
          ∀ φ' : E₁ → E₃, IsCoveringMorphism q q' φ' → φ' u = u' → φ' = φ) := by
  refine ⟨fun hp e he => ⟨universal_cover_initial hB hq hu hp he, fun hE₂ φ hφ => ?_⟩,
    fun {q'} hq' => ?_⟩
  · exact covering_morphism_isCovering hB hq.1 hp hq.2.1.1.1 hE₂ hφ
  · obtain ⟨hex, hall⟩ := universal_cover_unique hB hq hq' hu
    refine ⟨hex, fun u' hu' => ?_⟩
    obtain ⟨φ, ⟨hφ, hφu, ψ, hψ, hψφ, hφψ⟩, huniq⟩ := hall u' hu'
    exact ⟨φ, ⟨⟨hφ, ψ, hψ, hψφ, hφψ⟩, hφu⟩, huniq⟩

end Universal

/-! ## Normal coverings and the deck group (`def:normal-covering`, `thm:deck-group`) -/

section Normal
variable {E : Type u} {B : Type v} [TopSpace E] [TopSpace B] {p : E → B}

/-- **`def:normal-covering`**: `p : Ẽ → X` is *normal* (Galois, regular) if `Aut(p)` acts
transitively on each fibre: for any two points `e, e'` of `Ẽ` over the same point of `X` there is
a deck transformation `φ` with `φ(e) = e'`. (`deckGroup p`, `def:deck`.) Defined for any map `p`;
the book defines it for a covering. -/
def IsNormalCovering (p : E → B) : Prop :=
  ∀ e e' : E, p e = p e' → ∃ φ : deckGroup p, φ.1 e = e'

variable (hp : IsCovering p)

/-- `thm:deck-group`: a deck transformation `φ` carrying `e` to `e'` (points of the fibre over
`x`) does not change the subgroup: `p_* π₁(Ẽ, e') = p_* π₁(Ẽ, e)`. (The "only if" half of the
second sentence of `prop:deck-free`, there proved with `range_le_of_lift`.) The subgroup of a
point of the fibre is its stabiliser (`transport_eq_self_iff`), and `φ` commutes with the action
of `π₁(X, x)` on the fibre (`deckRestrict_smul`, which is `map_transport`, the naturality of the
fibre functor). -/
theorem deck_range_eq {x : B} (φ : deckGroup p) (e e' : Fibre hp x) (h : φ.1 e.1 = e'.1) :
    (induced p hp.1 e'.2).range = (induced p hp.1 e.2).range := by
  have h1 : e' = deckRestrict hp x φ e := (Fibre.ext h).symm
  subst h1
  -- `g` fixes `φ(e)` iff `g` fixes `e`: `φ(e · g) = φ(e) · g`, and `φ` is one to one.
  ext g
  rw [← transport_eq_self_iff hp (deckRestrict hp x φ e) g, ← transport_eq_self_iff hp e g]
  have hs : deckRestrict hp x φ (transport hp g e) = transport hp g (deckRestrict hp x φ e) :=
    deckRestrict_smul hp x φ (MulOpposite.op g) e
  rw [← hs]
  exact (deckRestrict hp x φ).injective.eq_iff

/-- `thm:deck-group`: if `p_* π₁(Ẽ, e) = p_* π₁(Ẽ, e')` for points `e, e'` of one fibre of a
covering of a locally path-connected space with `Ẽ` path-connected, some deck transformation
carries `e` to `e'`. (The "if" half of the second sentence of `prop:deck-free`, there proved in
the same way.) The book's proof: `thm:covering-homomorphism` applied to `p` and `p` gives a
morphism `φ` of pointed coverings `(Ẽ, e) → (Ẽ, e')`, and an isomorphism, because the subgroups
are equal; an isomorphism of `p` with itself is a deck transformation. -/
theorem exists_deck_of_range_eq (hB : LocallyPathConnected B) (hE : PathConnected E) {x : B}
    (e e' : Fibre hp x) (h : (induced p hp.1 e.2).range = (induced p hp.1 e'.2).range) :
    ∃ φ : deckGroup p, φ.1 e.1 = e'.1 := by
  have hcov := covering_homomorphism hB hp hp hE e.2 e'.2
  -- A morphism `φ` with `φ(e) = e'` (as `H ⊆ H'`), and an inverse morphism `ψ` (as `H = H'`).
  obtain ⟨φ, hφ, hφe⟩ := hcov.1.mpr h.le
  obtain ⟨ψ, hψ, hψφ, hφψ⟩ := (hcov.2.2 hE φ hφ hφe).mpr h
  -- Together they are a permutation of `E`, in the deck group.
  let Φ : Equiv.Perm E := ⟨φ, ψ, hψφ, hφψ⟩
  exact ⟨⟨Φ, hφ.1, hψ.1, hφ.2⟩, hφe⟩

/-- If `H = p_* π₁(Ẽ, e)` is a normal subgroup (`Ẽ` path-connected), then every point of the fibre
over `x` has the same subgroup `H`: the points are `e · a`, with subgroup `a⁻¹ H a = H`
(`stabiliser_conj`, `transport_surjective`). (`thm:deck-group`.) -/
theorem range_eq_of_normal (hE : PathConnected E) {x : B} (e : Fibre hp x)
    (hN : (induced p hp.1 e.2).range.Normal) (u : Fibre hp x) :
    (induced p hp.1 u.2).range = (induced p hp.1 e.2).range := by
  -- `u = e · a` for some `a` (transitivity), and the subgroup of `e · a` is `a⁻¹ H a`.
  obtain ⟨a, ha⟩ := transport_surjective hp hE e u
  ext g
  rw [stabiliser_conj hp e u a ha g]
  -- `g ∈ a⁻¹ H a`, that is `a g a⁻¹ ∈ H`, iff `g ∈ H`, because `H` is normal.
  constructor
  · intro h
    have := hN.conj_mem _ h a⁻¹
    simpa [mul_assoc] using this
  · intro h
    exact hN.conj_mem g h a

/-- `p` is a normal covering if and only if `H = p_* π₁(Ẽ, e)` is a normal subgroup of
`π₁(X, x)`, for a covering of a locally path-connected space `X` with `Ẽ` path-connected.
(`thm:deck-group`, the sentence "in particular `p` is normal if and only if `H` is normal".)

The book's proof, "(⇒)": a deck transformation carries `e` to `e · g`, so `H = g⁻¹ H g`
(`deck_range_eq`, `stabiliser_conj`). "(⇐)": if `H` is normal, `N(H)` is all of `π₁(X, x)`, and
the points of the fibre over `x` all have the subgroup `H` (`range_eq_of_normal`), so a deck
transformation carries any one to any other (`exists_deck_of_range_eq`): transitivity over `x`.
It holds on every fibre because a deck transformation carries the lifts of a path to lifts of the
same path: given `e₁, e₂` over `y`, transport both along the image of a path in `Ẽ` from `e₁` to
`e`, take a deck transformation between the results, and transport back (`map_transport`). -/
theorem isNormalCovering_iff (hB : LocallyPathConnected B) (hE : PathConnected E) {x : B}
    (e : Fibre hp x) : IsNormalCovering p ↔ (induced p hp.1 e.2).range.Normal := by
  constructor
  · -- (⇒) A deck transformation `φ` with `φ(e) = e · g` shows `g⁻¹ H g = H`.
    intro hN
    refine ⟨fun n hn g => ?_⟩
    let e' : Fibre hp x := transport hp g e
    obtain ⟨φ, hφ⟩ := hN e.1 e'.1 (e.2.trans e'.2.symm)
    have hr := deck_range_eq hp φ e e' hφ
    have hn' : n ∈ (induced p hp.1 e'.2).range := by
      rw [hr]
      exact hn
    exact (stabiliser_conj hp e e' g rfl n).mp hn'
  · -- (⇐) First over `x`, then over every point `y = p e₁` by transport along a path to `x`.
    intro hN e₁ e₂ h12
    obtain ⟨γ⟩ := hE.2 e₁ e.1
    let c : PathClass (p e₁) x := ⟦γ.map hp.1 rfl e.2⟧
    let f₁ : Fibre hp (p e₁) := ⟨e₁, rfl⟩
    let f₂ : Fibre hp (p e₁) := ⟨e₂, h12.symm⟩
    obtain ⟨φ, hφ⟩ := exists_deck_of_range_eq hp hB hE (transport hp c f₁) (transport hp c f₂)
      ((range_eq_of_normal hp hE e hN _).trans (range_eq_of_normal hp hE e hN _).symm)
    refine ⟨φ, ?_⟩
    -- `φ` commutes with transport along `c`, and transport along `c` is one to one.
    have hnat := map_transport hp hp (deckCont φ) (deckOver φ) c f₁
    have hinj : ∀ a b : Fibre hp (p e₁), transport hp c a = transport hp c b → a = b := by
      intro a b h
      have := congrArg (transport hp (PathClass.inv c)) h
      rwa [transport_inv_transport, transport_inv_transport] at this
    have := hinj (fibreMap hp hp φ.1 (deckOver φ) f₁) f₂ (by rw [← hnat]; exact Fibre.ext hφ)
    exact congrArg Fibre.val this

/-- `Aut(p) ≅ π₁(X, x)/H` when `H = p_* π₁(Ẽ, e)` is normal, for a covering of a locally
path-connected space with `Ẽ` path-connected. (`thm:deck-group`, "and then
`Aut(p) ≅ π₁(X, x)/H`".) By `Week12Coverings.deck_group`, `Aut(p) ≅ N(H)/H`, and `N(H)` is
everything when `H` is normal, so `N(H)/H = π₁(X, x)/H`: the map `N(H) → π₁(X, x)/H`, `n ↦ nH`,
is onto with kernel `H`. -/
theorem deck_group_of_normal (hB : LocallyPathConnected B) (hE : PathConnected E) {x : B}
    (e : Fibre hp x) [(induced p hp.1 e.2).range.Normal] :
    Nonempty (deckGroup p ≃* (pi1 x ⧸ (induced p hp.1 e.2).range)) := by
  obtain ⟨iso⟩ := deck_group hp hB hE e
  set H := (induced p hp.1 e.2).range with hH
  set N := Subgroup.normalizer (H : Set (pi1 x)) with hNdef
  have hNtop : N = ⊤ := Subgroup.normalizer_eq_top_iff.mpr inferInstance
  -- `n ↦ nH` from `N(H)` to `π₁(X, x)/H`: onto because `N(H)` is everything, kernel `H`.
  let f : N →* pi1 x ⧸ H := (QuotientGroup.mk' H).comp N.subtype
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨⟨g, by rw [hNtop]; exact Subgroup.mem_top g⟩, rfl⟩
  have hker : H.subgroupOf N = f.ker := by
    ext n
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact (QuotientGroup.eq_one_iff (n : pi1 x)).symm
  exact ⟨iso.trans ((QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj))⟩

/-- For a universal cover `p` of a locally path-connected `X`, `Aut(p) ≅ π₁(X, x)`, for a point
`e` over `x`. (`thm:deck-group`, the last sentence.) The universal cover has `H = p_* π₁(Ẽ, e) = 1`
because `Ẽ` is simply connected, and `deck_group_trivial` applies. -/
theorem deck_group_universal (hB : LocallyPathConnected B) (hq : IsUniversalCover p) {x : B}
    (e : Fibre hq.1 x) : Nonempty (deckGroup p ≃* pi1 x) :=
  deck_group_trivial hq.1 hB hq.2.1.1 e (fun a ha => by
    obtain ⟨g, rfl⟩ := ha
    rw [hq.2.1.2 e.1 g, map_one])

/-- For a universal cover `p` of a locally path-connected `X`, `Aut(p) ≅ π₁(X, x)` for every
`x ∈ X`: there is a point `e` over `x`, by lifting a path in `X` from the image of a point of `Ẽ`
(as in `universal_cover_unique`). (`thm:deck-group`, the last sentence.) -/
theorem deck_group_universal_all (hB : LocallyPathConnected B) (hq : IsUniversalCover p)
    (x : B) : Nonempty (deckGroup p ≃* pi1 x) := by
  obtain ⟨u⟩ := hq.2.1.1.1
  obtain ⟨γ⟩ := hq.2.2.2 (p u) x
  obtain ⟨g, -, hpg, -⟩ := hq.1.exists_lift_path γ.continuous u γ.source.symm
  exact deck_group_universal hB hq ⟨g 1, (hpg 1).trans γ.target⟩

/-- **`thm:deck-group`**: let `p : (Ẽ, e) → (X, x)` be a covering of a locally path-connected
space, with `Ẽ` path-connected, `H = p_* π₁(Ẽ, e)` and `N(H)` its normaliser in `π₁(X, x)`. Then
`Aut(p) ≅ N(H)/H`. In particular `p` is normal if and only if `H` is normal, and then
`Aut(p) ≅ π₁(X, x)/H`. For the universal cover, `Aut(p) ≅ π₁(X, x)`.

The four clauses are `Week12Coverings.deck_group`, `isNormalCovering_iff`,
`deck_group_of_normal` (with `H` normal as an instance argument: the quotient group
`π₁(X, x)/H` exists only then) and `deck_group_universal`. The route is that of
`Week12Coverings.deck_group`, not the book's through the full faithfulness of the fibre functor
(`thm:fibre-functor-ff`): see the header. -/
theorem deck_group_book (hB : LocallyPathConnected B) (hE : PathConnected E) {x : B}
    (e : Fibre hp x) :
    Nonempty (deckGroup p ≃*
      (Subgroup.normalizer ((induced p hp.1 e.2).range : Set (pi1 x)) ⧸
        (induced p hp.1 e.2).range.subgroupOf
          (Subgroup.normalizer ((induced p hp.1 e.2).range : Set (pi1 x))))) ∧
    (IsNormalCovering p ↔ (induced p hp.1 e.2).range.Normal) ∧
    (∀ [(induced p hp.1 e.2).range.Normal],
      Nonempty (deckGroup p ≃* (pi1 x ⧸ (induced p hp.1 e.2).range))) ∧
    (IsUniversalCover p → Nonempty (deckGroup p ≃* pi1 x)) :=
  ⟨deck_group hp hB hE e, isNormalCovering_iff hp hB hE e,
    fun {_} => deck_group_of_normal hp hB hE e, fun hq => deck_group_universal hB hq e⟩

end Normal

end

end Course

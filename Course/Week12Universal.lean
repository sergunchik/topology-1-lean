/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 12: a universal cover exists

This file proves `thm:universal-cover-exists`: a path-connected, locally path-connected and
semilocally simply connected space `X` has a universal cover, a covering `p : E → X` with `E`
simply connected. Following the book, the points of `E` are the classes `[γ]` of paths starting at
a base point `x₀`, `p[γ]` is the end of `γ`, and the basic open set `U_[γ]` consists of the classes
`[γ · η]`, `η` a path in a *small* open set `U` (path-connected, every loop in `U` null-homotopic in
`X`). Small sets form a base of `X` because `X` is semilocally simply connected and locally
path-connected; two paths in a small set with the same ends are path homotopic, so `p` maps
`U_[γ]` bijectively onto `U`. These sets are the base of a topology on `E` (Step 3 of the proof of
`thm:functor-covering`), `p` maps each `U_[γ]` homeomorphically onto `U`, and `U` is evenly covered
(Step 4). Last, the path `t ↦ [γ|[0,t]]` is the lift of `γ` from `[c_{x₀}]` (Step 5), so `E` is
path-connected, and the lift of a loop at `x₀` ends at the class of the loop; with the injectivity
of `p_*` this gives `π₁(E) = 1`.

Departures from the book:
* The book proves `thm:functor-covering` for every functor `F : Π₁(X) → Set` and applies it to
  `F = Π₁(X)(x₀, -)`. Here the construction is done for this `F` directly (its points are `[γ]`,
  with no pairs `(y, s)`), so `thm:functor-covering` as a statement is not proved in this file.
* The book gets the path-connectedness and simple connectedness of `E` from the monodromy action on
  `p⁻¹(x₀) ≅ π₁(X, x₀)` (`thm:monodromy-action`, `exr-11-transitive`,
  `prop:lifting-correspondence`).
  Here both come from Step 5 itself, the explicit lift `t ↦ [γ|[0,t]]`: it is a path in `E` from
  `[c_{x₀}]` to `[γ]`, so `E` is path-connected, and for a loop `γ` it ends at `[γ]`, which is
  `[c_{x₀}]` if `γ` lifts to a loop; `p_*` is injective (`induced_injective`).
* "`γ|[0,t]`, reparametrised" is `γ ∘ (the straight path in I from 0 to t)`, week 7's `I.seg`;
  that `γ|[0,t] ≃ γ|[0,t₀] · γ|[t₀,t]` follows because any two paths in the convex set `I` with
  the same ends are homotopic by a straight line (week 7's `I.paths_homotopic`, Analysis I).
* The continuity of `t ↦ [γ|[0,t]]` uses a ball in `I` (Analysis I, through `isOpen_I_iff`).
* The topology on `E` is an instance that needs the two hypotheses on `X`; they are carried as
  `Fact`s (a `Fact P` is a hypothesis `P` that Lean finds by itself).

New to Lean? Read `Course/README.md` first.
-/
import Course.Week11Monodromy
import Course.Week07Spheres
import Course.Week12Slsc

universe u

namespace Course

open Set

noncomputable section

/-! ## Small open sets -/

section Small
variable {X : Type u} [TopSpace X]

/-- A *small open set* of the book (the paragraph before `thm:functor-covering`): `U` is open,
path-connected (any two points of `U` are joined by a path inside `U`) and every loop in `U`
is null-homotopic in `X` (path homotopic to the constant loop). -/
def IsSmall (U : Set X) : Prop :=
  IsOpen U ∧ (∀ a ∈ U, ∀ b ∈ U, ∃ γ : Path a b, ∀ s, γ s ∈ U) ∧
    ∀ (y : X) (γ : Path y y), (∀ s, γ s ∈ U) → Nonempty (PathHomotopy γ (Path.refl y))

/-- If `η` and `θ` are paths in `U` (with `η` ending where `θ` starts), so is `η · θ`: each
point `(η · θ)(s)` is `η(2s)` or `θ(2s - 1)`. -/
theorem Path.trans_mem {U : Set X} {x y z : X} {η : Path x y} {θ : Path y z}
    (hη : ∀ s, η s ∈ U) (hθ : ∀ s, θ s ∈ U) : ∀ s, (η.trans θ) s ∈ U := by
  intro s
  rw [Path.trans_apply]
  split_ifs
  · exact hη _
  · exact hθ _

/-- If `η` is a path in `U`, so is its reverse `η̄`: `η̄(s) = η(1 - s)`. -/
theorem Path.symm_mem {U : Set X} {x y : X} {η : Path x y} (hη : ∀ s, η s ∈ U) :
    ∀ s, η.symm s ∈ U := fun _ => hη _

/-- If `[f][g]⁻¹ = 1` then `[f] = [g]`, for classes of paths from `x` to `y`: a group
computation with thm:groupoid-laws: `[f] = [f]([g]⁻¹[g]) = ([f][g]⁻¹)[g] = [g]`. -/
theorem PathClass.eq_of_comp_inv {x y : X} {a b : PathClass x y}
    (h : PathClass.comp a (PathClass.inv b) = PathClass.refl x) : a = b := by
  calc a = PathClass.comp a (PathClass.refl y) := (PathClass.comp_id a).symm
    _ = PathClass.comp a (PathClass.comp (PathClass.inv b) b) := by rw [PathClass.inv_comp]
    _ = PathClass.comp (PathClass.comp a (PathClass.inv b)) b := (PathClass.comp_assoc _ _ _).symm
    _ = b := by rw [h, PathClass.id_comp]

/-- Two paths in a small set `U` with the same ends are path homotopic in `X` (the paragraph before
`thm:functor-covering`): `η · η̄'` is a loop in `U`, null-homotopic, so `[η][η']⁻¹ = 1`. -/
theorem IsSmall.class_eq {U : Set X} (hU : IsSmall U) {a b : X} (η η' : Path a b)
    (hη : ∀ s, η s ∈ U) (hη' : ∀ s, η' s ∈ U) :
    (⟦η⟧ : PathClass a b) = ⟦η'⟧ := by
  -- The loop `η · η̄'` at `a` lies in `U`, so it is null-homotopic.
  obtain ⟨F⟩ := hU.2.2 a (η.trans η'.symm) (Path.trans_mem hη (Path.symm_mem hη'))
  apply PathClass.eq_of_comp_inv
  exact Quotient.sound ⟨F⟩

/-- Small sets form a base of the topology (the paragraph before `thm:functor-covering`): if `X`
is locally path-connected and semilocally simply connected, every open `W ∋ y` contains a small
open `U ∋ y`. Take the neighbourhood `V` of `y` of def:slsc; `V ∩ W` is open, and local
path-connectedness gives a path-connected open `U ∋ y` inside it. A loop in `U` is a loop in `V`,
so it is null-homotopic. -/
theorem exists_small (hl : LocallyPathConnected X) (hs : SemilocallySimplyConnected X)
    {W : Set X} (hW : IsOpen W) {y : X} (hy : y ∈ W) :
    ∃ U : Set X, IsSmall U ∧ y ∈ U ∧ U ⊆ W := by
  obtain ⟨V, hVo, hyV, hVloop⟩ := hs y
  obtain ⟨U, hUo, hyU, hUsub, hUpath⟩ := hl y (V ∩ W) (hVo.inter hW) ⟨hyV, hy⟩
  refine ⟨U, ⟨hUo, hUpath, fun z γ hγ => hVloop z γ fun s => (hUsub (hγ s)).1⟩, hyU,
    fun z hz => (hUsub hz).2⟩

end Small

/-! ## The points of the universal cover and the sets `U_[γ]` -/

section Points
variable {X : Type u} [TopSpace X]

/-- The points of the universal cover of `X` based at `x₀`: a point `y` of `X` with a class `[γ]` of
paths from `x₀` to `y`. These are the "classes of paths starting at `x₀`", the end `y` being
carried with the class. -/
structure UnivCover (x₀ : X) : Type u where
  /-- The end `y` of the paths of the class; `p[γ] = y`. -/
  pt : X
  /-- The class of paths from `x₀` to `y`. -/
  cls : PathClass x₀ pt

variable {x₀ : X}

/-- Two classes `[f]`, `[g]` of paths from `x₀` with the same values give the same point of
`UnivCover x₀`, although their ends `y`, `z` are only propositionally equal:
`y = f(1) = g(1) = z`. -/
theorem UnivCover.mk_eq_of_fun {y z : X} (f : Path x₀ y) (g : Path x₀ z) (h : ∀ s, f s = g s) :
    (⟨y, ⟦f⟧⟩ : UnivCover x₀) = ⟨z, ⟦g⟧⟩ := by
  -- The ends agree: `y = f(1) = g(1) = z`; then `f = g`.
  have hyz : y = z := by rw [← f.target, ← g.target, h 1]
  subst hyz
  rw [Path.ext h]

/-- The basic open set `U_e` of the book, at `e = [γ]` (a path class from `x₀` to `y ∈ U`): the
classes `[γ · η]`, `η` a path in `U` starting at `y`. (A point `e'` is in it if some path `η` in `U`
from `e.pt` to `e'.pt` has `e'.cls = [γ][η]`.) -/
def sheet (U : Set X) (e : UnivCover x₀) : Set (UnivCover x₀) :=
  {e' | ∃ η : Path e.pt e'.pt, (∀ s, η s ∈ U) ∧ e'.cls = PathClass.comp e.cls ⟦η⟧}

/-- A point of `U_e` lies over `U`: the path `η` is in `U`, and ends at `e'.pt`. -/
theorem pt_mem_of_mem_sheet {U : Set X} {e e' : UnivCover x₀} (h : e' ∈ sheet U e) :
    e'.pt ∈ U := by
  obtain ⟨η, hη, -⟩ := h
  simpa using hη 1

/-- `e ∈ U_e` if `e` lies over `U`: take the constant path, `[γ][c] = [γ]`. -/
theorem mem_sheet_self {U : Set X} {e : UnivCover x₀} (he : e.pt ∈ U) : e ∈ sheet U e :=
  ⟨Path.refl e.pt, fun _ => he, (PathClass.comp_id e.cls).symm⟩

/-- A smaller `U` gives a smaller `U_e`. -/
theorem sheet_mono {U V : Set X} (hUV : U ⊆ V) (e : UnivCover x₀) : sheet U e ⊆ sheet V e :=
  fun _ ⟨η, hη, h⟩ => ⟨η, fun s => hUV (hη s), h⟩

/-- Step 2 of the proof of `thm:functor-covering`: if `e' ∈ U_e`, then `U_{e'} = U_e`.
If `e' = [γ · η]` and `θ` is a path in `U` from the end of `η`, then `[γ · η][θ] = [γ · (η · θ)]`;
conversely, for `ζ` in `U` from the start of `η`, `[γ][ζ] = [γ · η]` followed by the path
`η̄ · ζ` in `U`, as `[η][η̄] = 1`. (Smallness of `U` is not used.) -/
theorem sheet_eq_of_mem {U : Set X} {e e' : UnivCover x₀} (h : e' ∈ sheet U e) :
    sheet U e' = sheet U e := by
  obtain ⟨η, hη, hcls⟩ := h
  ext e''
  constructor
  · -- A path `θ` in `U` from `e'` to `e''` extends the path `η`: `η · θ`.
    rintro ⟨θ, hθ, hcls''⟩
    refine ⟨η.trans θ, Path.trans_mem hη hθ, ?_⟩
    rw [hcls'', hcls, PathClass.comp_assoc]
    rfl
  · -- A path `ζ` in `U` from `e` to `e''` is `η` followed by `η̄ · ζ`, which is in `U`.
    rintro ⟨ζ, hζ, hcls''⟩
    refine ⟨η.symm.trans ζ, Path.trans_mem (Path.symm_mem hη) hζ, ?_⟩
    rw [hcls'', hcls, PathClass.comp_assoc]
    show _ = PathClass.comp e.cls (PathClass.comp ⟦η⟧ (PathClass.comp (PathClass.inv ⟦η⟧) ⟦ζ⟧))
    rw [← PathClass.comp_assoc ⟦η⟧, PathClass.comp_inv, PathClass.id_comp]

/-- Step 1 of the proof of `thm:functor-covering`: `U_e` has at most one point over each point of
a small `U`: two points `[γ · η]`, `[γ · η']` over the same `z` have `η`, `η'` two paths in `U` with
the same ends, so `[η] = [η']`. -/
theorem IsSmall.sheet_inj {U : Set X} (hU : IsSmall U) {e e' e'' : UnivCover x₀}
    (h' : e' ∈ sheet U e) (h'' : e'' ∈ sheet U e) (heq : e'.pt = e''.pt) : e' = e'' := by
  -- `e' = [γ · η]` and `e'' = [γ · η']` for paths `η`, `η'` in `U` ending over the same point.
  obtain ⟨η, hη, hcls⟩ := h'
  obtain ⟨η', hη', hcls'⟩ := h''
  -- (Lean: write `e' = ⟨y, c⟩`, `e'' = ⟨y', c'⟩`, and identify the ends `y = y'`.)
  obtain ⟨y, c⟩ := e'
  obtain ⟨y', c'⟩ := e''
  change y = y' at heq
  subst heq
  -- `η`, `η'` are paths in the small `U` with the same ends, so `[η] = [η']`, and `c = c'`.
  change c = _ at hcls
  change c' = _ at hcls'
  rw [hcls, hcls', hU.class_eq η η' hη hη']

/-- Steps 1 and 4 of the proof of `thm:functor-covering`: a small `U` is exactly the image of
`U_e` under `p`, for `e` over `U`. A path `η` in `U` from `e.pt` ends in `U`; conversely a point
`z ∈ U` is joined to `e.pt` by a path in `U` (`U` is path-connected), and `[γ][η]` is over `z`. -/
theorem IsSmall.image_sheet {U : Set X} (hU : IsSmall U) {e : UnivCover x₀} (he : e.pt ∈ U) :
    UnivCover.pt '' sheet U e = U := by
  apply Subset.antisymm
  · rintro _ ⟨e', h', rfl⟩
    exact pt_mem_of_mem_sheet h'
  · intro z hz
    obtain ⟨η, hη⟩ := hU.2.1 e.pt he z hz
    exact ⟨⟨z, PathClass.comp e.cls ⟦η⟧⟩, ⟨η, hη, rfl⟩, rfl⟩

end Points

/-! ## The topology on the universal cover, and `p` is a covering -/

section Topology
variable {X : Type u} [TopSpace X] [hlF : Fact (LocallyPathConnected X)]
  [hsF : Fact (SemilocallySimplyConnected X)] (x₀ : X)

/-- The sets `U_e` with `U` small and `e` over `U`: the base of the topology of `UnivCover x₀`
(Step 3 of the proof of `thm:functor-covering`). -/
def sheetBase : Set (Set (UnivCover x₀)) :=
  {S | ∃ (U : Set X) (e : UnivCover x₀), IsSmall U ∧ e.pt ∈ U ∧ S = sheet U e}

/-- Step 3 of the proof of `thm:functor-covering`: the sets `U_e` cover `UnivCover x₀` and have
the intersection property of a base. They cover: `e ∈ U_e` for a small `U ∋ e.pt`. If
`e ∈ U₁_{e₁} ∩ U₂_{e₂}`, choose a small `W ⊆ U₁ ∩ U₂` containing `e.pt`: then `W_e ⊆ U₁_e = U₁_{e₁}`
(paths in `W` are paths in `U₁`; Step 2) and likewise for `U₂`. (This is where `X` locally
path-connected and semilocally simply connected is used.) -/
theorem sheetBase_cover : ⋃₀ sheetBase x₀ = univ := by
  apply eq_univ_of_forall
  intro e
  obtain ⟨U, hU, heU, -⟩ := exists_small hlF.out hsF.out isOpen_univ (mem_univ e.pt)
  exact ⟨sheet U e, ⟨U, e, hU, heU, rfl⟩, mem_sheet_self heU⟩

/-- See `sheetBase_cover`: the intersection property of the base. -/
theorem sheetBase_inter : ∀ B₁ ∈ sheetBase x₀, ∀ B₂ ∈ sheetBase x₀, ∀ e ∈ B₁ ∩ B₂,
    ∃ B₃ ∈ sheetBase x₀, e ∈ B₃ ∧ B₃ ⊆ B₁ ∩ B₂ := by
  rintro _ ⟨U₁, e₁, hU₁, he₁, rfl⟩ _ ⟨U₂, e₂, hU₂, he₂, rfl⟩ e ⟨h₁, h₂⟩
  -- A small `W ∋ e.pt` inside `U₁ ∩ U₂`.
  obtain ⟨W, hW, heW, hWsub⟩ := exists_small hlF.out hsF.out
    (hU₁.1.inter hU₂.1) (show e.pt ∈ U₁ ∩ U₂ from
      ⟨pt_mem_of_mem_sheet h₁, pt_mem_of_mem_sheet h₂⟩)
  refine ⟨sheet W e, ⟨W, e, hW, heW, rfl⟩, mem_sheet_self heW, ?_⟩
  -- `W_e ⊆ U₁_e = U₁_{e₁}` and `W_e ⊆ U₂_e = U₂_{e₂}` (Step 2).
  refine subset_inter ?_ ?_
  · rw [← sheet_eq_of_mem h₁]
    exact sheet_mono (fun z hz => (hWsub hz).1) e
  · rw [← sheet_eq_of_mem h₂]
    exact sheet_mono (fun z hz => (hWsub hz).2) e

/-- Step 3 of the proof of `thm:functor-covering`, the topology: the open sets of `UnivCover x₀`
are the unions of sets `U_e` (`prop-1-10`, `TopSpace.ofBase`). -/
instance UnivCover.instTopSpace : TopSpace (UnivCover x₀) :=
  TopSpace.ofBase (sheetBase x₀) (sheetBase_cover x₀) (sheetBase_inter x₀)

variable {x₀}

/-- The sets `U_e` form a base of the topology of `UnivCover x₀` (`prop-1-10`). -/
theorem isBase_sheetBase : IsBase (sheetBase x₀) :=
  TopSpace.isBase_ofBase _ (sheetBase_cover x₀) (sheetBase_inter x₀)

/-- Each `U_e`, `U` small and `e` over `U`, is open (it is a member of the base). -/
theorem isOpen_sheet {U : Set X} (hU : IsSmall U) {e : UnivCover x₀} (he : e.pt ∈ U) :
    IsOpen (sheet U e) :=
  isBase_sheetBase.1 _ ⟨U, e, hU, he, rfl⟩

/-- Every open neighbourhood `V` of `e` contains `U_e` for some small `U ∋ e.pt` (a base member
`U'_{e'} ∋ e` inside `V` has `U'_{e'} = U'_e` by Step 2). -/
theorem exists_small_sheet_subset {V : Set (UnivCover x₀)} (hV : IsOpen V) {e : UnivCover x₀}
    (he : e ∈ V) : ∃ U : Set X, IsSmall U ∧ e.pt ∈ U ∧ sheet U e ⊆ V := by
  obtain ⟨_, ⟨U, e', hU, he', rfl⟩, heB, hBV⟩ := isBase_sheetBase.exists_subset hV he
  refine ⟨U, hU, pt_mem_of_mem_sheet heB, ?_⟩
  rw [sheet_eq_of_mem heB]
  exact hBV

/-- Step 4 of the proof of `thm:functor-covering`: `p` is continuous. For `e ∈ p⁻¹(W)`, `W` open,
take a small `U ∋ p(e)` inside `W`: the open `U_e` lies in `p⁻¹(W)`, since `p(U_e) ⊆ U`. -/
theorem continuous_pt : Continuous (UnivCover.pt : UnivCover x₀ → X) := by
  intro W hW
  apply isOpen_of_forall_nhd
  intro e he
  obtain ⟨U, hU, heU, hUW⟩ := exists_small hlF.out hsF.out hW he
  exact ⟨sheet U e, isOpen_sheet hU heU, mem_sheet_self heU,
    fun e' he' => hUW (pt_mem_of_mem_sheet he')⟩

/-- Step 4 of the proof of `thm:functor-covering`: `p` is an open map. If `T` is open and `e ∈ T`,
choose a small `U ∋ p(e)` with `U_e ⊆ T`: then `U = p(U_e) ⊆ p(T)` is an open neighbourhood of
`p(e)`. -/
theorem isOpenMap_pt {T : Set (UnivCover x₀)} (hT : IsOpen T) :
    IsOpen (UnivCover.pt '' T) := by
  apply isOpen_of_forall_nhd
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨U, hU, heU, hUT⟩ := exists_small_sheet_subset hT he
  refine ⟨U, hU.1, heU, ?_⟩
  rw [← hU.image_sheet heU]
  exact image_mono hUT

/-- Step 4 of the proof of `thm:functor-covering`: `p` maps `U_e` homeomorphically onto `U`, for a
small `U` and `e` over `U`. `p` is one to one on `U_e` (Step 1) with image `U`. If `W ⊆ U` is open,
`U_e ∩ p⁻¹(W)` is open, as `p` is continuous. If `U_e ∩ p⁻¹(W)` is open, then `W` is its image
(every point of `W ⊆ U` has a point of `U_e` over it), open as `p` is an open map. -/
theorem mapsHomeomorphically_sheet {U : Set X} (hU : IsSmall U) {e : UnivCover x₀}
    (he : e.pt ∈ U) : MapsHomeomorphically (UnivCover.pt : UnivCover x₀ → X) (sheet U e) U := by
  -- One to one: Step 1 (`sheet_inj`). Onto `U`: `image_sheet`.
  refine ⟨fun a ha b hb hab => hU.sheet_inj ha hb hab, hU.image_sheet he, fun W hWU => ?_⟩
  constructor
  · -- `W` open: `U_e ∩ p⁻¹(W)` is open, as `U_e` is open and `p` is continuous.
    intro hW
    exact (isOpen_sheet hU he).inter (continuous_pt W hW)
  · -- `U_e ∩ p⁻¹(W)` open: `W` is its image under the open map `p`.
    intro hT
    have : UnivCover.pt '' (sheet U e ∩ UnivCover.pt ⁻¹' W) = W := by
      apply Subset.antisymm
      · rintro _ ⟨e', ⟨-, hW⟩, rfl⟩
        exact hW
      · intro z hz
        obtain ⟨e', he', rfl⟩ : z ∈ UnivCover.pt '' sheet U e := by
          rw [hU.image_sheet he]
          exact hWU hz
        exact ⟨e', ⟨he', hz⟩, rfl⟩
    rw [← this]
    exact isOpenMap_pt hT

/-- Step 4 of the proof of `thm:functor-covering`: a small `U` is evenly covered by `p`. The sheets
are the sets `U_e`, `e` over `U`: each is open and maps homeomorphically onto `U`. They are pairwise
disjoint or equal: a common point `z` gives `U_e = U_z = U_{e'}` (Step 2). Every `z` over `U` lies
in the sheet `U_z`, and every point of a sheet is over `U`. -/
theorem evenlyCovered_small {U : Set X} (hU : IsSmall U) :
    EvenlyCovered (UnivCover.pt : UnivCover x₀ → X) U := by
  refine ⟨hU.1, {S | ∃ e : UnivCover x₀, e.pt ∈ U ∧ S = sheet U e}, ?_, ?_, ?_, ?_⟩
  · -- Each sheet is open.
    rintro _ ⟨e, he, rfl⟩
    exact isOpen_sheet hU he
  · -- Two different sheets are disjoint: a common point `z` would give `U_e = U_z = U_{e'}`.
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ hne
    rw [Set.disjoint_left]
    intro z hz hz'
    exact hne ((sheet_eq_of_mem hz).symm.trans (sheet_eq_of_mem hz'))
  · -- `p⁻¹(U)` is the union of the sheets.
    ext z
    constructor
    · intro hz
      exact ⟨sheet U z, ⟨z, hz, rfl⟩, mem_sheet_self hz⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, hz⟩
      exact pt_mem_of_mem_sheet hz
  · -- Each sheet maps homeomorphically onto `U`.
    rintro _ ⟨e, he, rfl⟩
    exact mapsHomeomorphically_sheet hU he

/-- Step 4 of the proof of `thm:functor-covering`, for `F = Π₁(X)(x₀, -)`: `p : UnivCover x₀ → X`
is a covering map.
It is continuous (`continuous_pt`), and every `b ∈ X` lies in a small `U` (`exists_small`), which
is evenly covered (`evenlyCovered_small`). -/
theorem isCovering_pt : IsCovering (UnivCover.pt : UnivCover x₀ → X) := by
  refine ⟨continuous_pt, fun b => ?_⟩
  obtain ⟨U, hU, hbU, -⟩ := exists_small hlF.out hsF.out isOpen_univ (mem_univ b)
  exact ⟨U, hbU, evenlyCovered_small hU⟩

end Topology

/-! ## The lift `t ↦ [γ|[0,t]]` (Step 5), path-connectedness and simple connectedness -/

section Lift
variable {X : Type u} [TopSpace X]

/-- Week 7's straight path `I.seg s t : r ↦ (1 - r) s + r t` from `s` to `t` in the convex `I`
(`Week07Spheres`), from `0` to `1` is the identity: `(1 - r) · 0 + r · 1 = r`. -/
theorem I.seg_zero_one (r : I) : I.seg 0 1 r = r :=
  Subtype.ext (by simp [I.coe_seg])

/-- The straight path from `0` to `0` is constant: `(1 - r) · 0 + r · 0 = 0`. -/
theorem I.seg_zero_zero (r : I) : I.seg 0 0 r = 0 :=
  Subtype.ext (by simp [I.coe_seg])

/-- The path `γ` restricted to `[0, s]` and reparametrised, `r ↦ γ((1 - r) 0 + r s)`: a path from
`γ(0) = x` to `γ(s)`. (Step 5 of the proof of `thm:functor-covering`: "`γ_t`".) -/
def restrictPath {x y : X} (γ : Path x y) (s : I) : Path x (γ s) :=
  (I.seg 0 s).map γ.continuous γ.source rfl

/-- The path `γ` from `s₀` to `s`, reparametrised: `r ↦ γ((1 - r) s₀ + r s)`, from `γ(s₀)` to
`γ(s)`. If the segment between `s₀` and `s` lies in `γ⁻¹(U)`, it is a path in `U`. -/
def segPath {x y : X} (γ : Path x y) (s₀ s : I) : Path (γ s₀) (γ s) :=
  (I.seg s₀ s).map γ.continuous rfl rfl

/-- `γ|[0,s] ≃ γ|[0,s₀] · γ|[s₀,s]`, as classes: the straight paths `0 → s₀ → s` and `0 → s` in
the convex `I` are homotopic (`I.paths_homotopic`), so are their images under `γ`
(`Path.Homotopic.map`), which are `γ|[0,s₀] · γ|[s₀,s]` and `γ|[0,s]` (`Path.map_trans`). -/
theorem restrictPath_class {x y : X} (γ : Path x y) (s₀ s : I) :
    (⟦restrictPath γ s⟧ : PathClass x (γ s)) =
      PathClass.comp ⟦restrictPath γ s₀⟧ ⟦segPath γ s₀ s⟧ := by
  show _ = ⟦(restrictPath γ s₀).trans (segPath γ s₀ s)⟧
  have h : (restrictPath γ s₀).trans (segPath γ s₀ s) =
      ((I.seg 0 s₀).trans (I.seg s₀ s)).map γ.continuous γ.source rfl :=
    (Path.map_trans (I.seg 0 s₀) (I.seg s₀ s) γ.continuous γ.source rfl rfl).symm
  rw [h]
  exact Quotient.sound (Path.Homotopic.map
    (I.paths_homotopic (I.seg 0 s) ((I.seg 0 s₀).trans (I.seg s₀ s)))
    γ.continuous γ.source rfl)

/-- Step 5 of the proof of `thm:functor-covering`, for `F = Π₁(X)(x₀, -)`: the path
`s ↦ (γ(s), [γ|[0,s]])` in `UnivCover x₀`, lying over `γ`. -/
def tautLift {x₀ y : X} (γ : Path x₀ y) (s : I) : UnivCover x₀ :=
  ⟨γ s, ⟦restrictPath γ s⟧⟩

/-- The lift starts at the class of the constant path: `γ|[0,0]` is constant. -/
theorem tautLift_zero {x₀ y : X} (γ : Path x₀ y) :
    tautLift γ 0 = ⟨x₀, PathClass.refl x₀⟩ :=
  UnivCover.mk_eq_of_fun (restrictPath γ 0) (Path.refl x₀) (fun r => by
    show γ (I.seg 0 0 r) = x₀
    rw [I.seg_zero_zero, γ.source])

/-- The lift ends at the class of `γ`: `γ|[0,1] = γ`. -/
theorem tautLift_one {x₀ y : X} (γ : Path x₀ y) : tautLift γ 1 = ⟨y, ⟦γ⟧⟩ :=
  UnivCover.mk_eq_of_fun (restrictPath γ 1) γ (fun r => by
    show γ (I.seg 0 1 r) = γ r
    rw [I.seg_zero_one])

variable [hlF : Fact (LocallyPathConnected X)] [hsF : Fact (SemilocallySimplyConnected X)]

/-- Step 5 of the proof of `thm:functor-covering`: `s ↦ (γ(s), [γ|[0,s]])` is continuous. At `s₀`,
let `V` be a neighbourhood of the point of `UnivCover x₀` at `s₀`; it contains `U_e` for a small
`U`, `e` the point at `s₀` (`exists_small_sheet_subset`). The set `γ⁻¹(U)` is open in `I`, so it
contains a ball about `s₀` (Analysis I, through `isOpen_I_iff`). For `s` in the ball, the segment
from `s₀` to `s` stays in the ball, so `γ|[s₀,s]` is a path in `U`, and the point at `s` is
`[γ|[0,s₀]][γ|[s₀,s]]` (`restrictPath_class`): it lies in `U_e ⊆ V`. -/
theorem continuous_tautLift {x₀ y : X} (γ : Path x₀ y) : Continuous (tautLift γ) := by
  intro V hV
  apply isOpen_of_forall_nhd
  intro s₀ hs₀
  obtain ⟨U, hU, hpt, hsub⟩ := exists_small_sheet_subset hV hs₀
  -- A ball about `s₀` inside `γ⁻¹(U)` (Analysis I: open sets of `I` contain balls).
  have hopen : @_root_.IsOpen unitInterval _ (γ ⁻¹' U) :=
    (isOpen_I_iff _).mp (γ.continuous U hU.1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen s₀ hpt
  refine ⟨Metric.ball s₀ ε, (isOpen_I_iff _).mpr Metric.isOpen_ball, Metric.mem_ball_self hε,
    fun s hs => hsub ⟨segPath γ s₀ s, fun r => ?_, restrictPath_class γ s₀ s⟩⟩
  -- The point `(1 - r) s₀ + r s` of the segment is within `|s - s₀| < ε` of `s₀`.
  apply hball
  have hs' : |(s : ℝ) - s₀| < ε := by
    have := Metric.mem_ball.mp hs
    rwa [Subtype.dist_eq, Real.dist_eq] at this
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, I.coe_seg]
  have : (1 - (r : ℝ)) * s₀ + r * s - s₀ = r * (s - s₀) := by ring
  rw [this, abs_mul, abs_of_nonneg r.2.1]
  calc (r : ℝ) * |(s : ℝ) - s₀| ≤ 1 * |(s : ℝ) - s₀| :=
        mul_le_mul_of_nonneg_right r.2.2 (abs_nonneg _)
    _ < ε := by rw [one_mul]; exact hs'

variable {x₀ : X}

/-- Every point `e = [γ]` of `UnivCover x₀` is reached from the base point `[c_{x₀}]` by a path:
the lift `tautLift γ` (Step 5: it starts at `[c_{x₀}]` and ends at `[γ]`). -/
theorem exists_path_base (e : UnivCover x₀) :
    Nonempty (Path (⟨x₀, PathClass.refl x₀⟩ : UnivCover x₀) e) := by
  obtain ⟨y, c⟩ := e
  -- The class `c` is `[γ]` for a path `γ`.
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep c
  exact ⟨⟨tautLift γ, continuous_tautLift γ, tautLift_zero γ, tautLift_one γ⟩⟩

/-- `UnivCover x₀` is path-connected: it is non-empty (it has the base point `[c_{x₀}]`), and any
two points are joined through the base point, by `exists_path_base` and its reverse. -/
theorem pathConnected_univCover : PathConnected (UnivCover x₀) :=
  ⟨⟨⟨x₀, PathClass.refl x₀⟩⟩, fun a b => by
    obtain ⟨pa⟩ := exists_path_base a
    obtain ⟨pb⟩ := exists_path_base b
    exact ⟨pa.symm.trans pb⟩⟩

/-- `UnivCover x₀` is simply connected. It is path-connected, so it is enough to see that
`π₁` is trivial at the base point `[c_{x₀}]` (`pi1_eq_one_of_path`). Let `L` be a loop there and
`f = p ∘ L`. Then `L` and `tautLift f` are two lifts of `f` from the base point, so they are equal
(lem:unique-lift), and `L` ends at the base point: so `tautLift f` ends at `[c_{x₀}]`, and it
ends at `[f]`. Hence `p_*[L] = [f] = 1`, and `p_*` is injective (`prop:lifting-correspondence`),
so `[L] = 1`. -/
theorem simplyConnected_univCover : SimplyConnected (UnivCover x₀) := by
  refine ⟨pathConnected_univCover, fun e a => ?_⟩
  obtain ⟨h⟩ := exists_path_base e
  refine pi1_eq_one_of_path h (fun a => ?_) a
  induction a using Quotient.ind with | _ L => ?_
  have hp : IsCovering (UnivCover.pt : UnivCover x₀ → X) := isCovering_pt
  -- The projected loop `f = p ∘ L` at `x₀`.
  let f : Path x₀ x₀ := L.map hp.1 rfl rfl
  -- Both `tautLift f` and `L` lift `f` from the base point, so they are equal.
  have hlift : tautLift f = L.toFun :=
    hp.lift_path_unique (continuous_tautLift f) L.continuous (fun s => rfl)
      (by rw [tautLift_zero]; exact L.source.symm)
  -- So `[f]` is the end of `tautLift f`, which is the end of `L`, the base point.
  have h1 : (⟨x₀, ⟦f⟧⟩ : UnivCover x₀) = ⟨x₀, PathClass.refl x₀⟩ :=
    calc (⟨x₀, ⟦f⟧⟩ : UnivCover x₀) = tautLift f 1 := (tautLift_one f).symm
      _ = L 1 := congrFun hlift 1
      _ = ⟨x₀, PathClass.refl x₀⟩ := L.target
  have hf : (⟦f⟧ : PathClass x₀ x₀) = PathClass.refl x₀ := eq_of_heq (UnivCover.mk.inj h1).2
  -- `p_*[L] = [f] = 1 = p_* 1`, and `p_*` is injective.
  refine induced_injective hp (⟨⟨x₀, PathClass.refl x₀⟩, rfl⟩ : Fibre hp x₀) ?_
  rw [map_one]
  exact hf

end Lift

/-- Existence of a universal cover (`thm:universal-cover-exists`, in part): if `X` is
path-connected, locally path-connected and semilocally simply connected, it has a universal cover:
a covering `p : E → X` with `E` simply connected (def:universal-cover, `IsUniversalCover`).
NOT stated: the book's last two sentences, that this covering has the fibre functor
`Π₁(X)(x₀, -)`; only "its points are the classes of paths starting at `x₀`" holds, by construction
(`UnivCover x₀` is the type of such classes), and the fibre functor is not identified in Lean.

The proof is the book's construction, for the functor `Π₁(X)(x₀, -)`: `E` is the set of classes of
paths starting at a point `x₀` of `X` (`UnivCover x₀`), `p` takes the end, and the sets `U_[γ]`
(`sheet`), `U` small, are the base of its topology (`UnivCover.instTopSpace`). `p` is a covering
(`isCovering_pt`), `E` is path-connected (`pathConnected_univCover`) and simply connected
(`simplyConnected_univCover`). Mathlib: none (grep of v4.34.1). -/
theorem exists_universal_cover (X : Type u) [TopSpace X] (hc : PathConnected X)
    (hl : LocallyPathConnected X) (hs : SemilocallySimplyConnected X) :
    ∃ (E : Type u) (_ : TopSpace E) (p : E → X), IsUniversalCover p := by
  -- Choose the base point `x₀` (`X` is non-empty) and give Lean the two hypotheses on `X`.
  obtain ⟨x₀⟩ := hc.1
  have : Fact (LocallyPathConnected X) := ⟨hl⟩
  have : Fact (SemilocallySimplyConnected X) := ⟨hs⟩
  exact ⟨UnivCover x₀, inferInstance, UnivCover.pt, isCovering_pt, simplyConnected_univCover, hc⟩

end

end Course

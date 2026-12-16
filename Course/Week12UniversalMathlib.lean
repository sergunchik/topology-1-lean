/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 12: a universal cover exists, over Mathlib's coverings

This file proves `thm:universal-cover-exists` a second time. `Week12Universal.lean` proves it
with the course's own definitions (`TopSpace`, `IsCovering`, `SimplyConnected`); this file states
it with Mathlib's (`TopologicalSpace`, `IsCoveringMap`, `SimplyConnectedSpace`, `Path`), and its
proof leans on Mathlib's theory of coverings, so it is not the course's proof.

* The space is the book's: the points of `E` are the classes of paths starting at a base point
  `x₀`, `p` takes the end of a path, and the basic open sets `U_[γ]` are the classes `[γ · η]`
  for `η` a path in a small open set `U` (open, path-connected, two paths in it with the same
  ends are path homotopic in `X`). Small sets form a base of `X` by the two hypotheses on `X`.
* The route is not the book's. The book proves `thm:functor-covering` for the functor
  `Π₁(X)(x₀, -)`, and gets the simple connectedness of `E` from `thm:monodromy-action` and
  `prop:lifting-correspondence`. Here `π₁(X, x₀)` acts on `E` by composition, and Mathlib proves
  that such a quotient map is a covering (`IsQuotientCoveringMap`, with
  `IsQuotientCoveringMap.isCoveringMap`); path-connectedness comes from the explicit lift
  `t ↦ [γ|[0,t]]`, and every loop in `E` is null-homotopic by the unique lifting of paths
  (`IsCoveringMap.eq_of_comp_eq`) and the injectivity of a covering on path classes
  (`IsCoveringMap.injective_path_homotopic_map`).
* The hypothesis of semilocal simple connectivity is Hatcher's weaker form (loops *at the point*
  `x` in its neighbourhood `U`); the book's form implies it.
* Not stated: the book's last two sentences, that the covering has the fibre functor `Π₁(X)(x, -)`.

The proof is Gemini 4 Carbon's, of 2026-12-07, ported here with its name changed and the
docstring added: the proof text is unchanged. Lean checks it like every proof here, and the
statement is the one that was given, unchanged. No second model has read its mathematics, and the
rule "honest proofs, as in the course" is met for the statement only, not for the proof. The
proof was written on Lean and Mathlib v4.36.0 and builds unchanged on v4.34.1, the version of
this course.
-/
import Mathlib

universe u

namespace Week12UniversalMathlib

open scoped Topology

/-- Existence of a universal cover, over Mathlib's definitions (`thm:universal-cover-exists`, in
part): a path-connected, locally path-connected space `X` in which every point `x` has a
neighbourhood `U` such that every loop at `x` lying in `U` is null-homotopic in `X` has a universal
cover (def:universal-cover): a covering `p : E → X` (Mathlib's `IsCoveringMap`) with `E` simply
connected (Mathlib's `SimplyConnectedSpace`: non-empty, path-connected, every loop null-homotopic).
This is semilocal simple connectivity in Hatcher's weaker form; the book's form (every loop in `U`)
implies it, so the statement implies the book's existence claim. NOT stated: that the covering
has the fibre functor `Π₁(X)(x, -)`. The proof is Gemini 4 Carbon's of 2026-12-07; no second
model has read its mathematics. -/
theorem exists_universal_cover (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X]
    (hX : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x)) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X),
      IsCoveringMap p ∧ SimplyConnectedSpace E := by
  have path_mem_trans : ∀ {a b c : X} {S : Set X} (p₁ : Path a b) (p₂ : Path b c),
      (∀ t, p₁ t ∈ S) → (∀ t, p₂ t ∈ S) → ∀ t, (p₁.trans p₂) t ∈ S := by
    intro a b c S p₁ p₂ h₁ h₂ t
    rw [Path.trans_apply]
    split_ifs
    · exact h₁ _
    · exact h₂ _
  have path_mem_symm : ∀ {a b : X} {S : Set X} (p₁ : Path a b),
      (∀ t, p₁ t ∈ S) → ∀ t, p₁.symm t ∈ S := by
    intro a b S p₁ h₁ t
    exact h₁ _
  have conj_eq_refl : ∀ {Y : Type u} [TopologicalSpace Y] {a b : Y}
      (A : Path.Homotopic.Quotient a b) (B : Path.Homotopic.Quotient b b),
      (A.trans B).trans A.symm = Path.Homotopic.Quotient.refl a →
      B = Path.Homotopic.Quotient.refl b := by
    intro Y _ a b A B hq
    have h1 : A.trans B = A := by
      calc A.trans B
        _ = (A.trans B).trans (A.symm.trans A) := by
            rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
        _ = ((A.trans B).trans A.symm).trans A := by
            rw [← Path.Homotopic.Quotient.trans_assoc]
        _ = (Path.Homotopic.Quotient.refl a).trans A := by rw [hq]
        _ = A := Path.Homotopic.Quotient.refl_trans A
    calc B
      _ = (A.symm.trans A).trans B := by
          rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      _ = A.symm.trans (A.trans B) := by
          rw [Path.Homotopic.Quotient.trans_assoc]
      _ = A.symm.trans A := by rw [h1]
      _ = Path.Homotopic.Quotient.refl b := Path.Homotopic.Quotient.symm_trans A
  let PathsHomotopicOn (V : Set X) : Prop :=
    ∀ ⦃y z : X⦄ (δ₁ δ₂ : Path y z), (∀ t, δ₁ t ∈ V) → (∀ t, δ₂ t ∈ V) → δ₁.Homotopic δ₂
  let IsGoodOpen (V : Set X) : Prop :=
    IsOpen V ∧ IsPathConnected V ∧ PathsHomotopicOn V
  have isGoodOpen_pathComponentIn : ∀ {V O : Set X} {x : X},
      PathsHomotopicOn V → IsOpen O → x ∈ O → O ⊆ V →
      IsGoodOpen (pathComponentIn O x) := by
    intro V O x hV hO hxO hOV
    refine ⟨hO.pathComponentIn x, isPathConnected_pathComponentIn hxO, ?_⟩
    intro y z δ₁ δ₂ h₁ h₂
    exact hV δ₁ δ₂ (fun t => hOV (pathComponentIn_subset (h₁ t)))
      (fun t => hOV (pathComponentIn_subset (h₂ t)))
  have exists_good_subset : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O →
      ∃ V, IsGoodOpen V ∧ x ∈ V ∧ V ⊆ O := by
    intro x O hO hxO
    obtain ⟨U, hUx, hU_loop⟩ := hX x
    obtain ⟨U', hU'U, hU'_open, hxU'⟩ := mem_nhds_iff.mp hUx
    let V := pathComponentIn (U' ∩ O) x
    have hxV : x ∈ V := mem_pathComponentIn_self ⟨hxU', hxO⟩
    have hV_open : IsOpen V := (hU'_open.inter hO).pathComponentIn x
    have hV_pc : IsPathConnected V := isPathConnected_pathComponentIn ⟨hxU', hxO⟩
    have hVO : V ⊆ O := pathComponentIn_subset.trans Set.inter_subset_right
    have hVU : V ⊆ U := pathComponentIn_subset.trans (Set.inter_subset_left.trans hU'U)
    refine ⟨V, ⟨hV_open, hV_pc, ?_⟩, hxV, hVO⟩
    intro y z δ₁ δ₂ hδ₁ hδ₂
    have hyV : y ∈ V := δ₁.source ▸ hδ₁ 0
    obtain ⟨α, hα⟩ := hV_pc.joinedIn x hxV y hyV
    let γ : Path x x := (α.trans (δ₁.trans δ₂.symm)).trans α.symm
    have hγU : ∀ t, γ t ∈ U := fun t => hVU <|
      path_mem_trans _ _ (path_mem_trans _ _ hα (path_mem_trans _ _ hδ₁ (path_mem_symm _ hδ₂)))
        (path_mem_symm _ hα) t
    have hq : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.refl x :=
      Path.Homotopic.Quotient.eq.mpr (hU_loop γ hγU)
    simp only [γ, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hq
    set D₁ := Path.Homotopic.Quotient.mk δ₁
    set D₂ := Path.Homotopic.Quotient.mk δ₂
    have h2 := conj_eq_refl (.mk α) (D₁.trans D₂.symm) hq
    rw [← Path.Homotopic.Quotient.eq]
    calc D₁
      _ = D₁.trans (D₂.symm.trans D₂) := by
          rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
      _ = (D₁.trans D₂.symm).trans D₂ := by
          rw [← Path.Homotopic.Quotient.trans_assoc]
      _ = (Path.Homotopic.Quotient.refl y).trans D₂ := by rw [h2]
      _ = D₂ := Path.Homotopic.Quotient.refl_trans D₂
  let x₀ : X := Nonempty.some inferInstance
  let E : Type u := Σ x : X, Path.Homotopic.Quotient x₀ x
  let p : E → X := Sigma.fst
  let basicOpen (U : Set X) (x : X) (γ : Path.Homotopic.Quotient x₀ x) : Set E :=
    { e : E | ∃ δ : Path x e.1, (∀ t, δ t ∈ U) ∧ e.2 = γ.trans (.mk δ) }
  have mem_basicOpen_self : ∀ {U : Set X} {x : X} {γ : Path.Homotopic.Quotient x₀ x},
      x ∈ U → (⟨x, γ⟩ : E) ∈ basicOpen U x γ := by
    intro U x γ hxU
    exact ⟨Path.refl x, fun _ => hxU, by
      rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]⟩
  have basicOpen_subset_preimage : ∀ {U : Set X} {x : X} {γ : Path.Homotopic.Quotient x₀ x},
      basicOpen U x γ ⊆ p ⁻¹' U := by
    rintro U x γ e ⟨δ, hδ, -⟩
    show e.1 ∈ U
    rw [← δ.target]
    exact hδ 1
  have image_p_basicOpen : ∀ {U : Set X} {x : X} {γ : Path.Homotopic.Quotient x₀ x},
      IsPathConnected U → x ∈ U → p '' basicOpen U x γ = U := by
    intro U x γ hU hxU
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨e, he, rfl⟩
      exact basicOpen_subset_preimage he
    · intro y hyU
      obtain ⟨δ, hδ⟩ := hU.joinedIn x hxU y hyU
      exact ⟨⟨y, γ.trans (.mk δ)⟩, ⟨δ, hδ, rfl⟩, rfl⟩
  have basicOpen_eq_of_mem : ∀ {U : Set X} {x : X} {γ : Path.Homotopic.Quotient x₀ x} {e : E},
      e ∈ basicOpen U x γ → basicOpen U e.1 e.2 = basicOpen U x γ := by
    intro U x γ e ⟨δ₀, hδ₀, hγe⟩
    ext e'
    constructor
    · rintro ⟨δ₁, hδ₁, hγe'⟩
      refine ⟨δ₀.trans δ₁, path_mem_trans δ₀ δ₁ hδ₀ hδ₁, ?_⟩
      rw [hγe', hγe, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    · rintro ⟨δ₂, hδ₂, hγe'⟩
      refine ⟨δ₀.symm.trans δ₂, path_mem_trans δ₀.symm δ₂ (path_mem_symm δ₀ hδ₀) hδ₂, ?_⟩
      rw [hγe', hγe, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (.mk δ₀),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  let B : Set (Set E) := { b | ∃ U, IsGoodOpen U ∧ ∃ x ∈ U, ∃ γ, b = basicOpen U x γ }
  let instTopE : TopologicalSpace E := TopologicalSpace.generateFrom B
  let _ : TopologicalSpace E := instTopE
  have hB : TopologicalSpace.IsTopologicalBasis B := by
    refine ⟨?_, ?_, rfl⟩
    · rintro b₁ ⟨U₁, hU₁, x₁, -, γ₁, rfl⟩ b₂ ⟨U₂, hU₂, x₂, -, γ₂, rfl⟩ e ⟨he₁, he₂⟩
      rw [← basicOpen_eq_of_mem he₁, ← basicOpen_eq_of_mem he₂]
      have heU₁ : e.1 ∈ U₁ := basicOpen_subset_preimage he₁
      have heU₂ : e.1 ∈ U₂ := basicOpen_subset_preimage he₂
      let W := pathComponentIn (U₁ ∩ U₂) e.1
      have hW : IsGoodOpen W :=
        isGoodOpen_pathComponentIn hU₁.2.2 (hU₁.1.inter hU₂.1) ⟨heU₁, heU₂⟩ Set.inter_subset_left
      have heW : e.1 ∈ W := mem_pathComponentIn_self ⟨heU₁, heU₂⟩
      refine ⟨basicOpen W e.1 e.2, ⟨W, hW, e.1, heW, e.2, rfl⟩, mem_basicOpen_self heW, ?_⟩
      rintro e' ⟨δ, hδ, hγ'⟩
      exact ⟨⟨δ, fun t => (pathComponentIn_subset (hδ t)).1, hγ'⟩,
        ⟨δ, fun t => (pathComponentIn_subset (hδ t)).2, hγ'⟩⟩
    · refine Set.sUnion_eq_univ_iff.mpr fun e => ?_
      obtain ⟨V, hV, heV, -⟩ := exists_good_subset e.1 Set.univ isOpen_univ trivial
      exact ⟨basicOpen V e.1 e.2, ⟨V, hV, e.1, heV, e.2, rfl⟩, mem_basicOpen_self heV⟩
  let G := (FundamentalGroup X x₀)ᵐᵒᵖ
  let instAct : MulAction G E :=
    { smul := fun g e => ⟨e.1, g.unop.asHom.trans e.2⟩
      one_smul := fun ⟨x, γ⟩ => by
        change (⟨x, (1 : G).unop.asHom.trans γ⟩ : E) = ⟨x, γ⟩
        rw [MulOpposite.unop_one, FundamentalGroup.one_def]
        exact congr_arg (Sigma.mk x) (Path.Homotopic.Quotient.refl_trans γ)
      mul_smul := fun g₁ g₂ ⟨x, γ⟩ => by
        change (⟨x, (g₁ * g₂).unop.asHom.trans γ⟩ : E) =
          ⟨x, g₁.unop.asHom.trans (g₂.unop.asHom.trans γ)⟩
        rw [MulOpposite.unop_mul, FundamentalGroup.mul_def]
        exact congr_arg (Sigma.mk x) (Path.Homotopic.Quotient.trans_assoc _ _ _) }
  let _ : MulAction G E := instAct
  have hp_surj : Function.Surjective p := fun x =>
    ⟨⟨x, .mk (PathConnectedSpace.somePath x₀ x)⟩, rfl⟩
  have hp_cont : Continuous p := by
    rw [continuous_def]
    intro O hO
    rw [hB.isOpen_iff]
    intro e heO
    obtain ⟨V, hV, heV, hVO⟩ := exists_good_subset e.1 O hO heO
    exact ⟨basicOpen V e.1 e.2, ⟨V, hV, e.1, heV, e.2, rfl⟩, mem_basicOpen_self heV,
      basicOpen_subset_preimage.trans (Set.preimage_mono hVO)⟩
  have hp_open : IsOpenMap p := by
    rw [hB.isOpenMap_iff]
    rintro b ⟨U, hU, x, hxU, γ, rfl⟩
    rw [image_p_basicOpen hU.2.1 hxU]
    exact hU.1
  have hp_smul : ContinuousConstSMul G E := by
    refine ⟨fun g => hB.continuous_iff.mpr ?_⟩
    rintro b ⟨U, hU, x, hxU, γ, rfl⟩
    have hpre : (g • ·) ⁻¹' basicOpen U x γ = basicOpen U x (g.unop.asHom.symm.trans γ) := by
      ext e
      constructor
      · rintro ⟨δ, hδ, hge⟩
        change g.unop.asHom.trans e.2 = γ.trans (.mk δ) at hge
        refine ⟨δ, hδ, ?_⟩
        calc e.2
          _ = (g.unop.asHom.symm.trans g.unop.asHom).trans e.2 := by
              rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
          _ = g.unop.asHom.symm.trans (g.unop.asHom.trans e.2) := by
              rw [Path.Homotopic.Quotient.trans_assoc]
          _ = g.unop.asHom.symm.trans (γ.trans (.mk δ)) := by rw [hge]
          _ = (g.unop.asHom.symm.trans γ).trans (.mk δ) := by
              rw [← Path.Homotopic.Quotient.trans_assoc]
      · rintro ⟨δ, hδ, he⟩
        refine ⟨δ, hδ, ?_⟩
        change g.unop.asHom.trans e.2 = γ.trans (.mk δ)
        rw [he, ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    rw [hpre]
    exact hB.isOpen ⟨U, hU, x, hxU, _, rfl⟩
  have _ : ContinuousConstSMul G E := hp_smul
  have hp_quot_cov : IsQuotientCoveringMap p G :=
    { toIsQuotientMap := hp_open.isQuotientMap hp_cont hp_surj
      toContinuousConstSMul := hp_smul
      apply_eq_iff_mem_orbit := by
        intro e₁ e₂
        rcases e₁ with ⟨x₁, γ₁⟩
        rcases e₂ with ⟨x₂, γ₂⟩
        constructor
        · intro hx
          dsimp [p] at hx
          subst hx
          refine ⟨MulOpposite.op (FundamentalGroup.fromPath (γ₁.trans γ₂.symm)), ?_⟩
          change (⟨x₁, (γ₁.trans γ₂.symm).trans γ₂⟩ : E) = ⟨x₁, γ₁⟩
          congr 1
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]
        · rintro ⟨g, hg⟩
          exact (congr_arg Sigma.fst hg).symm
      disjoint := by
        rintro ⟨x, γ⟩
        obtain ⟨V, hV, hxV, -⟩ := exists_good_subset x Set.univ isOpen_univ trivial
        refine ⟨basicOpen V x γ, hB.mem_nhds ⟨V, hV, x, hxV, γ, rfl⟩ (mem_basicOpen_self hxV), ?_⟩
        rintro g ⟨_, ⟨e', ⟨δ₁, hδ₁, he'2⟩, rfl⟩, ⟨δ₂, hδ₂, hge'2⟩⟩
        have hδ_eq : Path.Homotopic.Quotient.mk δ₁ = .mk δ₂ :=
          Path.Homotopic.Quotient.eq.mpr (hV.2.2 δ₁ δ₂ hδ₁ hδ₂)
        change g.unop.asHom.trans e'.2 = γ.trans (.mk δ₂) at hge'2
        rw [he'2, ← hδ_eq] at hge'2
        set C := γ.trans (.mk δ₁)
        have hg_refl : g.unop.asHom = Path.Homotopic.Quotient.refl x₀ := by
          calc g.unop.asHom
            _ = g.unop.asHom.trans (C.trans C.symm) := by
                rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
            _ = (g.unop.asHom.trans C).trans C.symm := by
                rw [← Path.Homotopic.Quotient.trans_assoc]
            _ = C.trans C.symm := by rw [hge'2]
            _ = Path.Homotopic.Quotient.refl x₀ := Path.Homotopic.Quotient.trans_symm C
        apply MulOpposite.unop_injective
        rw [MulOpposite.unop_one, FundamentalGroup.one_def]
        exact CategoryTheory.End.ext hg_refl }
  have cov : IsCoveringMap p := hp_quot_cov.isCoveringMap
  let segI (a b : unitInterval) : Path a b :=
    { toFun := fun s => ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ),
        convex_Icc (0 : ℝ) 1 a.2 b.2 (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))⟩
      continuous_toFun := by fun_prop
      source' := by ext; simp
      target' := by ext; simp }
  have _ : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have sigma_eq : ∀ {x₁ x₂ : X} {c₁ : Path.Homotopic.Quotient x₀ x₁}
      {c₂ : Path.Homotopic.Quotient x₀ x₂},
      x₁ = x₂ → HEq c₁ c₂ → (⟨x₁, c₁⟩ : E) = ⟨x₂, c₂⟩ := by
    intro x₁ x₂ c₁ c₂ hx hc
    cases hx
    cases hc
    rfl
  let e₀ : E := ⟨x₀, .refl x₀⟩
  let prefixPath {x : X} (γ : Path x₀ x) (t : unitInterval) : Path x₀ (γ t) :=
    ((segI 0 t).map γ.continuous).cast γ.source.symm rfl
  let stdLift {x : X} (γ : Path x₀ x) (t : unitInterval) : E :=
    ⟨γ t, .mk (prefixPath γ t)⟩
  have stdLift_zero : ∀ {x : X} (γ : Path x₀ x), stdLift γ 0 = e₀ := by
    intro x γ
    refine sigma_eq γ.source ?_
    apply Path.Homotopic.hpath_hext
    intro s
    have hs0 : segI 0 0 s = 0 := by ext; simp [segI]
    change γ (segI 0 0 s) = x₀
    rw [hs0, γ.source]
  have stdLift_one : ∀ {x : X} (γ : Path x₀ x), stdLift γ 1 = ⟨x, .mk γ⟩ := by
    intro x γ
    refine sigma_eq γ.target ?_
    apply Path.Homotopic.hpath_hext
    intro s
    have hs1 : segI 0 1 s = s := by ext; simp [segI]
    change γ (segI 0 1 s) = γ s
    rw [hs1]
  have stdLift_cont : ∀ {x : X} (γ : Path x₀ x), Continuous (stdLift γ) := by
    intro x γ
    rw [hB.continuous_iff]
    rintro b ⟨U, hU, y, -, η, rfl⟩
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    have h_rec : basicOpen U (γ t₀) (.mk (prefixPath γ t₀)) = basicOpen U y η :=
      basicOpen_eq_of_mem ht₀
    have hγt₀ : γ t₀ ∈ U := basicOpen_subset_preimage ht₀
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp ((hU.1.preimage γ.continuous).mem_nhds hγt₀)
    refine ⟨ε, hε, fun t ht => ?_⟩
    show stdLift γ t ∈ basicOpen U y η
    rw [← h_rec]
    let δ : Path (γ t₀) (γ t) := (segI t₀ t).map γ.continuous
    refine ⟨δ, fun s => ?_, ?_⟩
    · apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h_eq : ((segI t₀ t s : unitInterval) : ℝ) - (t₀ : ℝ) =
          (s : ℝ) * ((t : ℝ) - (t₀ : ℝ)) := by
        dsimp [segI]
        ring
      rw [h_eq, abs_mul, abs_of_nonneg s.2.1, ← Real.dist_eq, ← Subtype.dist_eq]
      exact (mul_le_of_le_one_left dist_nonneg s.2.2).trans_lt (Metric.mem_ball.mp ht)
    · rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
      have h_seg : (segI 0 t).Homotopic ((segI 0 t₀).trans (segI t₀ t)) :=
        SimplyConnectedSpace.paths_homotopic _ _
      have h_map := (h_seg.map γ.toContinuousMap).pathCast γ.source.symm rfl
      simpa only [prefixPath, δ, Path.map_trans, Path.cast_trans, Path.cast_rfl_rfl] using h_map
  have joined_e0 : ∀ e : E, Joined e₀ e := by
    rintro ⟨x, c⟩
    induction c using Path.Homotopic.Quotient.ind with
    | mk γ => exact ⟨⟨⟨stdLift γ, stdLift_cont γ⟩, stdLift_zero γ, stdLift_one γ⟩⟩
  have hE_pc : PathConnectedSpace E :=
    { nonempty := ⟨e₀⟩
      joined := fun e₁ e₂ => (joined_e0 e₁).symm.trans (joined_e0 e₂) }
  have _ : PathConnectedSpace E := hE_pc
  have loop_e0_null : ∀ Γ : Path e₀ e₀, Γ.Homotopic (Path.refl e₀) := by
    intro Γ
    let γ : Path x₀ x₀ := Γ.map cov.continuous
    have h_eq_fn : (Γ : unitInterval → E) = stdLift γ :=
      cov.eq_of_comp_eq Γ.continuous (stdLift_cont γ) rfl 0 (Γ.source.trans (stdLift_zero γ).symm)
    have h_end : e₀ = ⟨x₀, .mk γ⟩ := by
      calc e₀
        _ = Γ 1 := Γ.target.symm
        _ = stdLift γ 1 := congr_fun h_eq_fn 1
        _ = ⟨x₀, .mk γ⟩ := stdLift_one γ
    have hγ_refl : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.refl x₀ :=
      (eq_of_heq (Sigma.mk.inj_iff.mp h_end).2).symm
    rw [← Path.Homotopic.Quotient.eq]
    apply cov.injective_path_homotopic_map e₀ e₀
    change (Path.Homotopic.Quotient.mk Γ).map ⟨p, cov.continuous⟩ =
      (Path.Homotopic.Quotient.mk (Path.refl e₀)).map ⟨p, cov.continuous⟩
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    have hrefl_map : (Path.refl e₀).map cov.continuous = Path.refl x₀ := by ext; rfl
    rw [hrefl_map]
    exact hγ_refl
  have hE_sc : SimplyConnectedSpace E := by
    rw [simply_connected_iff_loops_nullhomotopic]
    refine ⟨hE_pc, fun e Γ => ?_⟩
    obtain ⟨α⟩ := joined_e0 e
    let L : Path e₀ e₀ := (α.trans Γ).trans α.symm
    have hL : Path.Homotopic.Quotient.mk L = Path.Homotopic.Quotient.refl e₀ :=
      Path.Homotopic.Quotient.eq.mpr (loop_e0_null L)
    simp only [L, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hL
    exact Path.Homotopic.Quotient.eq.mp (conj_eq_refl (.mk α) (.mk Γ) hL)
  exact ⟨E, instTopE, p, cov, hE_sc⟩

end Week12UniversalMathlib

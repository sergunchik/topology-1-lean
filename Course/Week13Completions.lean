/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 13: the chains of a subspace, and the Mayer–Vietoris sequence

This file completes statements of week 13 of the book, on the singular chains of week 9
(`Week09Homology.Singular`), written for the chains `C_n(U)` of the SUBSPACE `U ⊆ X`, that is,
the free abelian group on the maps `Δⁿ → U` (`Chain ↥U n`).

* The chains of a subspace are the chains of `X` supported in it. Composing a simplex of `U` with
  the inclusion `U → X` gives an injective chain map `C_*(U) → C_*(X)` (`chainMap_injective`,
  `chainMap_bd`), whose image is exactly the chains all of whose simplices lie in `U`
  (`range_chainMap_incl`). So `Week13MayerVietoris`, which worked with the chains of `X`
  supported in `U` (`Finsupp.supported`), speaks about the chains of the space `U` after all
  (`chainEquiv`).
* With it, the short exact sequence of chain complexes `0 → C_n(U ∩ V) → C_n(U) ⊕ C_n(V) →
  C^𝒰_n(X) → 0`, `φ(c) = (c, -c)`, `ψ(a, b) = a + b`, is proved for the chains of the subspaces
  (`lem:mv-ses`, `mv_ses_subspace`), by transport of `Week13MayerVietoris.mv_short_exact_complexes`
  along `chainEquiv`; and a cycle of `W₁` that bounds in `W = ⋃ Wₘ` bounds in some `Wₘ`, all four
  being spaces (`lem:compact-support`, `compact_support_subspace`), by transport of
  `Week13Chains.compact_support`.
* The Mayer–Vietoris sequence (`thm:mayer-vietoris`, `mayer_vietoris`) is proved from that short
  exact sequence by the zigzag lemma, as the book does. The zigzag lemma of week 9
  (`Week09Homology.zigzag_exact`) is for complexes indexed by `ℤ`; the chains are indexed by
  `ℕ`, so they are extended by zero (`Ext`), and `zigzag_nat` is the zigzag lemma for
  `ℕ`-indexed complexes, with degree `0` (where every chain is a cycle) treated by hand.
  The homology of `C(U) ⊕ C(V)` is `H(U) ⊕ H(V)` (`prodEquiv`, `mvEL`).

Departures from the book. The book's `U`, `V` are open with `X = U ∪ V`, and the `Wₘ` are open;
the first theorem needs neither (arbitrary subsets `U`, `V` of `X`, and `C^𝒰_n(X)` is the chains
of `X` on simplices in `U` or in `V`), the second needs the `Wₘ` open and nested only. The
families are indexed from `0`. The Mayer–Vietoris sequence takes the small chains theorem
(`thm:small-chains`, a cited theorem of the book, proved neither there nor here) as the hypothesis
`hsmall`, so the label is claimed only in part; its clause on reduced homology is not stated; and
`U`, `V` are arbitrary subsets, not necessarily open or covering `X`.

New to Lean? Read `Course/README.md` first.
-/
import Mathlib
import Course.Week09Homology
import Course.Week13MayerVietoris
import Course.Week13Chains

namespace Week13Completions

open Week09Homology.Singular Week13MayerVietoris Week13Chains

/-! ## Transport along isomorphisms

Exactness is a statement about subspaces `range f = ker g`; it does not change if the three
groups are replaced by isomorphic ones along maps that commute with `f` and `g`. -/

section Transport

variable {R : Type*} [Ring R] {A B C A' B' C' : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C']
  [Module R C']

/-- If `f' ∘ eA = eB ∘ f` and `f'` is injective, for isomorphisms `eA`, `eB`, then `f` is
injective. -/
theorem inj_transport (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') (f : A →ₗ[R] B) (f' : A' →ₗ[R] B')
    (hf : f' ∘ₗ eA.toLinearMap = eB.toLinearMap ∘ₗ f) (h : Function.Injective f') :
    Function.Injective f := by
  intro a b hab
  have key : ∀ x, f' (eA x) = eB (f x) := fun x => LinearMap.congr_fun hf x
  apply eA.injective
  apply h
  rw [key, key, hab]

/-- If `g' ∘ eB = eC ∘ g` and `g'` is onto, for isomorphisms `eB`, `eC`, then `g` is onto. -/
theorem surj_transport (eB : B ≃ₗ[R] B') (eC : C ≃ₗ[R] C') (g : B →ₗ[R] C) (g' : B' →ₗ[R] C')
    (hg : g' ∘ₗ eB.toLinearMap = eC.toLinearMap ∘ₗ g) (h : Function.Surjective g') :
    Function.Surjective g := by
  intro c
  obtain ⟨b', hb'⟩ := h (eC c)
  refine ⟨eB.symm b', eC.injective ?_⟩
  have key : g' (eB (eB.symm b')) = eC (g (eB.symm b')) := LinearMap.congr_fun hg _
  rw [← key, LinearEquiv.apply_symm_apply, hb']

/-- If `f' ∘ eA = eB ∘ f` and `g' ∘ eB = eC ∘ g` for isomorphisms `eA`, `eB`, `eC`, and
`im f' = ker g'`, then `im f = ker g`. -/
theorem exact_transport (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') (eC : C ≃ₗ[R] C')
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (hf : f' ∘ₗ eA.toLinearMap = eB.toLinearMap ∘ₗ f)
    (hg : g' ∘ₗ eB.toLinearMap = eC.toLinearMap ∘ₗ g)
    (h : LinearMap.range f' = LinearMap.ker g') : LinearMap.range f = LinearMap.ker g := by
  have kf : ∀ x, f' (eA x) = eB (f x) := fun x => LinearMap.congr_fun hf x
  have kg : ∀ x, g' (eB x) = eC (g x) := fun x => LinearMap.congr_fun hg x
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    have h1 : eB (f a) ∈ LinearMap.range f' := ⟨eA a, kf a⟩
    rw [h, LinearMap.mem_ker, kg] at h1
    exact eC.map_eq_zero_iff.mp h1
  · intro hx
    have h1 : eB x ∈ LinearMap.ker g' := by
      rw [LinearMap.mem_ker, kg, LinearMap.mem_ker.mp hx, map_zero]
    rw [← h] at h1
    obtain ⟨a', ha'⟩ := h1
    refine ⟨eA.symm a', eB.injective ?_⟩
    rw [← kf, LinearEquiv.apply_symm_apply, ha']


/-- Exactness transported along comparison maps that are only functions: `eA : A → A'` is onto,
`eB : B → B'` and `eC : C' → C` are injective with `eC 0 = 0`, the squares commute
(`f' (eA x) = eB (f x)`, `eC (g' (eB x)) = g x`), and `f', g'` are exact; then `f, g` are exact. -/
theorem exact_fun {A B C A' B' C' : Type*} [Zero C] [Zero C']
    (eA : A → A') (eB : B → B') (eC : C' → C) (f : A → B) (g : B → C) (f' : A' → B')
    (g' : B' → C') (hA : Function.Surjective eA) (hB : Function.Injective eB)
    (hC : Function.Injective eC) (hC0 : eC 0 = 0) (hf : ∀ x, f' (eA x) = eB (f x))
    (hg : ∀ x, eC (g' (eB x)) = g x) (h : ∀ y', (∃ x', f' x' = y') ↔ g' y' = 0) :
    ∀ y, (∃ x, f x = y) ↔ g y = 0 := by
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    have h1 := (h (f' (eA x))).mp ⟨eA x, rfl⟩
    rw [hf x] at h1
    rw [← hg, h1, hC0]
  · intro hy
    have h1 : g' (eB y) = 0 := by
      apply hC
      rw [hg, hy, hC0]
    obtain ⟨x', hx'⟩ := (h _).mpr h1
    obtain ⟨x, rfl⟩ := hA x'
    exact ⟨x, hB (by rw [← hf, hx'])⟩

end Transport

/-! ## The chains of a subspace (`lem:mv-ses`, `lem:compact-support`)

For `U ⊆ X` the singular chains of the space `U` are `Chain ↥U n = (C(Δⁿ, ↥U) →₀ ℤ)`. -/

section Subspace

variable {X : Type*} [TopologicalSpace X]

/-- The inclusion `U → X` of a subspace, as a continuous map. -/
def incl (U : Set X) : C(↥U, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion `U → V` of a subspace in a bigger subspace, for `U ⊆ V`. -/
def inclSub {U V : Set X} (h : U ⊆ V) : C(↥U, ↥V) := ⟨Set.inclusion h, continuous_inclusion h⟩

/-- `U → V → X` is the inclusion `U → X`. -/
theorem incl_comp_inclSub {U V : Set X} (h : U ⊆ V) : (incl V).comp (inclSub h) = incl U := rfl

/-- The chain map of a composite is the composite of the chain maps: `(g f)_# = g_# f_#`. -/
theorem chainMap_comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    chainMap (g.comp f) n = chainMap g n ∘ₗ chainMap f n := by
  have h : (fun σ : C(Simplex n, X) => (g.comp f).comp σ) =
      (fun τ : C(Simplex n, Y) => g.comp τ) ∘ (fun σ : C(Simplex n, X) => f.comp σ) := by
    funext σ
    exact ContinuousMap.comp_assoc g f σ
  simp only [chainMap, h, Finsupp.lmapDomain_comp]

/-- If `f` is injective, so is `f_# : C_n(X) → C_n(Y)`: a chain is a unique combination of
simplices, and `f ∘ σ = f ∘ τ` gives `σ = τ`. -/
theorem chainMap_injective {Y : Type*} [TopologicalSpace Y] (f : C(X, Y))
    (hf : Function.Injective f) (n : ℕ) : Function.Injective (chainMap f n) := by
  have hinj : Function.Injective (fun σ : C(Simplex n, X) => f.comp σ) := by
    intro σ τ h
    ext t : 1
    exact hf (congrArg (fun g : C(Simplex n, Y) => g t) h)
  intro a b hab
  exact Finsupp.mapDomain_injective hinj hab

/-- The simplices of `X` that lie in `U` are the simplices of the space `U`, pushed into `X`:
a map `Δⁿ → X` with image in `U` is a map `Δⁿ → U`. -/
theorem simplices_eq_range (U : Set X) (n : ℕ) :
    simplices U n = Set.range (fun σ : C(Simplex n, ↥U) => (incl U).comp σ) := by
  ext τ
  constructor
  · intro h
    exact ⟨⟨fun t => ⟨τ t, h ⟨t, rfl⟩⟩, τ.continuous.subtype_mk _⟩, rfl⟩
  · rintro ⟨σ, rfl⟩ _ ⟨t, rfl⟩
    exact (σ t).2

/-- The image of `C_n(U) → C_n(X)` is exactly the chains of `X` all of whose simplices lie in
`U` (`Finsupp.supported`, the model of `Week13MayerVietoris`): the image of the free group on
`C(Δⁿ, U)` is the free group on the image of that set of simplices. -/
theorem range_chainMap_incl (U : Set X) (n : ℕ) :
    LinearMap.range (chainMap (incl U) n) = chains U n := by
  have h := Finsupp.lmapDomain_supported ℤ ℤ
    (fun σ : C(Simplex n, ↥U) => (incl U).comp σ) Set.univ
  rw [Finsupp.supported_univ, Submodule.map_top, Set.image_univ, ← simplices_eq_range] at h
  exact h

/-- A chain of the space `U`, pushed into `X`, is supported in `U`. -/
theorem chainMap_incl_mem (U : Set X) (n : ℕ) (c : Chain ↥U n) :
    chainMap (incl U) n c ∈ chains U n := by
  rw [← range_chainMap_incl]
  exact LinearMap.mem_range_self _ c

/-- The chains of the space `U` are the chains of `X` supported in `U`: the map induced by the
inclusion `U → X` is an isomorphism `C_n(U) ≅ C_n(X)_U` onto the model of
`Week13MayerVietoris` (`chains U n`). -/
noncomputable def chainEquiv (U : Set X) (n : ℕ) : Chain ↥U n ≃ₗ[ℤ] chains U n :=
  LinearEquiv.ofBijective
    ((chainMap (incl U) n).codRestrict (chains U n) (chainMap_incl_mem U n))
    ⟨fun a b h => chainMap_injective (incl U) (fun x y hxy => Subtype.ext hxy) n
        (congrArg Subtype.val h),
     fun z => by
       have hz : (z : Chain X n) ∈ LinearMap.range (chainMap (incl U) n) := by
         rw [range_chainMap_incl]; exact z.2
       obtain ⟨c, hc⟩ := hz
       exact ⟨c, Subtype.ext hc⟩⟩

/-- `chainEquiv` is `f_#` for the inclusion `f : U → X`, read in `C(X)` (no label). -/
theorem chainEquiv_apply (U : Set X) (n : ℕ) (c : Chain ↥U n) :
    ((chainEquiv U n c : chains U n) : Chain X n) = chainMap (incl U) n c := rfl

/-- The boundary of `C_{n+1}(U) ⊕ C_{n+1}(V)`: `∂ (a, b) = (∂ a, ∂ b)`. -/
noncomputable def bdProd (U V : Set X) (n : ℕ) :
    Chain ↥U (n + 1) × Chain ↥V (n + 1) →ₗ[ℤ] Chain ↥U n × Chain ↥V n :=
  (bd ↥U n).prodMap (bd ↥V n)

/-- `φ(c) = (c, -c) : C_n(U ∩ V) → C_n(U) ⊕ C_n(V)`, for the chains of the subspaces: `c` is
pushed along the inclusions `U ∩ V → U` and `U ∩ V → V`. -/
noncomputable def phiSub (U V : Set X) (n : ℕ) :
    Chain ↥(U ∩ V) n →ₗ[ℤ] Chain ↥U n × Chain ↥V n :=
  (chainMap (inclSub (Set.inter_subset_left : U ∩ V ⊆ U)) n).prod
    (-(chainMap (inclSub (Set.inter_subset_right : U ∩ V ⊆ V)) n))

/-- `ψ(a, b) = a + b : C_n(U) ⊕ C_n(V) → C^𝒰_n(X)`, for the chains of the subspaces: `a` and `b`
are pushed into `X` along the inclusions `U → X`, `V → X`, and the sum is a chain of simplices
each in `U` or in `V`. -/
noncomputable def psiSub (U V : Set X) (n : ℕ) :
    Chain ↥U n × Chain ↥V n →ₗ[ℤ] smallChains U V n :=
  ((chainMap (incl U) n).coprod (chainMap (incl V) n)).codRestrict (smallChains U V n) (by
    rintro ⟨a, b⟩
    rw [LinearMap.coprod_apply]
    exact Submodule.add_mem _
      (Finsupp.supported_mono Set.subset_union_left (chainMap_incl_mem U n a))
      (Finsupp.supported_mono Set.subset_union_right (chainMap_incl_mem V n b)))

/-- `ψ(a, b) = a + b`, read in `C(X)`: the underlying chain of `ψ(a, b)` is the sum of the pushed
forward chains (no label). -/
theorem psiSub_coe (U V : Set X) (n : ℕ) (a : Chain ↥U n) (b : Chain ↥V n) :
    ((psiSub U V n (a, b) : smallChains U V n) : Chain X n) =
      chainMap (incl U) n a + chainMap (incl V) n b := rfl

/-- `φ` commutes with `∂` (the first square of `lem:mv-ses`). -/
theorem phiSub_comm (U V : Set X) (n : ℕ) :
    bdProd U V n ∘ₗ phiSub U V (n + 1) = phiSub U V n ∘ₗ bd ↥(U ∩ V) n := by
  apply LinearMap.ext
  intro c
  apply Prod.ext
  · exact LinearMap.congr_fun (chainMap_bd (inclSub (Set.inter_subset_left : U ∩ V ⊆ U)) n) c
  · have h := LinearMap.congr_fun
      (chainMap_bd (inclSub (Set.inter_subset_right : U ∩ V ⊆ V)) n) c
    simp only [LinearMap.comp_apply] at h
    change bd ↥V n (-(chainMap (inclSub (Set.inter_subset_right : U ∩ V ⊆ V)) (n + 1) c)) =
      -(chainMap (inclSub (Set.inter_subset_right : U ∩ V ⊆ V)) n (bd ↥(U ∩ V) n c))
    rw [map_neg, h]

/-- `ψ` commutes with `∂` (the second square of `lem:mv-ses`). -/
theorem psiSub_comm (U V : Set X) (n : ℕ) :
    bdSmall U V n ∘ₗ psiSub U V (n + 1) = psiSub U V n ∘ₗ bdProd U V n := by
  apply LinearMap.ext
  rintro ⟨a, b⟩
  apply Subtype.ext
  have ha := LinearMap.congr_fun (chainMap_bd (incl U) n) a
  have hb := LinearMap.congr_fun (chainMap_bd (incl V) n) b
  simp only [LinearMap.comp_apply] at ha hb
  change bd X n (chainMap (incl U) (n + 1) a + chainMap (incl V) (n + 1) b) =
    chainMap (incl U) n (bd ↥U n a) + chainMap (incl V) n (bd ↥V n b)
  rw [map_add, ha, hb]

/-- `∂ ∂ = 0` on the small chains `C^𝒰(X)`, from `∂ ∂ = 0` on `C(X)` (`Singular.bd_bd`). -/
theorem bdSmall_bdSmall (U V : Set X) (n : ℕ) :
    bdSmall U V n ∘ₗ bdSmall U V (n + 1) = 0 := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact LinearMap.congr_fun (bd_bd X n) c

/-- `∂ ∂ = 0` on `C(U) ⊕ C(V)`, from `∂ ∂ = 0` on each (`Singular.bd_bd`). -/
theorem bdProd_bdProd (U V : Set X) (n : ℕ) :
    bdProd U V n ∘ₗ bdProd U V (n + 1) = 0 := by
  apply LinearMap.ext
  rintro ⟨a, b⟩
  apply Prod.ext
  · exact LinearMap.congr_fun (bd_bd ↥U n) a
  · exact LinearMap.congr_fun (bd_bd ↥V n) b

/-- **The Mayer–Vietoris short exact sequence of chain complexes** (`lem:mv-ses`): the sequence
`0 → C_n(U ∩ V) → C_n(U) ⊕ C_n(V) → C^𝒰_n(X) → 0`, `φ(c) = (c, -c)`, `ψ(a, b) = a + b`, of the
singular chains of the SUBSPACES `U ∩ V`, `U`, `V`, is exact in every degree `n` (`φ` injective,
`im φ = ker ψ`, `ψ` onto), `φ` and `ψ` commute with `∂`, and the three rows are chain complexes
(`∂ ∂ = 0`); that is, it is a short exact sequence of chain complexes (`def:exact`). It is
`Week13MayerVietoris.mv_short_exact_complexes`, transported along the isomorphisms `chainEquiv`
between the chains of the space `U` and the chains of `X` supported in `U`: the squares commute
because `U ∩ V → U → X` is the inclusion `U ∩ V → X` (`chainMap_comp`). The book's hypotheses
(`U`, `V` open, `X = U ∪ V`) are not needed. -/
theorem mv_ses_subspace (U V : Set X) :
    (∀ n : ℕ, Function.Injective (phiSub U V n) ∧
        LinearMap.range (phiSub U V n) = LinearMap.ker (psiSub U V n) ∧
        Function.Surjective (psiSub U V n)) ∧
      (∀ n : ℕ, bdProd U V n ∘ₗ phiSub U V (n + 1) = phiSub U V n ∘ₗ bd ↥(U ∩ V) n ∧
        bdSmall U V n ∘ₗ psiSub U V (n + 1) = psiSub U V n ∘ₗ bdProd U V n) ∧
      (∀ n : ℕ, bd ↥(U ∩ V) n ∘ₗ bd ↥(U ∩ V) (n + 1) = 0 ∧
        bdProd U V n ∘ₗ bdProd U V (n + 1) = 0 ∧
        bdSmall U V n ∘ₗ bdSmall U V (n + 1) = 0) := by
  refine ⟨fun n => ?_, fun n => ⟨phiSub_comm U V n, psiSub_comm U V n⟩,
    fun n => ⟨bd_bd _ n, bdProd_bdProd U V n, bdSmall_bdSmall U V n⟩⟩
  obtain ⟨hinj, hex, hsurj⟩ := (mv_short_exact_complexes U V).1 n
  -- the three isomorphisms `chainEquiv`, and the two commuting squares
  have hf : phiC U V n ∘ₗ (chainEquiv (U ∩ V) n).toLinearMap =
      ((chainEquiv U n).prodCongr (chainEquiv V n)).toLinearMap ∘ₗ phiSub U V n := by
    apply LinearMap.ext
    intro c
    have h1 := LinearMap.congr_fun (chainMap_comp (inclSub (Set.inter_subset_left : U ∩ V ⊆ U))
      (incl U) n) c
    have h2 := LinearMap.congr_fun (chainMap_comp (inclSub (Set.inter_subset_right : U ∩ V ⊆ V))
      (incl V) n) c
    rw [incl_comp_inclSub] at h1 h2
    simp only [LinearMap.comp_apply] at h1 h2
    apply Prod.ext
    · apply Subtype.ext
      exact h1
    · apply Subtype.ext
      change -(chainMap (incl (U ∩ V)) n c) = chainMap (incl V) n (-(chainMap _ n c))
      rw [map_neg, ← h2]
  have hg : psiC U V n ∘ₗ ((chainEquiv U n).prodCongr (chainEquiv V n)).toLinearMap =
      (LinearEquiv.refl ℤ (smallChains U V n)).toLinearMap ∘ₗ psiSub U V n := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    apply Subtype.ext
    rfl
  exact ⟨inj_transport _ _ _ _ hf hinj,
    exact_transport _ _ _ _ _ _ _ hf hg hex,
    surj_transport _ _ _ _ hg hsurj⟩

/-- **Compact supports** (`lem:compact-support`): let `W 0 ⊆ W 1 ⊆ ⋯` be open subsets of a space
`X` (the book's `W₁ ⊆ W₂ ⊆ ⋯`, indexed from `0`), with union `W = ⋃ m, W m`, all regarded as
spaces. If a cycle `z` of `W 0` (a chain of the space `W 0`, `∂ z = 0` in positive degrees, any
chain in degree `0`: `Week13Chains.cycles`) is a boundary in `W`, `z = ∂ c` with `c` a chain of
the space `W`, then it is a boundary in some `W m`, `z = ∂ c'` with `c'` a chain of the space
`W m` (`z` being pushed along the inclusions `W 0 → W` and `W 0 → W m`). It is
`Week13Chains.compact_support`, transported along `chainEquiv` (the chains of the space `U` are
the chains of `X` supported in `U`): the support of `c` is finite and the image of each simplex
is compact, so it lies in one `W m`. -/
theorem compact_support_subspace (W : ℕ → Set X) (hmono : Monotone W)
    (hopen : ∀ m, IsOpen (W m)) (n : ℕ) (z : Chain ↥(W 0) n) (hz : z ∈ cycles ↥(W 0) n)
    (h : ∃ c : Chain ↥(⋃ m, W m) (n + 1), bd ↥(⋃ m, W m) n c =
      chainMap (inclSub (Set.subset_iUnion W 0)) n z) :
    ∃ m, ∃ c : Chain ↥(W m) (n + 1),
      bd ↥(W m) n c = chainMap (inclSub (hmono (Nat.zero_le m))) n z := by
  have _ := hz
  obtain ⟨c, hc⟩ := h
  -- push `c` into `X`: it is a chain of `X` supported in `W`, and `∂` of it is `z` pushed into `X`
  have hz' : bd X n (chainMap (incl (⋃ m, W m)) (n + 1) c) = chainMap (incl (W 0)) n z := by
    have h1 := LinearMap.congr_fun (chainMap_bd (incl (⋃ m, W m)) n) c
    have h2 := LinearMap.congr_fun (chainMap_comp (inclSub (Set.subset_iUnion W 0))
      (incl (⋃ m, W m)) n) z
    rw [incl_comp_inclSub] at h2
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, hc, ← h2]
  obtain ⟨m, c', hc', hbd⟩ := compact_support W hmono hopen n (chainMap (incl (W 0)) n z)
    ⟨chainMap (incl (⋃ m, W m)) (n + 1) c, chainMap_incl_mem _ _ c, hz'⟩
  -- the chain `c'` of `X` supported in `W m` is a chain of the space `W m`
  obtain ⟨d, rfl⟩ : c' ∈ LinearMap.range (chainMap (incl (W m)) (n + 1)) := by
    rw [range_chainMap_incl]; exact hc'
  refine ⟨m, d, chainMap_injective (incl (W m)) (fun x y hxy => Subtype.ext hxy) n ?_⟩
  have h1 := LinearMap.congr_fun (chainMap_bd (incl (W m)) n) d
  have h2 := LinearMap.congr_fun (chainMap_comp (inclSub (hmono (Nat.zero_le m)))
    (incl (W m)) n) z
  rw [incl_comp_inclSub] at h2
  simp only [LinearMap.comp_apply] at h1 h2
  rw [← h2, ← hbd, ← h1]

end Subspace

/-! ## Complexes indexed by `ℕ`, and the zigzag lemma for them

The zigzag lemma of week 9 (`Week09Homology.zigzag_exact`) is for complexes indexed by `ℤ`; the
singular chains start in degree `0`. A complex `K` indexed by `ℕ`, with `d n : K (n+1) → K n`, is
extended by zero (`Ext K`, `extD`) to one indexed by `ℤ`, where the zigzag lemma applies. Its
homology `NH d k` is the cycles modulo the boundaries of `K k`, where in degree `0` every element
is a cycle (as for `Week13Chains.homology`). -/

section Generic

universe u v w

variable {R : Type*} [Ring R]

/-- The extension by zero to `ℤ` of a family `K : ℕ → Type`: `K m` in degree `m ≥ 0`, and the
zero group in degrees `< 0`. -/
def Ext (K : ℕ → Type u) : ℤ → Type u
  | .ofNat m => K m
  | .negSucc _ => PUnit.{u + 1}

section ExtDefs

variable {K : ℕ → Type u} {L : ℕ → Type v} [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)]
  [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]

/-- The extension by zero `Ext K` is an abelian group in every degree (`0` below degree `0`). -/
instance instExtAddCommGroup (n : ℤ) : AddCommGroup (Ext K n) := by
  cases n with
  | ofNat m => exact (inferInstance : AddCommGroup (K m))
  | negSucc m => exact (inferInstance : AddCommGroup PUnit.{u + 1})

/-- The extension by zero `Ext K` is an `R`-module in every degree. -/
instance instExtModule (n : ℤ) : Module R (Ext K n) := by
  cases n with
  | ofNat m => exact (inferInstance : Module R (K m))
  | negSucc m => exact (inferInstance : Module R PUnit.{u + 1})

/-- The extension by zero has only one element in the negative degrees. -/
instance instExtSubsingleton (m : ℕ) : Subsingleton (Ext K (Int.negSucc m)) :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- The differential of the extension by zero: `d m` in degree `m ≥ 0`, and `0` below. -/
def extD (d : ∀ n, K (n + 1) →ₗ[R] K n) : ∀ n : ℤ, Ext K (n + 1) →ₗ[R] Ext K n
  | .ofNat m => d m
  | .negSucc _ => 0

/-- A family of maps `K n → L n` extended by zero. -/
def extMap (f : ∀ n, K n →ₗ[R] L n) : ∀ n : ℤ, Ext K n →ₗ[R] Ext L n
  | .ofNat m => f m
  | .negSucc _ => 0

/-- `d ∘ d = 0` for the extension by zero `extD d` of a complex `d`. -/
theorem extD_extD (d : ∀ n, K (n + 1) →ₗ[R] K n) (hd : ∀ n, d n ∘ₗ d (n + 1) = 0) (n : ℤ) :
    extD d n ∘ₗ extD d (n + 1) = 0 := by
  cases n with
  | ofNat m => exact hd m
  | negSucc m => exact LinearMap.zero_comp _

/-- A chain map `f` stays a chain map for the extensions by zero `extMap f`, `extD`. -/
theorem extMap_comm {dK : ∀ n, K (n + 1) →ₗ[R] K n} {dL : ∀ n, L (n + 1) →ₗ[R] L n}
    {f : ∀ n, K n →ₗ[R] L n} (hf : ∀ n, dL n ∘ₗ f (n + 1) = f n ∘ₗ dK n) (n : ℤ) :
    extD dL n ∘ₗ extMap f (n + 1) = extMap f n ∘ₗ extD dK n := by
  cases n with
  | ofNat m => exact hf m
  | negSucc m => exact (LinearMap.zero_comp _).trans (LinearMap.zero_comp _).symm

end ExtDefs

variable {K : ℕ → Type u} [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)]
  {L : ℕ → Type v} [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
  {M : ℕ → Type w} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]

/-- The cycles of `K k`: everything in degree `0`, and `ker (d (k-1))` in degree `k ≥ 1`. -/
def cyc (d : ∀ n, K (n + 1) →ₗ[R] K n) : (k : ℕ) → Submodule R (K k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (d k)

/-- The homology of the complex `(K, d)` in degree `k`: the cycles modulo the boundaries
`im (d k)`. -/
abbrev NH (d : ∀ n, K (n + 1) →ₗ[R] K n) (k : ℕ) : Type _ :=
  ↥(cyc d k) ⧸ (LinearMap.range (d k)).comap (cyc d k).subtype

/-- A chain map `f` takes cycles to cycles: `x ∈ cyc dK k` gives `f k x ∈ cyc dL k`. -/
theorem cyc_map {dK : ∀ n, K (n + 1) →ₗ[R] K n} {dL : ∀ n, L (n + 1) →ₗ[R] L n}
    {f : ∀ n, K n →ₗ[R] L n} (hf : ∀ n, dL n ∘ₗ f (n + 1) = f n ∘ₗ dK n) (k : ℕ) (x : K k)
    (hx : x ∈ cyc dK k) : f k x ∈ cyc dL k := by
  cases k with
  | zero => exact Submodule.mem_top
  | succ k =>
    have h := LinearMap.congr_fun (hf k) x
    have hx' : dK k x = 0 := hx
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx', map_zero] at h
    exact h

/-- The map `f_*` on homology induced by a chain map `f`: `f_* [z] = [f z]`. -/
noncomputable def NHmap {dK : ∀ n, K (n + 1) →ₗ[R] K n} {dL : ∀ n, L (n + 1) →ₗ[R] L n}
    {f : ∀ n, K n →ₗ[R] L n} (hf : ∀ n, dL n ∘ₗ f (n + 1) = f n ∘ₗ dK n) (k : ℕ) :
    NH dK k →ₗ[R] NH dL k :=
  Submodule.mapQ _ _ ((f k).restrict (fun x hx => cyc_map hf k x hx)) (by
    intro x hx
    obtain ⟨w, hw⟩ := hx
    refine ⟨f (k + 1) w, ?_⟩
    have h := LinearMap.congr_fun (hf k) w
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
    exact h.trans (congrArg (f k) hw))

/-- `f_* [x] = [f x]`, by definition, for a cycle `x` of degree `k`. -/
theorem NHmap_mk {dK : ∀ n, K (n + 1) →ₗ[R] K n} {dL : ∀ n, L (n + 1) →ₗ[R] L n}
    {f : ∀ n, K n →ₗ[R] L n} (hf : ∀ n, dL n ∘ₗ f (n + 1) = f n ∘ₗ dK n) (k : ℕ)
    (x : cyc dK k) :
    NHmap hf k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f k x, cyc_map hf k x x.2⟩ := rfl

/-- In degree `0` the homology `NH d 0` is the homology at degree `0` of the extension by zero
(`ker` of the zero map to `0` is everything). -/
noncomputable def nh0Equiv (d : ∀ n, K (n + 1) →ₗ[R] K n) :
    NH d 0 ≃ₗ[R] Week09Homology.H (extD d (Int.negSucc 0 + 1)) (extD d (Int.negSucc 0)) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _
      (LinearMap.restrict (LinearMap.id (R := R) (M := K 0)) (p := cyc d 0)
        (q := LinearMap.ker (extD d (Int.negSucc 0)))
        (fun _ _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _))) (fun _ hx => hx))
    (Submodule.mapQ _ _
      (LinearMap.restrict (LinearMap.id (R := R) (M := K 0))
        (p := LinearMap.ker (extD d (Int.negSucc 0))) (q := cyc d 0)
        (fun _ _ => Submodule.mem_top)) (fun _ hx => hx))
    (LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun _ => rfl)
    (LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun _ => rfl)

/-- `f_* [x] = [y]` for cycles `x`, `y` with `y = f x`. -/
theorem NHmap_cls {dK : ∀ n, K (n + 1) →ₗ[R] K n} {dL : ∀ n, L (n + 1) →ₗ[R] L n}
    {f : ∀ n, K n →ₗ[R] L n} (hf : ∀ n, dL n ∘ₗ f (n + 1) = f n ∘ₗ dK n) (k : ℕ)
    (x : cyc dK k) (y : cyc dL k) (hxy : (y : L k) = f k x) :
    NHmap hf k (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  have h : y = ⟨f k x, cyc_map hf k x x.2⟩ := Subtype.ext hxy
  subst h
  rfl

/-- `f_*` in degree `0`, read in the homology of the extension by zero: `nh0Map f` is
`f_* : H_0(K) → H_0(L)` carried over by `nh0Equiv`. -/
noncomputable def nh0Map {dK : ∀ n, K (n + 1) →ₗ[R] K n} {dL : ∀ n, L (n + 1) →ₗ[R] L n}
    {f : ∀ n, K n →ₗ[R] L n} (hf : ∀ n, dL n ∘ₗ f (n + 1) = f n ∘ₗ dK n) :
    Week09Homology.H (extD dK (Int.negSucc 0 + 1)) (extD dK (Int.negSucc 0)) →ₗ[R]
      Week09Homology.H (extD dL (Int.negSucc 0 + 1)) (extD dL (Int.negSucc 0)) :=
  (nh0Equiv dL).toLinearMap ∘ₗ NHmap hf 0 ∘ₗ (nh0Equiv dK).symm.toLinearMap

/-- `nh0Map` is `NHmap` in degree `0` conjugated by the equivalences `nh0Equiv`. -/
theorem nh0Map_comp {dK : ∀ n, K (n + 1) →ₗ[R] K n} {dL : ∀ n, L (n + 1) →ₗ[R] L n}
    {f : ∀ n, K n →ₗ[R] L n} (hf : ∀ n, dL n ∘ₗ f (n + 1) = f n ∘ₗ dK n) :
    nh0Map hf ∘ₗ (nh0Equiv dK).toLinearMap = (nh0Equiv dL).toLinearMap ∘ₗ NHmap hf 0 := by
  apply LinearMap.ext
  intro x
  simp [nh0Map]

/-- `nh0Map f` sends the class of `x` to the class of `y` when `y = f x` (degree `0`). -/
theorem nh0_conj {dK : ∀ n, K (n + 1) →ₗ[R] K n} {dL : ∀ n, L (n + 1) →ₗ[R] L n}
    {f : ∀ n, K n →ₗ[R] L n} (hf : ∀ n, dL n ∘ₗ f (n + 1) = f n ∘ₗ dK n)
    (x : LinearMap.ker (extD dK (Int.negSucc 0))) (y : LinearMap.ker (extD dL (Int.negSucc 0)))
    (hxy : (y : Ext L (Int.negSucc 0 + 1)) = f 0 x.1) :
    nh0Map hf (Week09Homology.cls _ _ x) = Week09Homology.cls _ _ y := by
  have h : y = ⟨f 0 x.1, LinearMap.mem_ker.mpr (Subsingleton.elim _ _)⟩ := Subtype.ext hxy
  subst h
  rfl

/-- A homology group `H d₁ d₀` of a subsingleton middle term is a subsingleton. -/
instance instHSubsingleton {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (d₁ : A →ₗ[R] B) (d₀ : B →ₗ[R] C)
    [Subsingleton B] : Subsingleton (Week09Homology.H d₁ d₀) :=
  ⟨fun a b => Submodule.Quotient.induction_on _ a fun x =>
    Submodule.Quotient.induction_on _ b fun y => by rw [Subsingleton.elim x y]⟩

set_option maxHeartbeats 1000000 in
/-- The zigzag lemma for complexes indexed by `ℕ`: for a short exact sequence of chain maps
`0 → K → L → M → 0`, there are connecting maps `δ k : H_{k+1}(M) → H_k(K)`, with
`δ [z] = [a]` whenever `j b = z` and `i a = ∂ b`, and the sequence
`⋯ → H_{k+1}(M) → H_k(K) → H_k(L) → H_k(M) → ⋯ → H_0(L) → H_0(M) → 0` is exact. It is
`Week09Homology.zigzag_exact` for the extensions by zero (`Ext`) of the three complexes; in degree
`0`, where the book's cycles are everything, `nh0Equiv` identifies the two homologies. -/
theorem zigzag_nat
    {dK : ∀ n, K (n + 1) →ₗ[R] K n} {dL : ∀ n, L (n + 1) →ₗ[R] L n}
    {dM : ∀ n, M (n + 1) →ₗ[R] M n}
    (hdK : ∀ n, dK n ∘ₗ dK (n + 1) = 0) (hdL : ∀ n, dL n ∘ₗ dL (n + 1) = 0)
    (hdM : ∀ n, dM n ∘ₗ dM (n + 1) = 0)
    {i : ∀ n, K n →ₗ[R] L n} {j : ∀ n, L n →ₗ[R] M n}
    (hi : ∀ n, dL n ∘ₗ i (n + 1) = i n ∘ₗ dK n) (hj : ∀ n, dM n ∘ₗ j (n + 1) = j n ∘ₗ dL n)
    (hinj : ∀ n, Function.Injective (i n))
    (hex : ∀ n, LinearMap.range (i n) = LinearMap.ker (j n))
    (hsurj : ∀ n, Function.Surjective (j n)) :
    ∃ δ : ∀ k : ℕ, NH dM (k + 1) →ₗ[R] NH dK k,
      (∀ (k : ℕ) (z : M (k + 1)) (hz : z ∈ cyc dM (k + 1)) (b : L (k + 1)) (a : K k)
          (ha : a ∈ cyc dK k), j (k + 1) b = z → i k a = dL k b →
          δ k (Submodule.Quotient.mk ⟨z, hz⟩) = Submodule.Quotient.mk ⟨a, ha⟩) ∧
      (∀ k, LinearMap.range (NHmap hi k) = LinearMap.ker (NHmap hj k)) ∧
      (∀ k, LinearMap.range (NHmap hj (k + 1)) = LinearMap.ker (δ k)) ∧
      Function.Surjective (NHmap hj 0) ∧
      (∀ k, LinearMap.range (δ k) = LinearMap.ker (NHmap hi k)) := by
  classical
  -- the extensions by zero are complexes, with the same chain maps, short exact in each degree
  have hinj' : ∀ n : ℤ, Function.Injective (extMap i n) := by
    intro n
    cases n with
    | ofNat m => exact hinj m
    | negSucc m => exact fun a b _ => Subsingleton.elim a b
  have hex' : ∀ n : ℤ, LinearMap.range (extMap i n) = LinearMap.ker (extMap j n) := by
    intro n
    cases n with
    | ofNat m => exact hex m
    | negSucc m =>
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hsurj' : ∀ n : ℤ, Function.Surjective (extMap j n) := by
    intro n
    cases n with
    | ofNat m => exact hsurj m
    | negSucc m => exact fun z => ⟨0, Subsingleton.elim _ _⟩
  have hdK' := extD_extD dK hdK
  have hdL' := extD_extD dL hdL
  have hdM' := extD_extD dM hdM
  have hi' := extMap_comm hi
  have hj' := extMap_comm hj
  have E : ∀ n : ℤ, ∃ δ : Week09Homology.H (extD dM (n + 1 + 1)) (extD dM (n + 1)) →ₗ[R]
      Week09Homology.H (extD dK (n + 1)) (extD dK n),
      ∀ (z : LinearMap.ker (extD dM (n + 1))) (b : Ext L (n + 1 + 1))
        (a : LinearMap.ker (extD dK n)),
        extMap j (n + 1 + 1) b = z → extMap i (n + 1) a = extD dL (n + 1) b →
          δ (Week09Homology.cls _ _ z) = Week09Homology.cls _ _ a := fun n =>
    (Week09Homology.connecting_map_exists_unique (extD dK) (extD dL) (extD dM) hdK' hdL' hdM'
      (extMap i) (extMap j) hi' hj' hinj' hex' hsurj' n).exists
  choose δ' hδ' using E
  -- degrees `m + 2 ≥ 2`
  have ZA : ∀ m : ℕ, LinearMap.range (NHmap hi (m + 2)) = LinearMap.ker (NHmap hj (m + 2)) ∧
      LinearMap.range (NHmap hj (m + 2)) = LinearMap.ker (δ' (Int.ofNat m)) ∧
      LinearMap.range (δ' (Int.ofNat m)) = LinearMap.ker (NHmap hi (m + 1)) := fun m =>
    Week09Homology.zigzag_exact (extD dK) (extD dL) (extD dM) hdK' hdL' hdM' (extMap i)
      (extMap j) hi' hj' hinj' hex' hsurj' (Int.ofNat m) (NHmap hi (m + 2)) (NHmap hj (m + 2))
      (δ' (Int.ofNat m)) (NHmap hi (m + 1))
      (fun x y h => NHmap_cls hi (m + 2) x y h) (fun x y h => NHmap_cls hj (m + 2) x y h)
      (hδ' (Int.ofNat m)) (fun x y h => NHmap_cls hi (m + 1) x y h)
  -- degree `1`, ending in degree `0`
  have ZB : LinearMap.range (NHmap hi 1) = LinearMap.ker (NHmap hj 1) ∧
      LinearMap.range (NHmap hj 1) = LinearMap.ker (δ' (Int.negSucc 0)) ∧
      LinearMap.range (δ' (Int.negSucc 0)) = LinearMap.ker (nh0Map hi) :=
    Week09Homology.zigzag_exact (extD dK) (extD dL) (extD dM) hdK' hdL' hdM' (extMap i)
      (extMap j) hi' hj' hinj' hex' hsurj' (Int.negSucc 0) (NHmap hi 1) (NHmap hj 1)
      (δ' (Int.negSucc 0)) (nh0Map hi)
      (fun x y h => NHmap_cls hi 1 x y h) (fun x y h => NHmap_cls hj 1 x y h)
      (hδ' (Int.negSucc 0)) (fun x y h => nh0_conj hi x y h)
  -- degree `0`, ending in the zero group of degree `-1`
  have : Subsingleton (Ext K (Int.negSucc 1 + 1)) := instExtSubsingleton 0
  have : Subsingleton (Ext L (Int.negSucc 1 + 1)) := instExtSubsingleton 0
  have ZC := Week09Homology.zigzag_exact (extD dK) (extD dL) (extD dM) hdK' hdL' hdM'
    (extMap i) (extMap j) hi' hj' hinj' hex' hsurj' (Int.negSucc 1) (nh0Map hi) (nh0Map hj) 0 0
    (fun x y h => nh0_conj hi x y h) (fun x y h => nh0_conj hj x y h)
    (fun z b a hb ha => Subsingleton.elim _ _) (fun x y h => Subsingleton.elim _ _)
  have hC1 : LinearMap.range (NHmap hi 0) = LinearMap.ker (NHmap hj 0) :=
    exact_transport (nh0Equiv dK) (nh0Equiv dL) (nh0Equiv dM) (NHmap hi 0) (NHmap hj 0)
      (nh0Map hi) (nh0Map hj) (nh0Map_comp hi) (nh0Map_comp hj) ZC.1
  have hC2 : Function.Surjective (NHmap hj 0) :=
    surj_transport (nh0Equiv dL) (nh0Equiv dM) (NHmap hj 0) (nh0Map hj) (nh0Map_comp hj) (by
      intro w
      have h := ZC.2.1
      rw [LinearMap.ker_zero] at h
      have hw : w ∈ LinearMap.range (nh0Map hj) := by rw [h]; trivial
      exact hw)
  -- the connecting maps; in degree `0` the equivalence `nh0Equiv` moves `δ'` to `NH dK 0`
  have hK0 : LinearMap.ker ((nh0Equiv dK).symm.toLinearMap ∘ₗ δ' (Int.negSucc 0)) =
      LinearMap.ker (δ' (Int.negSucc 0)) := LinearEquiv.ker_comp _ _
  have hR0 : LinearMap.range ((nh0Equiv dK).symm.toLinearMap ∘ₗ δ' (Int.negSucc 0)) =
      LinearMap.ker (NHmap hi 0) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have h : δ' (Int.negSucc 0) y ∈ LinearMap.range (δ' (Int.negSucc 0)) := ⟨y, rfl⟩
      rw [ZB.2.2, LinearMap.mem_ker] at h
      have h' : (nh0Equiv dL) (NHmap hi 0 ((nh0Equiv dK).symm (δ' (Int.negSucc 0) y))) = 0 := h
      exact LinearMap.mem_ker.mpr ((nh0Equiv dL).map_eq_zero_iff.mp h')
    · intro hx
      have h : (nh0Equiv dK) x ∈ LinearMap.ker (nh0Map hi) := by
        rw [LinearMap.mem_ker]
        have h' : (nh0Equiv dL) (NHmap hi 0 ((nh0Equiv dK).symm ((nh0Equiv dK) x))) = 0 := by
          rw [LinearEquiv.symm_apply_apply, LinearMap.mem_ker.mp hx, map_zero]
        exact h'
      rw [← ZB.2.2] at h
      obtain ⟨y, hy⟩ := h
      refine ⟨y, ?_⟩
      have h'' : (nh0Equiv dK).symm (δ' (Int.negSucc 0) y) = x := by
        rw [hy, LinearEquiv.symm_apply_apply]
      exact h''
  let δ : ∀ k : ℕ, NH dM (k + 1) →ₗ[R] NH dK k := fun k =>
    Nat.casesOn k (motive := fun k => NH dM (k + 1) →ₗ[R] NH dK k)
      ((nh0Equiv dK).symm.toLinearMap ∘ₗ δ' (Int.negSucc 0)) (fun m => δ' (Int.ofNat m))
  refine ⟨δ, ?_, ?_, ?_, hC2, ?_⟩
  · intro k z hz b a ha hb hia
    cases k with
    | zero =>
      have h := hδ' (Int.negSucc 0) ⟨z, hz⟩ b ⟨a, LinearMap.mem_ker.mpr (Subsingleton.elim _ _)⟩
        hb hia
      exact (congrArg (nh0Equiv dK).symm h).trans rfl
    | succ m => exact hδ' (Int.ofNat m) ⟨z, hz⟩ b ⟨a, ha⟩ hb hia
  · intro k
    rcases k with _ | _ | m
    · exact hC1
    · exact ZB.1
    · exact (ZA m).1
  · intro k
    rcases k with _ | m
    · exact ZB.2.1.trans hK0.symm
    · exact (ZA m).2.1
  · intro k
    rcases k with _ | m
    · exact hR0
    · exact (ZA m).2.2

/-! ### The homology of a product of complexes

`H_k(A ⊕ B) = H_k(A) ⊕ H_k(B)`: the isomorphism is `([z₁], [z₂]) ↦ [(z₁, 0)] + [(0, z₂)]`, with
inverse `[(z₁, z₂)] ↦ ([z₁], [z₂])`. It is needed because the zigzag lemma gives `H(C(U) ⊕ C(V))`
while the book has `H(U) ⊕ H(V)`. -/

section Product

variable {A : ℕ → Type u} {B : ℕ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
  (dA : ∀ n, A (n + 1) →ₗ[R] A n) (dB : ∀ n, B (n + 1) →ₗ[R] B n)

/-- The homology of the product complex `A ⊕ B` (with `∂ (a, b) = (∂ a, ∂ b)`) is the product of
the homologies: the map is `[(a, b)] ↦ ([a], [b])`. -/
noncomputable def prodEquiv (k : ℕ) :
    NH (K := fun n => A n × B n) (fun n => (dA n).prodMap (dB n)) k ≃ₗ[R]
      NH dA k × NH dB k :=
  LinearEquiv.ofLinearMap
    ((NHmap (K := fun n => A n × B n) (L := A) (dK := fun n => (dA n).prodMap (dB n)) (dL := dA)
        (f := fun n => LinearMap.fst R (A n) (B n)) (fun n => LinearMap.ext fun x => rfl) k).prod
      (NHmap (K := fun n => A n × B n) (L := B) (dK := fun n => (dA n).prodMap (dB n))
        (dL := dB) (f := fun n => LinearMap.snd R (A n) (B n))
        (fun n => LinearMap.ext fun x => rfl) k))
    ((NHmap (K := A) (L := fun n => A n × B n) (dK := dA)
        (dL := fun n => (dA n).prodMap (dB n)) (f := fun n => LinearMap.inl R (A n) (B n))
        (fun n => LinearMap.ext fun x => by simp) k).coprod
      (NHmap (K := B) (L := fun n => A n × B n) (dK := dB)
        (dL := fun n => (dA n).prodMap (dB n)) (f := fun n => LinearMap.inr R (A n) (B n))
        (fun n => LinearMap.ext fun x => by simp) k))
    (by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      refine Submodule.Quotient.induction_on _ x ?_
      intro x
      refine Submodule.Quotient.induction_on _ y ?_
      intro y
      obtain ⟨a, ha⟩ := x
      obtain ⟨b, hb⟩ := y
      apply Prod.ext
      · exact congrArg Submodule.Quotient.mk (Subtype.ext (add_zero a))
      · exact congrArg Submodule.Quotient.mk (Subtype.ext (zero_add b)))
    (by
      apply LinearMap.ext
      intro x
      refine Submodule.Quotient.induction_on _ x ?_
      rintro ⟨⟨a, b⟩, h⟩
      exact congrArg Submodule.Quotient.mk (Subtype.ext (Prod.ext (add_zero a) (zero_add b))))

end Product


end Generic

/-! ## The Mayer–Vietoris sequence (`thm:mayer-vietoris`)

The book's maps are `(i_*, -j_*) : H_n(U ∩ V) → H_n(U) ⊕ H_n(V)` and `k_* + l_* :
H_n(U) ⊕ H_n(V) → H_n(X)` (`mvPhi`, `mvPsi`). The zigzag lemma (`zigzag_nat`), applied to the
short exact sequence of `mv_ses_subspace`, gives the long exact sequence with `H_n(C^𝒰(X))` in
place of `H_n(X)` and `H_n(C(U) ⊕ C(V))` in place of `H_n(U) ⊕ H_n(V)`; `prodEquiv` and the small
chains theorem (`thm:small-chains`, a hypothesis here) replace one by the other. -/

section MayerVietoris

variable {X : Type*} [TopologicalSpace X]

/-- `H_k(Y)` of `Week13Chains.homology` is the homology `NH` of the complex `(C(Y), ∂)`; the two
differ only in how degree `0` is written. -/
noncomputable def homEquiv (Y : Type*) [TopologicalSpace Y] :
    ∀ k : ℕ, homology Y k ≃ₗ[ℤ] NH (K := fun n => Chain Y n) (fun n => bd Y n) k
  | 0 => LinearEquiv.refl ℤ _
  | _ + 1 => LinearEquiv.refl ℤ _

/-- `f_*` of `Week13Chains.homologyMap` and of `NHmap` agree under `homEquiv`. -/
theorem homEquiv_comm {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    (k : ℕ) :
    NHmap (K := fun n => Chain Y n) (L := fun n => Chain Z n) (dK := fun n => bd Y n)
      (dL := fun n => bd Z n) (f := fun n => chainMap f n) (fun n => chainMap_bd f n) k ∘ₗ
        (homEquiv Y k).toLinearMap = (homEquiv Z k).toLinearMap ∘ₗ homologyMap f k := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro z
  cases k <;> rfl

/-- The book's first map `(i_*, -j_*) : H_n(U ∩ V) → H_n(U) ⊕ H_n(V)`. -/
noncomputable def mvPhi (U V : Set X) (n : ℕ) :
    homology ↥(U ∩ V) n →ₗ[ℤ] homology ↥U n × homology ↥V n :=
  (homologyMap (inclSub (Set.inter_subset_left : U ∩ V ⊆ U)) n).prod
    (-(homologyMap (inclSub (Set.inter_subset_right : U ∩ V ⊆ V)) n))

/-- The book's second map `k_* + l_* : H_n(U) ⊕ H_n(V) → H_n(X)`. -/
noncomputable def mvPsi (U V : Set X) (n : ℕ) :
    homology ↥U n × homology ↥V n →ₗ[ℤ] homology X n :=
  (homologyMap (incl U) n).coprod (homologyMap (incl V) n)

/-- The map `H_k(C^𝒰(X)) → H_k(X)` induced by the inclusion `C^𝒰(X) → C(X)`: `[z] ↦ [z]`. The
small chains theorem of the book says that it is an isomorphism. -/
noncomputable def smallIncl (U V : Set X) (k : ℕ) :
    NH (K := fun n => ↥(smallChains U V n)) (bdSmall U V) k →ₗ[ℤ] homology X k :=
  (homEquiv X k).symm.toLinearMap ∘ₗ
    NHmap (K := fun n => ↥(smallChains U V n)) (L := fun n => Chain X n) (dK := bdSmall U V)
      (dL := fun n => bd X n) (f := fun n => (smallChains U V n).subtype)
      (fun _ => LinearMap.ext fun _ => rfl) k

/-- `φ_*` on the generic homology of the complexes `C(U ∩ V)` and `C(U) ⊕ C(V)`. -/
noncomputable def nhPhi (U V : Set X) (n : ℕ) :
    NH (K := fun n => Chain ↥(U ∩ V) n) (fun n => bd ↥(U ∩ V) n) n →ₗ[ℤ]
      NH (K := fun n => Chain ↥U n × Chain ↥V n) (bdProd U V) n :=
  NHmap (K := fun n => Chain ↥(U ∩ V) n) (L := fun n => Chain ↥U n × Chain ↥V n)
    (dK := fun n => bd ↥(U ∩ V) n) (dL := bdProd U V) (f := phiSub U V)
    (fun n => phiSub_comm U V n) n

/-- `ψ_*` on the generic homology of the complexes `C(U) ⊕ C(V)` and `C^𝒰(X)`. -/
noncomputable def nhPsi (U V : Set X) (n : ℕ) :
    NH (K := fun n => Chain ↥U n × Chain ↥V n) (bdProd U V) n →ₗ[ℤ]
      NH (K := fun n => ↥(smallChains U V n)) (bdSmall U V) n :=
  NHmap (K := fun n => Chain ↥U n × Chain ↥V n) (L := fun n => ↥(smallChains U V n))
    (dK := bdProd U V) (dL := bdSmall U V) (f := psiSub U V) (fun n => psiSub_comm U V n) n

/-- The comparison `H_k(U) ⊕ H_k(V) → H_k(C(U) ⊕ C(V))`, `([a], [b]) ↦ [(a, 0)] + [(0, b)]`. It is
used as a bare function, so that no module structure on the product is compared. -/
noncomputable def mvEL (U V : Set X) (k : ℕ) (x : homology ↥U k × homology ↥V k) :
    NH (K := fun n => Chain ↥U n × Chain ↥V n) (bdProd U V) k :=
  (prodEquiv (A := fun n => Chain ↥U n) (B := fun n => Chain ↥V n) (fun n => bd ↥U n)
    (fun n => bd ↥V n) k).symm (homEquiv ↥U k x.1, homEquiv ↥V k x.2)

/-- `mvEL` is a bijection (`homEquiv` and `prodEquiv` are). -/
theorem mvEL_bijective (U V : Set X) (k : ℕ) : Function.Bijective (mvEL U V k) := by
  constructor
  · intro x y h
    have h2 := (prodEquiv (A := fun n => Chain ↥U n) (B := fun n => Chain ↥V n)
      (fun n => bd ↥U n) (fun n => bd ↥V n) k).symm.injective h
    have h3 := Prod.mk.inj h2
    exact Prod.ext ((homEquiv _ k).injective h3.1) ((homEquiv _ k).injective h3.2)
  · intro w
    obtain ⟨⟨a, b⟩, h⟩ := (prodEquiv (A := fun n => Chain ↥U n) (B := fun n => Chain ↥V n)
      (fun n => bd ↥U n) (fun n => bd ↥V n) k).symm.surjective w
    obtain ⟨x, rfl⟩ := (homEquiv ↥U k).surjective a
    obtain ⟨y, rfl⟩ := (homEquiv ↥V k).surjective b
    exact ⟨(x, y), h⟩

/-- `mvEL` sends `0` to `0`. -/
theorem mvEL_zero (U V : Set X) (k : ℕ) : mvEL U V k 0 = 0 := by
  have h1 : homEquiv ↥U k (0 : homology ↥U k × homology ↥V k).1 = 0 := (homEquiv ↥U k).map_zero
  have h2 : homEquiv ↥V k (0 : homology ↥U k × homology ↥V k).2 = 0 := (homEquiv ↥V k).map_zero
  unfold mvEL
  rw [h1, h2]
  exact map_zero (prodEquiv (A := fun n => Chain ↥U n) (B := fun n => Chain ↥V n)
    (fun n => bd ↥U n) (fun n => bd ↥V n) k).symm

/-- The first comparison square: `φ_* [z]` read in `H(C(U) ⊕ C(V))` is `(i_* [z], -j_* [z])`. -/
theorem mvEL_phi (U V : Set X) (n : ℕ) (x : homology ↥(U ∩ V) n) :
    nhPhi U V n (homEquiv _ n x) = mvEL U V n (mvPhi U V n x) := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro z
  cases n <;>
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (Prod.ext (add_zero _).symm (zero_add _).symm))

/-- `ψ((a, 0) + (0, b)) = a + b`, read in `C(X)` (no label). -/
theorem psiSub_split (U V : Set X) (n : ℕ) (a : Chain ↥U n) (b : Chain ↥V n) :
    ((psiSub U V n ((a, 0) + (0, b)) : smallChains U V n) : Chain X n) =
      chainMap (incl U) n a + chainMap (incl V) n b := by
  rw [Prod.mk_add_mk, add_zero, zero_add]
  rfl

/-- The second comparison square: `ψ_*` of the class `([a], [b])` of `H(C(U) ⊕ C(V))` is
`k_* [a] + l_* [b]`, in `H(X)`. -/
theorem mvEL_psi (U V : Set X) (n : ℕ) (x : homology ↥U n × homology ↥V n) :
    smallIncl U V n (nhPsi U V n (mvEL U V n x)) = mvPsi U V n x := by
  obtain ⟨x1, x2⟩ := x
  refine Submodule.Quotient.induction_on _ x1 ?_
  intro z1
  refine Submodule.Quotient.induction_on _ x2 ?_
  intro z2
  cases n <;> exact congrArg Submodule.Quotient.mk
    (Subtype.ext (psiSub_split U V _ z1.1 z2.1))

/-- `H_n(U ∩ V)`-valued class of a cycle, read back through `homEquiv`: the class `[c]` of the
generic homology is the class `[c]` of the book's. -/
theorem homEquiv_symm_mk (Y : Type*) [TopologicalSpace Y] (n : ℕ) (c : Chain Y n)
    (hc : c ∈ cycles Y n) (hc' : c ∈ cyc (K := fun n => Chain Y n) (fun n => bd Y n) n) :
    (homEquiv Y n).symm (Submodule.Quotient.mk ⟨c, hc'⟩) =
      (Submodule.Quotient.mk ⟨c, hc⟩ : homology Y n) := by
  cases n <;> rfl

/-- The Mayer–Vietoris sequence, given the small chains theorem (`thm:mayer-vietoris`): this
is the label IN PART, since `thm:small-chains` is a HYPOTHESIS, not proved here. For subsets `U`,
`V` of `X`, if the inclusion `C^𝒰(X) → C(X)` induces a bijection `H_k(C^𝒰(X)) → H_k(X)` in every
degree `k` (`hsmall`: this is `thm:small-chains`, taken as an assumption), then there are maps
`conn n : H_{n+1}(X) → H_n(U ∩ V)` such that the sequence
`⋯ → H_n(U ∩ V) → H_n(U) ⊕ H_n(V) → H_n(X) → H_{n-1}(U ∩ V) → ⋯ → H_0(X) → 0`, with the maps
`mvPhi = (i_*, -j_*)` and `mvPsi = k_* + l_*`, is exact at `H_n(U) ⊕ H_n(V)`, at `H_{n+1}(X)` and
at `H_n(U ∩ V)`, `mvPsi` is onto in degree `0`, and `conn` is the connecting map of the zigzag
lemma: `conn [a + b] = [c]` where `φ c = (∂ a, ∂ b)`, that is `c = ∂ a` read in `U ∩ V`. The
proof is the book's: the zigzag lemma (`zigzag_nat`) applied to the short exact sequence
`mv_ses_subspace`, with `H(C^𝒰(X))` replaced by `H(X)` through `hsmall`, and `H(C(U) ⊕ C(V))`
by `H(U) ⊕ H(V)` through `prodEquiv`. Not proved here: `thm:small-chains` itself, and the clause
on reduced homology. `U` and `V` need not be open, nor cover `X`. -/
theorem mayer_vietoris (U V : Set X) (hsmall : ∀ k : ℕ, Function.Bijective (smallIncl U V k)) :
    ∃ conn : ∀ n : ℕ, homology X (n + 1) →ₗ[ℤ] homology ↥(U ∩ V) n,
      (∀ n : ℕ, LinearMap.range (mvPhi U V n) = LinearMap.ker (mvPsi U V n)) ∧
      (∀ n : ℕ, LinearMap.range (mvPsi U V (n + 1)) = LinearMap.ker (conn n)) ∧
      (∀ n : ℕ, LinearMap.range (conn n) = LinearMap.ker (mvPhi U V n)) ∧
      Function.Surjective (mvPsi U V 0) ∧
      (∀ (n : ℕ) (a : Chain ↥U (n + 1)) (b : Chain ↥V (n + 1)) (c : Chain ↥(U ∩ V) n)
        (hz : chainMap (incl U) (n + 1) a + chainMap (incl V) (n + 1) b ∈ cycles X (n + 1))
        (hc : c ∈ cycles ↥(U ∩ V) n), phiSub U V n c = (bd ↥U n a, bd ↥V n b) →
          conn n (Submodule.Quotient.mk
            (⟨chainMap (incl U) (n + 1) a + chainMap (incl V) (n + 1) b, hz⟩ :
              cycles X (n + 1))) =
            (Submodule.Quotient.mk ⟨c, hc⟩ : homology ↥(U ∩ V) n)) := by
  classical
  obtain ⟨hses, -, hbd⟩ := mv_ses_subspace U V
  obtain ⟨δ, hδ, hE1, hE2, hE3, hE4⟩ := zigzag_nat
    (K := fun n => Chain ↥(U ∩ V) n) (L := fun n => Chain ↥U n × Chain ↥V n)
    (M := fun n => ↥(smallChains U V n))
    (dK := fun n => bd ↥(U ∩ V) n) (dL := bdProd U V) (dM := bdSmall U V)
    (fun n => (hbd n).1) (fun n => (hbd n).2.1) (fun n => (hbd n).2.2)
    (i := phiSub U V) (j := psiSub U V) (fun n => phiSub_comm U V n)
    (fun n => psiSub_comm U V n)
    (fun n => (hses n).1) (fun n => (hses n).2.1) (fun n => (hses n).2.2)
  let eS : ∀ k : ℕ, NH (K := fun n => ↥(smallChains U V n)) (bdSmall U V) k ≃ₗ[ℤ] homology X k :=
    fun k => LinearEquiv.ofBijective (smallIncl U V k) (hsmall k)
  let conn : ∀ n : ℕ, homology X (n + 1) →ₗ[ℤ] homology ↥(U ∩ V) n := fun n =>
    (homEquiv ↥(U ∩ V) n).symm.toLinearMap ∘ₗ δ n ∘ₗ (eS (n + 1)).symm.toLinearMap
  have hconn : ∀ n x, conn n x =
      (homEquiv ↥(U ∩ V) n).symm (δ n ((eS (n + 1)).symm x)) := fun n x => rfl
  let eP : ∀ n : ℕ, (homology ↥U n × homology ↥V n) ≃
      NH (K := fun n => Chain ↥U n × Chain ↥V n) (bdProd U V) n :=
    fun n => Equiv.ofBijective (mvEL U V n) (mvEL_bijective U V n)
  refine ⟨conn, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine Submodule.ext fun y => ?_
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    exact exact_fun (homEquiv ↥(U ∩ V) n) (mvEL U V n) (smallIncl U V n) (mvPhi U V n)
      (mvPsi U V n) (nhPhi U V n) (nhPsi U V n) (homEquiv ↥(U ∩ V) n).surjective
      (mvEL_bijective U V n).1 (hsmall n).1 (map_zero _) (mvEL_phi U V n) (mvEL_psi U V n)
      (fun y' => LinearMap.mem_range.symm.trans
        ((Submodule.ext_iff.mp (hE1 n) y').trans LinearMap.mem_ker)) y
  · intro n
    refine Submodule.ext fun y => ?_
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    exact exact_fun (mvEL U V (n + 1)) (eS (n + 1)).symm (homEquiv ↥(U ∩ V) n).symm
      (mvPsi U V (n + 1)) (conn n) (nhPsi U V (n + 1)) (δ n) (mvEL_bijective U V (n + 1)).2
      (eS (n + 1)).symm.injective (homEquiv ↥(U ∩ V) n).symm.injective (homEquiv ↥(U ∩ V) n).symm.map_zero
      (fun x => ((eS (n + 1)).eq_symm_apply.mpr (mvEL_psi U V (n + 1) x)))
      (fun x => (hconn n x).symm)
      (fun y' => LinearMap.mem_range.symm.trans
        ((Submodule.ext_iff.mp (hE2 n) y').trans LinearMap.mem_ker)) y
  · intro n
    refine Submodule.ext fun y => ?_
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    exact exact_fun (eS (n + 1)).symm (homEquiv ↥(U ∩ V) n) (eP n).symm (conn n) (mvPhi U V n)
      (δ n) (nhPhi U V n) (eS (n + 1)).symm.surjective (homEquiv ↥(U ∩ V) n).injective
      (eP n).symm.injective ((Equiv.symm_apply_eq _).mpr (mvEL_zero U V n).symm)
      (fun x => ((homEquiv ↥(U ∩ V) n).apply_symm_apply (δ n ((eS (n + 1)).symm x))).symm)
      (fun x => (Equiv.symm_apply_eq _).mpr (mvEL_phi U V n x))
      (fun y' => LinearMap.mem_range.symm.trans
        ((Submodule.ext_iff.mp (hE4 n) y').trans LinearMap.mem_ker)) y
  · intro w
    obtain ⟨m, rfl⟩ := (hsmall 0).2 w
    obtain ⟨l, rfl⟩ := hE3 m
    obtain ⟨x, rfl⟩ := (mvEL_bijective U V 0).2 l
    exact ⟨x, (mvEL_psi U V 0 x).symm⟩
  · intro n a b c hz hc hφ
    have hzM : (psiSub U V (n + 1) (a, b)) ∈
        cyc (K := fun n => ↥(smallChains U V n)) (bdSmall U V) (n + 1) :=
      LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hz))
    have hcK : c ∈ cyc (K := fun n => Chain ↥(U ∩ V) n) (fun n => bd ↥(U ∩ V) n) n := by
      cases n with
      | zero => exact Submodule.mem_top
      | succ m => exact hc
    have h1 := hδ n (psiSub U V (n + 1) (a, b)) hzM (a, b) c hcK rfl hφ
    have h2 : (eS (n + 1)).symm (Submodule.Quotient.mk
        (⟨chainMap (incl U) (n + 1) a + chainMap (incl V) (n + 1) b, hz⟩ : cycles X (n + 1))) =
        (Submodule.Quotient.mk ⟨psiSub U V (n + 1) (a, b), hzM⟩ :
          NH (K := fun n => ↥(smallChains U V n)) (bdSmall U V) (n + 1)) := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    rw [hconn, h2, h1]
    exact homEquiv_symm_mk _ n c hc hcK

end MayerVietoris


end Week13Completions

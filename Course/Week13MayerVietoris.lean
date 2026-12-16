/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 13: the short exact sequence of Mayer–Vietoris

This file proves a statement of week 13 of the book.

* For subsets `A, B` of a set `S`, with `ℤ[T]` the finite integer combinations of points of `T`
  (`Finsupp.supported ℤ ℤ T`), the sequence `0 → ℤ[A ∩ B] → ℤ[A] ⊕ ℤ[B] → ℤ[A ∪ B] → 0`, with
  `φ(c) = (c, -c)` and `ψ(a, b) = a + b`, is exact (`mv_ses`). With `S` the singular
  `n`-simplices of `X`, and `A`, `B` those in `U` and in `V`, it is the exactness in `lem:mv-ses`,
  by the book's route: `ψ` is onto, since a chain of simplices each in `U` or in `V` is a chain
  in `U` plus one in `V` (`chain_decomposition`); and if `a + b = 0` then `a = -b`, so each
  simplex of `a` lies in `U` and in `V` (`cycle_supported`).
* `φ` and `ψ` are chain maps (`lem:mv-ses`, `mv_short_exact_complexes`): `C_n(U)` is the free
  abelian group on the singular simplices that lie in `U`, a submodule of `C_n(X)`; `∂` of a
  simplex in `U` is a combination of faces in `U` (`face_mem`), so `∂` restricts to every
  `C_n(U)` and to `C^𝒰_n(X)`, and the two squares commute (`phiC_comm`, `psiC_comm`) because
  all the maps are inclusions of submodules of `C(X)`. Together with the exactness in each
  degree this is the short exact sequence of chain complexes. The groups `C_n(U)` are modelled
  as chains of `X` supported in `U`, not as chains of the space `U`; the two agree, simplex
  for simplex, by composing with the inclusion `U → X`.

The exactness (`mv_ses`) was found by a computer program, the automated prover Aleph Prover, and
Lean checks it like every proof here; AI models compared that Lean statement with the book's and
found that it says the same (9 November 2026). The chain-map half (`mv_short_exact_complexes` and
what leads to it) was written by a Claude model on 23 November 2026, and its statement is not yet
compared with the book's.
-/
import Mathlib
import Course.Week09Homology

namespace Week13MayerVietoris

open Finsupp

variable {S : Type*} (A B : Set S)

/-- `φ(c) = (c, -c)`. -/
noncomputable def φ : supported ℤ ℤ (A ∩ B) →ₗ[ℤ] supported ℤ ℤ A × supported ℤ ℤ B :=
  (Submodule.inclusion (supported_mono Set.inter_subset_left)).prod
    (-Submodule.inclusion (supported_mono Set.inter_subset_right))

/-- `ψ(a, b) = a + b`. -/
noncomputable def ψ : supported ℤ ℤ A × supported ℤ ℤ B →ₗ[ℤ] supported ℤ ℤ (A ∪ B) :=
  (Submodule.inclusion (supported_mono Set.subset_union_left)).coprod
    (Submodule.inclusion (supported_mono Set.subset_union_right))

/-- A chain on `A ∪ B` is a chain on `A` plus a chain on `B`: so `ψ` is onto. -/
theorem chain_decomposition {S : Type*} (A B : Set S) (c : Finsupp.supported ℤ ℤ (A ∪ B)) : ∃ (a : Finsupp.supported ℤ ℤ A) (b : Finsupp.supported ℤ ℤ B), (a : S →₀ ℤ) + (b : S →₀ ℤ) = (c : S →₀ ℤ) := by
  have hc : (c : S →₀ ℤ) ∈ Finsupp.supported ℤ ℤ A ⊔ Finsupp.supported ℤ ℤ B := by
    simpa only [Finsupp.supported_union] using c.property
  exact Submodule.mem_sup'.mp hc

/-- If `a + b = 0`, with `a` on `A` and `b` on `B`, then `a = -b` lies on `A` and on `B`, so on
`A ∩ B`. -/
theorem cycle_supported {S : Type*} (A B : Set S) (a : Finsupp.supported ℤ ℤ A) (b : Finsupp.supported ℤ ℤ B) (h : (a : S →₀ ℤ) + (b : S →₀ ℤ) = 0) : (a : S →₀ ℤ) ∈ Finsupp.supported ℤ ℤ (A ∩ B) := by
  have ha : (a : S →₀ ℤ) = -(b : S →₀ ℤ) := eq_neg_of_add_eq_zero_left h
  rw [Finsupp.supported_inter]
  exact ⟨a.property, ha ▸ (Finsupp.supported ℤ ℤ B).neg_mem b.property⟩

/-- `0 → ℤ[A ∩ B] → ℤ[A] ⊕ ℤ[B] → ℤ[A ∪ B] → 0` is exact (`lem:mv-ses`, its exactness, with `S`
the singular `n`-simplices of `X`, and `A`, `B` those in `U` and in `V`). -/
theorem mv_ses {S : Type*} (A B : Set S) :
    Function.Injective (φ A B) ∧ LinearMap.range (φ A B) = LinearMap.ker (ψ A B) ∧
      Function.Surjective (ψ A B) := by
  constructor
  · intro c d h
    apply Subtype.ext
    have hfst := congrArg Prod.fst h
    exact congrArg (fun z : Finsupp.supported ℤ ℤ A => (z : S →₀ ℤ)) hfst
  · constructor
    · ext p
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨c, rfl⟩
        apply Subtype.ext
        change (c : S →₀ ℤ) + -(c : S →₀ ℤ) = 0
        exact add_neg_cancel _
      · intro hp
        rcases p with ⟨a, b⟩
        have hp' := congrArg (fun z : Finsupp.supported ℤ ℤ (A ∪ B) => (z : S →₀ ℤ)) hp
        change (a : S →₀ ℤ) + (b : S →₀ ℤ) = 0 at hp'
        let c : Finsupp.supported ℤ ℤ (A ∩ B) :=
          ⟨(a : S →₀ ℤ), cycle_supported A B a b hp'⟩
        refine ⟨c, ?_⟩
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · apply Subtype.ext
          change -(a : S →₀ ℤ) = (b : S →₀ ℤ)
          calc
            -(a : S →₀ ℤ) = -(a : S →₀ ℤ) + ((a : S →₀ ℤ) + (b : S →₀ ℤ)) := by rw [hp', add_zero]
            _ = (b : S →₀ ℤ) := by simp only [← add_assoc, neg_add_cancel, zero_add]
    · intro c
      obtain ⟨a, b, hab⟩ := chain_decomposition A B c
      refine ⟨(a, b), ?_⟩
      apply Subtype.ext
      change (a : S →₀ ℤ) + (b : S →₀ ℤ) = (c : S →₀ ℤ)
      exact hab

/-- `mv_ses` for a set `C` known to equal `A ∩ B`: the form used for `C = simplices (U ∩ V) n`. -/
theorem mv_ses_gen {S : Type*} (A B C : Set S) (hC : C = A ∩ B) (h1 : C ⊆ A) (h2 : C ⊆ B) :
    Function.Injective
        ((Submodule.inclusion (Finsupp.supported_mono h1) :
            Finsupp.supported ℤ ℤ C →ₗ[ℤ] Finsupp.supported ℤ ℤ A).prod
          (-(Submodule.inclusion (Finsupp.supported_mono h2) :
            Finsupp.supported ℤ ℤ C →ₗ[ℤ] Finsupp.supported ℤ ℤ B))) ∧
      LinearMap.range
          ((Submodule.inclusion (Finsupp.supported_mono h1) :
              Finsupp.supported ℤ ℤ C →ₗ[ℤ] Finsupp.supported ℤ ℤ A).prod
            (-(Submodule.inclusion (Finsupp.supported_mono h2) :
              Finsupp.supported ℤ ℤ C →ₗ[ℤ] Finsupp.supported ℤ ℤ B))) =
        LinearMap.ker (ψ A B) ∧ Function.Surjective (ψ A B) := by
  subst hC
  exact mv_ses A B

/-! ## The chain maps (`lem:mv-ses`, the second half)

Now `S` is the set `C(Δⁿ, X)` of singular `n`-simplices of `X`, and `C_n(U)` is the free abelian
group on the simplices that lie in `U`, a submodule of `C_n(X)` (`Finsupp.supported`). The book
says "both maps are built from inclusions, so commute with `∂`": `∂` of a simplex in `U` is a
combination of faces in `U`, so `∂` restricts to `C_n(U)`, and the two squares commute because
all the maps are inclusions of submodules of `C(X)`. -/

section Chains

open Week09Homology.Singular

variable {X : Type*} [TopologicalSpace X]

/-- The singular `n`-simplices of `X` that lie in `U ⊆ X`; `C_n(U)` is the free abelian group on
them. -/
def simplices (U : Set X) (n : ℕ) : Set C(Simplex n, X) := {σ | Set.range σ ⊆ U}

/-- A simplex lies in `U ∩ V` iff it lies in `U` and in `V`: so `C_n(U ∩ V)` is the free abelian
group on `simplices U n ∩ simplices V n`, the `A ∩ B` of `mv_ses`. -/
theorem simplices_inter (U V : Set X) (n : ℕ) :
    simplices (U ∩ V) n = simplices U n ∩ simplices V n := by
  ext σ
  exact Set.subset_inter_iff

/-- A face of a simplex in `U` lies in `U`. -/
theorem face_mem (U : Set X) (n : ℕ) {σ : C(Simplex (n + 1), X)} (hσ : σ ∈ simplices U (n + 1))
    (i : Fin (n + 2)) : σ.comp (face n i) ∈ simplices U n := by
  rintro _ ⟨t, rfl⟩
  exact hσ ⟨face n i t, rfl⟩

/-- `∂` maps the chains on a set `s` of simplices into the chains on a set `s'`, if every face of
a simplex of `s` is in `s'`. -/
theorem bd_maps_supported (n : ℕ) (s : Set C(Simplex (n + 1), X)) (s' : Set C(Simplex n, X))
    (h : ∀ σ ∈ s, ∀ i : Fin (n + 2), σ.comp (face n i) ∈ s') :
    ∀ c ∈ Finsupp.supported ℤ ℤ s, bd X n c ∈ Finsupp.supported ℤ ℤ s' := by
  have hle : Finsupp.supported ℤ ℤ s ≤
      (Finsupp.supported ℤ ℤ s').comap (bd X n) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    change bd X n (Finsupp.single σ (1 : ℤ)) ∈ Finsupp.supported ℤ ℤ s'
    rw [bd_single]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Finsupp.single_mem_supported ℤ _ (h σ hσ i)
  exact fun c hc => hle hc

/-- `C_n(U)`: the singular chains of `X` on simplices that lie in `U`. -/
abbrev chains (U : Set X) (n : ℕ) : Submodule ℤ (C(Simplex n, X) →₀ ℤ) :=
  Finsupp.supported ℤ ℤ (simplices U n)

/-- `C^𝒰_n(X)`, for `𝒰 = {U, V}`: the chains each of whose simplices lies in `U` or in `V`. -/
abbrev smallChains (U V : Set X) (n : ℕ) : Submodule ℤ (C(Simplex n, X) →₀ ℤ) :=
  Finsupp.supported ℤ ℤ (simplices U n ∪ simplices V n)

/-- The boundary of `C_{n+1}(U)` lands in `C_n(U)`. -/
noncomputable def bdU (U : Set X) (n : ℕ) : chains U (n + 1) →ₗ[ℤ] chains U n :=
  (bd X n).restrict (bd_maps_supported n _ _ fun _ hσ i => face_mem U n hσ i)

/-- The boundary of `C^𝒰_{n+1}(X)` lands in `C^𝒰_n(X)`. -/
noncomputable def bdSmall (U V : Set X) (n : ℕ) : smallChains U V (n + 1) →ₗ[ℤ] smallChains U V n :=
  (bd X n).restrict (bd_maps_supported n _ _ fun _ hσ i => by
    rcases hσ with hσ | hσ
    · exact Or.inl (face_mem U n hσ i)
    · exact Or.inr (face_mem V n hσ i))

/-- `φ(c) = (c, -c)` on `C_n(U ∩ V) → C_n(U) ⊕ C_n(V)`. It is the `φ` of `mv_ses`, with the
intersection `C = simplices (U ∩ V) n` of the simplices `A = simplices U n` and
`B = simplices V n`. -/
noncomputable def phiC (U V : Set X) (n : ℕ) :
    chains (U ∩ V) n →ₗ[ℤ] chains U n × chains V n :=
  (Submodule.inclusion (Finsupp.supported_mono (by
    rw [simplices_inter]; exact Set.inter_subset_left))).prod
    (-Submodule.inclusion (Finsupp.supported_mono (by
    rw [simplices_inter]; exact Set.inter_subset_right)))

/-- `ψ(a, b) = a + b` on `C_n(U) ⊕ C_n(V) → C^𝒰_n(X)`. It is the `ψ` of `mv_ses`. -/
noncomputable def psiC (U V : Set X) (n : ℕ) :
    chains U n × chains V n →ₗ[ℤ] smallChains U V n :=
  ψ (simplices U n) (simplices V n)

/-- `lem:mv-ses`: in part, the first square: `φ` commutes with `∂`. -/
theorem phiC_comm (U V : Set X) (n : ℕ) :
    ((bdU U n).prodMap (bdU V n)) ∘ₗ phiC U V (n + 1) =
      phiC U V n ∘ₗ bdU (U ∩ V) n := by
  apply LinearMap.ext
  intro c
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    change bd X n (-(c : C(Simplex (n + 1), X) →₀ ℤ)) = -(bd X n (c : C(Simplex (n + 1), X) →₀ ℤ))
    exact map_neg _ _

/-- `lem:mv-ses`: in part, the second square: `ψ` commutes with `∂`. -/
theorem psiC_comm (U V : Set X) (n : ℕ) :
    bdSmall U V n ∘ₗ psiC U V (n + 1) =
      psiC U V n ∘ₗ ((bdU U n).prodMap (bdU V n)) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change bd X n ((p.1 : C(Simplex (n + 1), X) →₀ ℤ) + (p.2 : C(Simplex (n + 1), X) →₀ ℤ)) =
    bd X n (p.1 : C(Simplex (n + 1), X) →₀ ℤ) + bd X n (p.2 : C(Simplex (n + 1), X) →₀ ℤ)
  exact map_add _ _ _

/-- `lem:mv-ses`: in part, the Mayer–Vietoris short exact sequence of chain complexes (`C_n(U)` is
modelled as the chains of `X` supported in `U`):
`0 → C_n(U ∩ V) → C_n(U) ⊕ C_n(V) → C^𝒰_n(X) → 0` is exact in every degree `n` (`φ` injective,
`im φ = ker ψ`, `ψ` onto: `mv_ses`), and `φ`, `ψ` commute with `∂` (`phiC_comm`, `psiC_comm`),
so it is a short exact sequence of chain complexes. For the chains of the spaces `U`, `V` and
`U ∩ V` themselves, which is the book's statement, see `Week13Completions.mv_ses_subspace`. -/
theorem mv_short_exact_complexes (U V : Set X) :
    (∀ n : ℕ, Function.Injective (phiC U V n) ∧
        LinearMap.range (phiC U V n) = LinearMap.ker (psiC U V n) ∧
        Function.Surjective (psiC U V n)) ∧
      (∀ n : ℕ, ((bdU U n).prodMap (bdU V n)) ∘ₗ phiC U V (n + 1) =
          phiC U V n ∘ₗ bdU (U ∩ V) n ∧
        bdSmall U V n ∘ₗ psiC U V (n + 1) =
          psiC U V n ∘ₗ ((bdU U n).prodMap (bdU V n))) := by
  refine ⟨fun n => ?_, fun n => ⟨phiC_comm U V n, psiC_comm U V n⟩⟩
  exact mv_ses_gen (simplices U n) (simplices V n) (simplices (U ∩ V) n) (simplices_inter U V n)
    (by rw [simplices_inter]; exact Set.inter_subset_left)
    (by rw [simplices_inter]; exact Set.inter_subset_right)

end Chains

end Week13MayerVietoris

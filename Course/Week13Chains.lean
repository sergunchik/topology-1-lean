/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 13: compact supports and the evaluation map

This file proves statements of week 13 of the book, on the singular chains of week 9
(`Week09Homology.Singular`).

* A cycle that is a boundary in the union of open sets `W₀ ⊆ W₁ ⊆ ⋯` is a boundary in one of them
  (`lem:compact-support`, `compact_support`), by the book's route: a chain is a finite sum of
  simplices, the image of each is compact (`isCompact_range_simplex`), so it lies in one `Wₘ`,
  and finitely many simplices lie in the largest of those `Wₘ`.
* Evaluating a cocycle on a cycle defines a homomorphism `H^n(X; G) → Hom(H_n(X), G)`, natural in
  `X` (`lem:evaluation`, `evaluation_exists_unique`, `evaluation_natural`), after the
  definition of the cochains and the coboundary (`def:cohomology`).

The proofs were written by a Claude model (except as said below), and Lean checks them like every proof here. Whether
each Lean statement says what the book's statement says is still to be compared.

* The matrices of positive determinant are path-connected (`lem:gl-plus`,
  `glPlus_isPathConnected`), by a route other than the book's: elementary matrices and a
  diagonal one, not the Gram--Schmidt deformation retraction (`thm:gram-schmidt`), which the
  course does not have in Lean.
-/
import Mathlib
import Course.Week09Homology
import Course.Week13MayerVietoris

namespace Week13Chains

open Week09Homology.Singular Week13MayerVietoris

variable {X : Type*} [TopologicalSpace X]

/-! ## Compact supports (`lem:compact-support`) -/

/-- The standard simplex is compact (Analysis I: it is closed and bounded in `ℝⁿ⁺¹`). -/
theorem isCompact_simplex (n : ℕ) : IsCompact (Simplex n) := by
  have hcl : IsClosed (Simplex n) := by
    have h1 : IsClosed {t : Fin (n + 1) → ℝ | ∀ i, 0 ≤ t i} :=
      by rw [Set.ofPred_forall]; exact isClosed_iInter fun i =>
        isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {t : Fin (n + 1) → ℝ | ∑ i, t i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : Simplex n ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro t ht i _
    refine ⟨ht.1 i, ?_⟩
    calc t i ≤ ∑ j, t j :=
          Finset.single_le_sum (f := t) (fun j _ => ht.1 j) (Finset.mem_univ i)
      _ = 1 := ht.2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub

instance (n : ℕ) : CompactSpace (Simplex n) := isCompact_iff_compactSpace.mp (isCompact_simplex n)

/-- The image of a singular simplex is compact. -/
theorem isCompact_range_simplex {n : ℕ} (σ : C(Simplex n, X)) : IsCompact (Set.range σ) :=
  isCompact_range σ.continuous

/-- `lem:compact-support`: in part, compact supports (a chain in `W m` is modelled as a chain of `X`
supported in `W m`): let `W 0 ⊆ W 1 ⊆ ⋯` be open sets (the book's
`W₁ ⊆ W₂ ⊆ ⋯`, indexed from `0`), with union `W = ⋃ m, W m`. If a chain `z` is the boundary
`∂ c` of a chain `c` in `W`, then it is the boundary of a chain in some `W m`: the support of `c`
is finite, the image of each of its simplices is compact, so lies in one `W m`, and `W m` for the
largest of these `m` contains them all. The book's chain `z` is a cycle in `W 0`, which this
proof does not use (`compact_support_cycle`, `compact_support_cycle_zero`). For the chains of the
spaces `W m` themselves, see `Week13Completions.compact_support_subspace`. -/
theorem compact_support (W : ℕ → Set X) (hmono : Monotone W) (hopen : ∀ m, IsOpen (W m))
    (n : ℕ) (z : C(Simplex n, X) →₀ ℤ)
    (h : ∃ c ∈ chains (⋃ m, W m) (n + 1), bd X n c = z) :
    ∃ m, ∃ c ∈ chains (W m) (n + 1), bd X n c = z := by
  classical
  obtain ⟨c, hc, rfl⟩ := h
  have hsupp : ∀ σ ∈ c.support, ∃ m, σ ∈ simplices (W m) (n + 1) := by
    intro σ hσ
    have hσU : Set.range σ ⊆ ⋃ m, W m := hc hσ
    -- the image is compact, so finitely many `W i`, `i ∈ t`, cover it; the largest `W i` does
    obtain ⟨t, ht⟩ := (isCompact_range_simplex σ).elim_finite_subcover W hopen hσU
    refine ⟨t.sup id, fun x hx => ?_⟩
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact hmono (Finset.le_sup (f := id) hi) hxi
  have hf : ∀ σ : C(Simplex (n + 1), X), ∃ m, σ ∈ c.support → σ ∈ simplices (W m) (n + 1) := by
    intro σ
    by_cases hσ : σ ∈ c.support
    · obtain ⟨m, hm⟩ := hsupp σ hσ
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hσ⟩
  choose f hf using hf
  refine ⟨c.support.sup f, c, ?_, rfl⟩
  intro σ hσ
  exact fun x hx => hmono (Finset.le_sup (f := f) hσ) (hf σ hσ hx)

/-- `lem:compact-support`: in part, the book's statement in degrees `n + 1 ≥ 1`: a cycle `z` in `W₁`,
that is a boundary in `W`, is a boundary in some `Wₘ`. -/
theorem compact_support_cycle (W : ℕ → Set X) (hmono : Monotone W) (hopen : ∀ m, IsOpen (W m))
    (n : ℕ) (z : C(Simplex (n + 1), X) →₀ ℤ) (hz : z ∈ chains (W 0) (n + 1))
    (hcycle : bd X n z = 0)
    (h : ∃ c ∈ chains (⋃ m, W m) (n + 2), bd X (n + 1) c = z) :
    ∃ m, ∃ c ∈ chains (W m) (n + 2), bd X (n + 1) c = z := by
  have _ := hz
  have _ := hcycle
  exact compact_support W hmono hopen (n + 1) z h

/-- `lem:compact-support`: in part, the same in degree `0`, where, as in the book, "cycle" is read as a `0`-chain of
augmentation `0`. -/
theorem compact_support_cycle_zero (W : ℕ → Set X) (hmono : Monotone W)
    (hopen : ∀ m, IsOpen (W m)) (z : C(Simplex 0, X) →₀ ℤ) (hz : z ∈ chains (W 0) 0)
    (hcycle : aug X z = 0)
    (h : ∃ c ∈ chains (⋃ m, W m) 1, bd X 0 c = z) :
    ∃ m, ∃ c ∈ chains (W m) 1, bd X 0 c = z := by
  have _ := hz
  have _ := hcycle
  exact compact_support W hmono hopen 0 z h

/-! ## Cohomology and the evaluation map (`def:cohomology`, `lem:evaluation`)

The book's `C^n(X; G) = Hom(C_n(X), G)` with `δ φ = φ ∘ ∂`, and `H^n = ker δ / im δ`. In Lean,
`∂ : C_{n+1} → C_n` is `bd X n`, so `δ : C^n → C^{n+1}` is `cobd X G n`. The homology `H_n(X)` is
the cycles modulo `im ∂`, where in degree `0` every chain is a cycle. -/

/-- The singular `n`-chains `C_n(X)`. -/
abbrev Chain (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ := C(Simplex n, X) →₀ ℤ

/-- The singular `n`-cochains `C^n(X; G) = Hom(C_n(X), G)` (`def:cohomology`). -/
abbrev Cochain (X : Type*) [TopologicalSpace X] (G : Type*) [AddCommGroup G] (n : ℕ) : Type _ :=
  Chain X n →ₗ[ℤ] G

/-- The coboundary `δ φ = φ ∘ ∂ : C^n → C^{n+1}` (`def:cohomology`). -/
noncomputable def cobd (X : Type*) [TopologicalSpace X] (G : Type*) [AddCommGroup G] (n : ℕ) :
    Cochain X G n →ₗ[ℤ] Cochain X G (n + 1) :=
  LinearMap.lcomp ℤ G (bd X n)

theorem cobd_apply (X : Type*) [TopologicalSpace X] (G : Type*) [AddCommGroup G] (n : ℕ)
    (φ : Cochain X G n) (c : Chain X (n + 1)) : cobd X G n φ c = φ (bd X n c) := rfl

/-- `δ δ = 0` (`def:cohomology`), from `∂ ∂ = 0` (`Singular.bd_bd`). -/
theorem cobd_cobd (X : Type*) [TopologicalSpace X] (G : Type*) [AddCommGroup G] (n : ℕ) :
    cobd X G (n + 1) ∘ₗ cobd X G n = 0 := by
  refine LinearMap.ext fun φ => LinearMap.ext fun c => ?_
  have h := LinearMap.congr_fun (bd_bd X n) c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  change φ (bd X n (bd X (n + 1) c)) = 0
  rw [h, map_zero]

/-- The cycles of `C_n(X)`: all of `C₀`, and `ker ∂` in degree `n + 1`. -/
noncomputable def cycles (X : Type*) [TopologicalSpace X] : (n : ℕ) → Submodule ℤ (Chain X n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (bd X n)

/-- The boundaries in `C_n(X)`: `im ∂`. -/
noncomputable def boundaries (X : Type*) [TopologicalSpace X] (n : ℕ) : Submodule ℤ (Chain X n) :=
  LinearMap.range (bd X n)

theorem boundaries_le_cycles (X : Type*) [TopologicalSpace X] (n : ℕ) :
    boundaries X n ≤ cycles X n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    rintro _ ⟨w, rfl⟩
    have h := LinearMap.congr_fun (bd_bd X n) w
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
    exact LinearMap.mem_ker.mpr h

/-- The singular homology `H_n(X) = cycles / boundaries`. -/
abbrev homology (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  ↥(cycles X n) ⧸ (boundaries X n).comap (cycles X n).subtype

/-- The cocycles `ker δ` in `C^n(X; G)`. -/
noncomputable def cocycles (X : Type*) [TopologicalSpace X] (G : Type*) [AddCommGroup G] (n : ℕ) :
    Submodule ℤ (Cochain X G n) :=
  LinearMap.ker (cobd X G n)

/-- The coboundaries `im δ` in `C^n(X; G)`; there are none in degree `0`. -/
noncomputable def coboundaries (X : Type*) [TopologicalSpace X] (G : Type*) [AddCommGroup G] :
    (n : ℕ) → Submodule ℤ (Cochain X G n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (cobd X G n)

/-- **Singular cohomology** (`def:cohomology`): `H^n(X; G) = ker δ / im δ`. -/
abbrev cohomology (X : Type*) [TopologicalSpace X] (G : Type*) [AddCommGroup G] (n : ℕ) : Type _ :=
  ↥(cocycles X G n) ⧸ (coboundaries X G n).comap (cocycles X G n).subtype

section Evaluation

variable (X) (G : Type*) [AddCommGroup G]

/-- A cocycle `φ` evaluated on cycles, `z ↦ φ z`, is a homomorphism `H_n(X) → G`: it kills the
boundaries, `φ (∂ w) = (δ φ) w = 0`. -/
noncomputable def evalOne (n : ℕ) (φ : cocycles X G n) : homology X n →ₗ[ℤ] G :=
  Submodule.liftQ _ ((φ : Cochain X G n) ∘ₗ (cycles X n).subtype) (by
    rintro z ⟨w, hw⟩
    have h : cobd X G n φ w = 0 := by
      simpa using LinearMap.congr_fun (LinearMap.mem_ker.mp φ.2) w
    rw [cobd_apply] at h
    change (φ : Cochain X G n) (z : Chain X n) = 0
    rw [show (z : Chain X n) = bd X n w from hw.symm]
    exact h)

theorem evalOne_mk (n : ℕ) (φ : cocycles X G n) (z : cycles X n) :
    evalOne X G n φ (Submodule.Quotient.mk z) = (φ : Cochain X G n) z := rfl

/-- The evaluation of cocycles on cycles, as a homomorphism `Z^n → Hom(H_n(X), G)`. -/
noncomputable def evalCocycle (n : ℕ) : cocycles X G n →ₗ[ℤ] (homology X n →ₗ[ℤ] G) where
  toFun := evalOne X G n
  map_add' φ ψ := by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ z => rfl
  map_smul' a φ := by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ z => rfl

/-- The evaluation `h : H^n(X; G) → Hom(H_n(X), G)`, `h[φ]([z]) = φ(z)` (`lem:evaluation`): the
value is additive in `φ` and in `z`; changing `z` by a boundary `∂ w` changes it by
`(δ φ) w = 0` (`evalOne`), and changing `φ` by `δ ψ` changes it by `ψ (∂ z) = 0`. -/
noncomputable def evaluation (n : ℕ) : cohomology X G n →ₗ[ℤ] (homology X n →ₗ[ℤ] G) :=
  Submodule.liftQ _ (evalCocycle X G n) (by
    intro φ hφ
    change evalCocycle X G n φ = 0
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      cases n with
      | zero =>
        have h0 : (φ : Cochain X G 0) = 0 := hφ
        change (φ : Cochain X G 0) (z : Chain X 0) = 0
        rw [h0]; rfl
      | succ n =>
        obtain ⟨ψ, hψ⟩ := hφ
        have hz : bd X n (z : Chain X (n + 1)) = 0 := z.2
        change (φ : Cochain X G (n + 1)) (z : Chain X (n + 1)) = 0
        have hψ' : cobd X G n ψ = (φ : Cochain X G (n + 1)) := hψ
        rw [← hψ', cobd_apply, hz, map_zero])

/-- **Evaluation** (`lem:evaluation`): `h[φ]([z]) = φ(z)` for a cocycle `φ` and a cycle `z`. -/
theorem evaluation_mk (n : ℕ) (φ : cocycles X G n) (z : cycles X n) :
    evaluation X G n (Submodule.Quotient.mk φ) (Submodule.Quotient.mk z) =
      (φ : Cochain X G n) z := rfl

/-- `lem:evaluation`: there is exactly one homomorphism `h : H^n(X; G) → Hom(H_n(X), G)` with
`h[φ]([z]) = φ(z)` for every cocycle `φ` and cycle `z`. -/
theorem evaluation_exists_unique (n : ℕ) :
    ∃! h : cohomology X G n →ₗ[ℤ] (homology X n →ₗ[ℤ] G),
      ∀ (φ : cocycles X G n) (z : cycles X n),
        h (Submodule.Quotient.mk φ) (Submodule.Quotient.mk z) = (φ : Cochain X G n) z := by
  refine ⟨evaluation X G n, evaluation_mk X G n, ?_⟩
  intro h hh
  refine LinearMap.ext fun c => ?_
  induction c using Submodule.Quotient.induction_on with
  | _ φ =>
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ z => exact (hh φ z).trans (evaluation_mk X G n φ z).symm

end Evaluation

/-! ### Naturality -/

section Naturality

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The chain map `f_# : C_n(X) → C_n(Y)`, `f_# σ = f ∘ σ`. -/
noncomputable def chainMap (f : C(X, Y)) (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y n :=
  Finsupp.lmapDomain ℤ ℤ (fun σ : C(Simplex n, X) => f.comp σ)

theorem chainMap_single (f : C(X, Y)) (n : ℕ) (σ : C(Simplex n, X)) (m : ℤ) :
    chainMap f n (Finsupp.single σ m) = Finsupp.single (f.comp σ) m := by
  simp [chainMap]

/-- `f_#` commutes with `∂`, so it is a chain map. -/
theorem chainMap_bd (f : C(X, Y)) (n : ℕ) :
    bd Y n ∘ₗ chainMap f (n + 1) = chainMap f n ∘ₗ bd X n := by
  classical
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, chainMap_single, bd_single, map_sum,
    map_smul, ContinuousMap.comp_assoc]

theorem chainMap_cycles (f : C(X, Y)) (n : ℕ) (z : Chain X n) (hz : z ∈ cycles X n) :
    chainMap f n z ∈ cycles Y n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have h := LinearMap.congr_fun (chainMap_bd f n) z
    simp only [LinearMap.comp_apply] at h
    have hz' : bd X n z = 0 := hz
    rw [hz', map_zero] at h
    exact h

theorem chainMap_boundaries (f : C(X, Y)) (n : ℕ) (z : Chain X n) (hz : z ∈ boundaries X n) :
    chainMap f n z ∈ boundaries Y n := by
  obtain ⟨w, rfl⟩ := hz
  have h := LinearMap.congr_fun (chainMap_bd f n) w
  simp only [LinearMap.comp_apply] at h
  exact ⟨chainMap f (n + 1) w, h⟩

/-- The map `f_* : H_n(X) → H_n(Y)` induced by `f`, `f_*[z] = [f_# z]`. -/
noncomputable def homologyMap (f : C(X, Y)) (n : ℕ) : homology X n →ₗ[ℤ] homology Y n :=
  Submodule.mapQ _ _ ((chainMap f n).restrict (chainMap_cycles f n))
    (fun z hz => chainMap_boundaries f n z hz)

theorem homologyMap_mk (f : C(X, Y)) (n : ℕ) (z : cycles X n) :
    homologyMap f n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨chainMap f n z, chainMap_cycles f n z z.2⟩ := rfl

variable (G : Type*) [AddCommGroup G]

/-- The cochain map `f^# φ = φ ∘ f_# : C^n(Y; G) → C^n(X; G)`. -/
noncomputable def cochainMap (f : C(X, Y)) (n : ℕ) : Cochain Y G n →ₗ[ℤ] Cochain X G n :=
  LinearMap.lcomp ℤ G (chainMap f n)

theorem cochainMap_cobd (f : C(X, Y)) (n : ℕ) (φ : Cochain Y G n) :
    cobd X G n (cochainMap G f n φ) = cochainMap G f (n + 1) (cobd Y G n φ) := by
  refine LinearMap.ext fun c => ?_
  have h := LinearMap.congr_fun (chainMap_bd f n) c
  simp only [LinearMap.comp_apply] at h
  change φ (chainMap f n (bd X n c)) = φ (bd Y n (chainMap f (n + 1) c))
  rw [h]

theorem cochainMap_cocycles (f : C(X, Y)) (n : ℕ) (φ : Cochain Y G n) (hφ : φ ∈ cocycles Y G n) :
    cochainMap G f n φ ∈ cocycles X G n := by
  have h : cobd Y G n φ = 0 := hφ
  change cobd X G n (cochainMap G f n φ) = 0
  rw [cochainMap_cobd, h, map_zero]

theorem cochainMap_coboundaries (f : C(X, Y)) (n : ℕ) (φ : Cochain Y G n)
    (hφ : φ ∈ coboundaries Y G n) : cochainMap G f n φ ∈ coboundaries X G n := by
  cases n with
  | zero =>
    have h : φ = 0 := hφ
    rw [h, map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨ψ, rfl⟩ := hφ
    exact ⟨cochainMap G f n ψ, cochainMap_cobd G f n ψ⟩

/-- The map `f^* : H^n(Y; G) → H^n(X; G)` induced by `f`, `f^*[φ] = [φ ∘ f_#]`. -/
noncomputable def cohomologyMap (f : C(X, Y)) (n : ℕ) :
    cohomology Y G n →ₗ[ℤ] cohomology X G n :=
  Submodule.mapQ _ _ ((cochainMap G f n).restrict (cochainMap_cocycles G f n))
    (fun φ hφ => cochainMap_coboundaries G f n φ hφ)

/-- **Evaluation is natural** (`lem:evaluation`): `h(f^* c) = h(c) ∘ f_*` for every map
`f : X → Y` and every `c ∈ H^n(Y; G)`, from `f^# φ = φ ∘ f_#`:
`h(f^*[φ])([z]) = φ(f_# z) = h[φ](f_*[z])`. -/
theorem evaluation_natural (f : C(X, Y)) (n : ℕ) (c : cohomology Y G n) :
    evaluation X G n (cohomologyMap G f n c) = evaluation Y G n c ∘ₗ homologyMap f n := by
  induction c using Submodule.Quotient.induction_on with
  | _ φ =>
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ z => rfl

end Naturality

/-! ## Matrices of positive determinant (`lem:gl-plus`)

By elementary matrices, not by the book's Gram--Schmidt route; see `glPlus_isPathConnected`. -/

/-- `PosJoined n A`: the matrix `A` is joined to the identity by a path of matrices of positive
determinant (a path in `{B | 0 < det B}`). -/
def PosJoined (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  JoinedIn {B : Matrix (Fin n) (Fin n) ℝ | 0 < B.det} 1 A

/-- If `A` and `B` are joined to `1` through positive determinants, so is `A * B`: multiply the
two paths pointwise; `det (p t * q t) = det (p t) * det (q t) > 0`. -/
theorem posJoined_mul (n : ℕ) {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : PosJoined n A) (hB : PosJoined n B) :
    PosJoined n (A * B) := by
  rcases hA with ⟨p, hp⟩
  rcases hB with ⟨q, hq⟩
  refine ⟨(p.mul q).cast (by simp) rfl, ?_⟩
  intro t
  change 0 < (p t * q t).det
  rw [Matrix.det_mul]
  exact mul_pos (show 0 < (p t).det from hp t) (show 0 < (q t).det from hq t)

/-- A diagonal matrix with positive entries `d i` is joined to `1` through positive determinants,
along the straight line `diag((1 - s) + s d i)`; each entry stays positive. -/
theorem posJoined_positive_diagonal (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    PosJoined n (Matrix.diagonal d) := by
  unfold PosJoined
  let p : Path (1 : Matrix (Fin n) (Fin n) ℝ) (Matrix.diagonal d) :=
    { toFun := fun s => Matrix.diagonal (fun i => (1 - (s : ℝ)) + (s : ℝ) * d i)
      continuous_toFun := by
        fun_prop
      source' := by simp
      target' := by simp }
  refine ⟨p, ?_⟩
  intro s
  change 0 < (Matrix.diagonal (fun i => (1 - (s : ℝ)) + (s : ℝ) * d i)).det
  rw [Matrix.det_diagonal]
  apply Finset.prod_pos
  intro i hi
  have hs0 := s.property.1
  have hs1 := s.property.2
  by_cases hs : (s : ℝ) = 0
  · simp only [hs, sub_zero, zero_mul, add_zero, zero_lt_one]
  · have hsp : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hdp := mul_pos hsp (hd i)
    linarith

/-- An elementary matrix `1 + c E_ij` (`i ≠ j`) is joined to `1` along `1 + s c E_ij`, `0 ≤ s ≤ 1`;
its determinant is `1` throughout. (Mathlib: `Matrix.TransvectionStruct`, `Matrix.det_transvection_of_ne`.) -/
theorem posJoined_transvection (n : ℕ) (t : Matrix.TransvectionStruct (Fin n) ℝ) :
    PosJoined n t.toMatrix := by
  unfold PosJoined
  apply JoinedIn.ofLine (f := fun s : ℝ => Matrix.transvection t.i t.j (s * t.c))
  · apply Continuous.continuousOn
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.single, Matrix.of_apply]
    split_ifs <;> fun_prop
  · simp only [zero_mul, Matrix.transvection_zero]
  · simp only [one_mul, Matrix.TransvectionStruct.toMatrix]
  · rintro B ⟨s, hs, rfl⟩
    simp only [Set.mem_setOf_eq, Matrix.det_transvection_of_ne t.i t.j t.hij]
    norm_num

/-- The diagonal matrix with `a` at `i`, `a⁻¹` at `j` and `1` elsewhere (`a ≠ 0`, of determinant `1`,
though `a` may be negative) is a product of four elementary matrices, hence joined to `1`:
`E_ij(a - 1) E_ji(1) E_ij(a⁻¹ - 1) E_ji(-a)`, checked entry by entry. -/
theorem posJoined_balanced_pair (n : ℕ) (i j : Fin n) (hij : i ≠ j) (a : ℝ) (ha : a ≠ 0) :
    PosJoined n (Matrix.diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1)) := by
  let t₁ : Matrix.TransvectionStruct (Fin n) ℝ := ⟨i, j, hij, a - 1⟩
  let t₂ : Matrix.TransvectionStruct (Fin n) ℝ := ⟨j, i, hij.symm, 1⟩
  let t₃ : Matrix.TransvectionStruct (Fin n) ℝ := ⟨i, j, hij, a⁻¹ - 1⟩
  let t₄ : Matrix.TransvectionStruct (Fin n) ℝ := ⟨j, i, hij.symm, -a⟩
  have h := posJoined_mul n
    (posJoined_mul n
      (posJoined_mul n (posJoined_transvection n t₁)
        (posJoined_transvection n t₂))
      (posJoined_transvection n t₃))
    (posJoined_transvection n t₄)
  have heq : t₁.toMatrix * t₂.toMatrix * t₃.toMatrix * t₄.toMatrix =
      Matrix.diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) := by
    change Matrix.transvection i j (a - 1) * Matrix.transvection j i 1 *
      Matrix.transvection i j (a⁻¹ - 1) * Matrix.transvection j i (-a) = _
    ext r c
    have hji : j ≠ i := hij.symm
    by_cases hci : c = i
    · subst c
      simp only [Matrix.mul_transvection_apply_same,
        Matrix.mul_transvection_apply_of_ne i j r i hij,
        Matrix.mul_transvection_apply_of_ne j i r j hji]
      by_cases hri : r = i
      · subst r
        simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
          Matrix.diagonal_apply, hij, hji]
        field_simp [ha] <;> ring_nf <;> simp
      · by_cases hrj : r = j
        · subst r
          simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
            Matrix.diagonal_apply, hij, hji]
          field_simp [ha] <;> ring
        · simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
            Matrix.diagonal_apply, hri, hrj, Ne.symm hri, Ne.symm hrj, hij, hji]
    · by_cases hcj : c = j
      · subst c
        simp only [Matrix.mul_transvection_apply_same,
          Matrix.mul_transvection_apply_of_ne i j r i hij,
          Matrix.mul_transvection_apply_of_ne j i r j hji]
        by_cases hri : r = i
        · subst r
          simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
            Matrix.diagonal_apply, hij, hji]
          field_simp [ha] <;> ring
        · by_cases hrj : r = j
          · subst r
            simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
              Matrix.diagonal_apply, hij, hji]
          · simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
              Matrix.diagonal_apply, hri, hrj, Ne.symm hri, Ne.symm hrj, hij, hji]
      · simp only [Matrix.mul_transvection_apply_of_ne j i r c hci,
          Matrix.mul_transvection_apply_of_ne i j r c hcj]
        by_cases hrc : r = c
        · subst r
          simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
            Matrix.diagonal_apply, hci, hcj, Ne.symm hci, Ne.symm hcj]
        · simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
            Matrix.diagonal_apply, hrc, hcj, Ne.symm hrc, Ne.symm hcj]
  rw [heq] at h
  exact h

/-- A diagonal matrix of positive determinant is joined to `1` through positive determinants.
Induction on the set `S` of coordinates other than the first that are not yet `1`: a balanced pair
`(d i, (d i)⁻¹)` moves the sign and size of `d i` into the first entry, leaving `d i` replaced by `1`;
at the end only the first entry is left, and it is positive because the determinant is. -/
theorem posJoined_diagonal (n : ℕ) (d : Fin n → ℝ) (hd : 0 < (Matrix.diagonal d).det) :
    PosJoined n (Matrix.diagonal d) := by
  classical
  by_cases hn : n = 0
  · subst n
    apply posJoined_positive_diagonal
    intro i
    exact Fin.elim0 i
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    let p : Fin n := ⟨0, hn'⟩
    have aux : ∀ S : Finset (Fin n), p ∉ S →
        ∀ d : Fin n → ℝ, (∀ k, k ≠ p → k ∉ S → d k = 1) →
          0 < (Matrix.diagonal d).det → PosJoined n (Matrix.diagonal d) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro hp d hd hdet
          apply posJoined_positive_diagonal
          intro k
          by_cases hk : k = p
          · subst k
            have heq : (Matrix.diagonal d).det = d p := by
              rw [Matrix.det_diagonal]
              apply Finset.prod_eq_single p
              · intro k hk hkp
                exact hd k hkp (by simp)
              · simp
            rw [heq] at hdet
            exact hdet
          · rw [hd k hk (by simp)]
            norm_num
      | @insert i S hi ih =>
          intro hp d hd hdet
          have hip : i ≠ p := by
            intro h
            subst i
            exact hp (Finset.mem_insert_self _ _)
          have hdi : d i ≠ 0 := by
            intro hz
            rw [Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) hz] at hdet
            exact (lt_irrefl 0) hdet
          let e : Fin n → ℝ := Function.update (Function.update d p (d p * d i)) i 1
          let b : Fin n → ℝ := fun k => if k = i then d i else if k = p then (d i)⁻¹ else 1
          have hb : PosJoined n (Matrix.diagonal b) :=
            posJoined_balanced_pair n i p hip (d i) hdi
          have hfac : Matrix.diagonal d = Matrix.diagonal b * Matrix.diagonal e := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1
            funext k
            by_cases hki : k = i
            · subst k
              simp [b, e]
            · by_cases hkp : k = p
              · subst k
                simp [b, e, hip, Ne.symm hip]
                field_simp
              · simp [b, e, hki, hkp]
          have hbpos : 0 < (Matrix.diagonal b).det := hb.target_mem
          have hedet : 0 < (Matrix.diagonal e).det := by
            rw [hfac, Matrix.det_mul] at hdet
            nlinarith
          have he : PosJoined n (Matrix.diagonal e) := by
            apply ih (fun h => hp (Finset.mem_insert_of_mem h)) e
            · intro k hkp hkS
              by_cases hki : k = i
              · subst k
                simp [e]
              · simp [e, hki, hkp, hd k hkp (by simp [hki, hkS])]
            · exact hedet
          rw [hfac]
          exact posJoined_mul n hb he
    apply aux (Finset.univ.erase p) (by simp) d
    · intro k hkp hk
      simp [hkp] at hk
    · exact hd

/-- **Matrices of positive determinant are path-connected** (`lem:gl-plus`): for every `n`, the set
`{A | 0 < det A}` of `n × n` real matrices is path-connected (`GL_n(ℝ)` being the open set `det ≠ 0`
of matrices, with the product topology, this is the book's statement).

It is not the book's route (the Gram--Schmidt retraction onto `O(n)` and the path-connectedness
of `SO(n)`): by
Mathlib's `Matrix.diagonal_transvection_induction` every matrix of positive determinant is a
product of elementary matrices and a diagonal one; elementary matrices are joined to `1` by a line
(`posJoined_transvection`), diagonal ones by `posJoined_diagonal`, and products of such are joined
by `posJoined_mul`. -/
theorem glPlus_isPathConnected (n : ℕ) :
    IsPathConnected {A : Matrix (Fin n) (Fin n) ℝ | 0 < A.det} := by
  refine ⟨1, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, Matrix.det_one, zero_lt_one]
  · intro A hA
    change PosJoined n A
    apply Matrix.diagonal_transvection_induction (PosJoined n) A
    · intro D hD
      exact posJoined_diagonal n D (hD.symm ▸ hA)
    · exact posJoined_transvection n
    · intro B C hB hC
      exact posJoined_mul n hB hC

end Week13Chains

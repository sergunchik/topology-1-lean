/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 11: the examples of covering space actions and of the monodromy action

This file proves the examples of lecture 11 whose proofs are short: `ex:covering-actions` and
`ex:monodromy`, and the lens space action of `ex:covering-quotients`. The tool of the first is the
book's argument that a finite group acting freely on a Hausdorff space is a covering space
action: the `|G|` points `gx` are distinct, so they have pairwise disjoint neighbourhoods `V_g`,
and `U = ⋂_g g⁻¹V_g` is a neighbourhood of `x` with `gU ⊆ V_g`, which misses `U ⊆ V_e` for
`g ≠ e` (`coveringSpaceAction_of_finite_free`). It gives the antipodal action of `{±1}` on `Sⁿ`
(the quotient is `ℝPⁿ`) and the action of `ℤ/p` on `S³` by `(z, w) ↦ (ζz, ζ^q w)` (lens spaces,
used in `ex:covering-quotients`). Translation of `ℝ` by `ℤ` and of `ℝⁿ` by `ℤⁿ` are covering
space actions (`ex:covering-actions`). The monodromy action of `π₁(S¹) = ℤ` is computed for
`ℝ → S¹` (translation on the fibre `ℤ`, freely) and for `z ↦ zⁿ` (rotation of the `n` points of
the fibre, stabiliser `nℤ`).

Departures from the book:
* "Hausdorff" is Mathlib's `T2Space` for the course topology (`toMathlib`), as in `Week11Covering`.
* A group acting on `E` is a Mathlib `MulAction`; the group of signs `{±1}` is `ℤˣ`, `ℤ` and `ℤⁿ`
  are `Multiplicative ℤ` and `Multiplicative (Fin n → ℤ)` (as in `pi1CircleAt`, `pi1TorusN`), and
  `ℤ/p` is `Multiplicative (ZMod p)`. The first hypothesis of the general lemma is that each
  `x ↦ gx` is continuous; for a group with a topology, `coveringSpaceAction_of_continuousAction`
  takes it from the course's `ContinuousAction`.
* `ℝⁿ` is `Fin n → ℝ` with the product topology (`pi_toMathlib`); `Sⁿ` is the course's `Sphere n`;
  the lens action is on `S³`, the quaternion model of `Week04More` (pairs of pairs).
* `ℝ → S¹` and `z ↦ zⁿ` are not coverings anywhere else in the course: `isCovering_p` and
  `isCovering_pow` are new here, obtained from the orbit-map lemma `isCovering_of_openMap_orbits`
  (an open continuous surjection whose fibres are the orbits of a covering space action).
* In `ex:covering-actions` the book's group `G ⊆ SU(2)` acting by left translation on `S³` is not
  treated (the course has no `SU(2)`); the argument it uses is the general lemma above.
* The monodromy action is the course's right action (`monodromyAction`) of `π₁(S¹, 1)`; the
  isomorphism `π₁(S¹, 1) ≅ ℤ` is `pi1Circle`, and `⟦windLoop k⟧` is the class of the loop
  going `k` times round.

New to Lean? Read `Course/README.md` first.
-/
import Course.Week11Completions
import Course.Week07Spheres
import Course.Week07Degree

universe u v w

set_option warn.classDefReducibility false

namespace Course

open Set Pointwise

noncomputable section

/-! ## Finite groups acting freely on Hausdorff spaces -/

section FiniteFree
variable {Γ : Type w} {E : Type u} [Group Γ] [MulAction Γ E] [tE : TopSpace E]

/-- (`ex:covering-actions`, in part: the general argument) A finite group `Γ` acting freely and by
homeomorphisms on a Hausdorff space `E` is a covering space action (def:covering-space-action).
The book's argument: for `x ∈ E` the `|Γ|` points `gx` are distinct, so they have pairwise disjoint
neighbourhoods `V_g` (`Set.Finite.t2_separation`); then `U = ⋂_g g⁻¹V_g` is an open neighbourhood
of `x` (a finite intersection of open sets, each `x ↦ gx` being continuous), and for `g ≠ 1` the
set `gU` lies in `V_g`, which misses `V_1 ⊇ U`.

Hypotheses: `hE` says `E` is Hausdorff; `hc` that every `x ↦ g • x` is continuous; `hfree` that
`g • x = x` only for `g = 1`. -/
theorem coveringSpaceAction_of_finite_free [Finite Γ] (hE : @T2Space E tE.toMathlib)
    (hc : ∀ g : Γ, Continuous (fun x : E => g • x))
    (hfree : ∀ (g : Γ) (x : E), g • x = x → g = 1) : IsCoveringSpaceAction Γ E := by
  refine ⟨hc, fun x => ?_⟩
  -- From here on `E` carries Mathlib's version of its topology (same open sets, `toMathlib`).
  let _ : TopologicalSpace E := tE.toMathlib
  have : T2Space E := hE
  -- Step 1. The orbit `{gx}` is finite, so its points have pairwise disjoint neighbourhoods `V`.
  obtain ⟨V, hV, hdisj⟩ := (Set.finite_range fun g : Γ => g • x).t2_separation
  -- Step 2. `U = ⋂_g g⁻¹ V(gx)`: the set of `y` with `g y ∈ V(gx)` for every `g`.
  have hcM : ∀ g : Γ, _root_.Continuous (fun y : E => g • y) := fun g =>
    (continuous_iff_mathlib _).mp (hc g)
  refine ⟨⋂ g : Γ, (fun y : E => g • y) ⁻¹' V (g • x), ?_, ?_, ?_⟩
  · -- `U` is open: a finite intersection of the open sets `(g ·)⁻¹ V(gx)`.
    rw [isOpen_iff_mathlib]
    exact isOpen_iInter_of_finite fun g => (hV (g • x)).2.preimage (hcM g)
  · -- `x ∈ U`: `gx ∈ V(gx)`.
    exact mem_iInter.mpr fun g => (hV (g • x)).1
  · -- For `g ≠ 1`, `gU ∩ U = ∅`: a common point lies in `V(gx)` and in `V(x)`, which are disjoint
    -- because `gx ≠ x` (the action is free).
    intro g hg
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hy
    have h1 : g • u ∈ V (g • x) := mem_iInter.mp hu g
    have h2 : g • u ∈ V x := by simpa using mem_iInter.mp hy 1
    have hne : g • x ≠ x := fun h => hg (hfree g x h)
    exact Set.disjoint_left.mp
      (hdisj (mem_range_self g) (⟨1, one_smul Γ x⟩ : x ∈ range fun g : Γ => g • x) hne) h1 h2

/-- (`ex:covering-actions`, in part) The same, for a finite group with a topology acting
continuously in the course's sense (`ContinuousAction`, `def:action`): each `x ↦ gx` is then
continuous (`ContinuousAction.continuous_smul_left`). -/
theorem coveringSpaceAction_of_continuousAction [TopSpace Γ] [ContinuousAction Γ E] [Finite Γ]
    (hE : @T2Space E tE.toMathlib) (hfree : ∀ (g : Γ) (x : E), g • x = x → g = 1) :
    IsCoveringSpaceAction Γ E :=
  coveringSpaceAction_of_finite_free hE (fun g => ContinuousAction.continuous_smul_left g) hfree

end FiniteFree

/-! ## `{±1}` on `Sⁿ`: real projective space -/

/-- The antipodal action of the group of signs `ℤˣ = {±1}` on the sphere `Sⁿ`:
`1 • x = x` and `(-1) • x = -x`. (`-x` is on the sphere since `|-x| = |x| = 1`.) -/
instance antipodalAction (n : ℕ) : MulAction ℤˣ (Sphere n) where
  smul g x := ⟨(g : ℤ) • (x : Rn (n + 1)), by
    have hx : ‖(x : Rn (n + 1))‖ = 1 := by simp
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp [hx]⟩
  one_smul x := Subtype.ext (by
    show ((1 : ℤˣ) : ℤ) • (x : Rn (n + 1)) = x
    simp)
  mul_smul g h x := Subtype.ext (by
    show ((g * h : ℤˣ) : ℤ) • (x : Rn (n + 1)) = (g : ℤ) • ((h : ℤ) • (x : Rn (n + 1)))
    simp [mul_smul])

/-- Unfolding: `g • x` is the vector `g x` of `ℝⁿ⁺¹`, `g = ±1`. -/
theorem antipodal_smul_val (n : ℕ) (g : ℤˣ) (x : Sphere n) :
    ((g • x : Sphere n) : Rn (n + 1)) = (g : ℤ) • (x : Rn (n + 1)) := rfl

/-- `Sⁿ` is Hausdorff (Analysis I: a subspace of a metric space), through the bridge
`sphere_toMathlib`. -/
theorem sphere_t2 (n : ℕ) : @T2Space (Sphere n) (subspace (Sphere n)).toMathlib := by
  rw [sphere_toMathlib]; infer_instance

/-- `ex:covering-actions`, in part: the antipodal action of `{±1}` on `Sⁿ` is a covering space
action, by the general lemma: `Sⁿ` is Hausdorff, `x ↦ -x` is continuous, and `-x = x` is
impossible for `|x| = 1` (it would give `x = 0`). -/
theorem antipodal_isCoveringSpaceAction (n : ℕ) : IsCoveringSpaceAction ℤˣ (Sphere n) := by
  refine coveringSpaceAction_of_finite_free (sphere_t2 n) (fun g => ?_) (fun g x hgx => ?_)
  · -- Continuity: `x ↦ g x` is the restriction of the continuous `v ↦ g v` on `ℝⁿ⁺¹`.
    refine continuous_of_mathlib_eq (sphere_toMathlib n) (sphere_toMathlib n) ?_
    exact _root_.Continuous.subtype_mk
      ((continuous_zsmul (g : ℤ)).comp _root_.continuous_subtype_val) _
  · -- Freeness: if `g = -1` and `-x = x` then `x = 0`, but `|x| = 1`.
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · exfalso
      have h : (-(x : Rn (n + 1))) = (x : Rn (n + 1)) := by
        have := congrArg Subtype.val hgx
        simpa [antipodal_smul_val] using this
      have h0 : (x : Rn (n + 1)) = 0 := by
        have := h; rw [neg_eq_iff_eq_neg] at this
        have h2 : (2 : ℝ) • (x : Rn (n + 1)) = 0 := by
          rw [two_smul]; nth_rewrite 1 [this]; simp
        simpa using h2
      have hx : ‖(x : Rn (n + 1))‖ = 1 := by simp
      rw [h0] at hx; simp at hx

/-- `ex:covering-actions`, in part: `Sⁿ → ℝPⁿ = Sⁿ/{±1}` is a covering map (`quotient_covering`). -/
theorem antipodal_quotient_covering (n : ℕ) : IsCovering (orbitProj ℤˣ (Sphere n)) :=
  quotient_covering (antipodal_isCoveringSpaceAction n)


/-! ## A covering from an open map whose fibres are orbits -/

section OrbitCovering
variable {Γ : Type w} {E : Type u} {B : Type v} [Group Γ] [MulAction Γ E] [TopSpace E] [TopSpace B]

/-- (`ex:covering-actions`, in part: the tool for `ℝ → S¹`, `ℝⁿ → Tⁿ` and `z ↦ zⁿ`) Let `Γ` act on
`E` by a covering space action and let `π : E → B` be continuous, open and onto, with `π x = π y`
exactly when `x` and `y` are in one orbit. Then `π` is a covering map. This is the book's proof of
`prop:quotient-covering` word for word, for `π` in place of the orbit projection `q`: `B` is `E/Γ`
as a space (`π` is open, so a quotient map), but no homeomorphism is built. The sheets over `π(U)`
are the translates `gU`; `π` maps each one bijectively, continuously and openly onto `π(U)`. -/
theorem isCovering_of_openMap_orbits (h : IsCoveringSpaceAction Γ E) {π : E → B}
    (hπc : Continuous π) (hπo : IsOpenMap π) (hπs : Function.Surjective π)
    (hfib : ∀ x y : E, π x = π y ↔ ∃ g : Γ, g • y = x) : IsCovering π := by
  refine ⟨hπc, ?_⟩
  intro b
  obtain ⟨x, rfl⟩ := hπs b
  obtain ⟨U, hU, hxU, hdisj⟩ := h.2 x
  -- Two points of `gU` in one orbit are equal.
  have hinj : ∀ g : Γ, InjOn π (g • U) := by
    rintro g _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hq
    obtain ⟨k, hk⟩ := (hfib _ _).mp hq
    -- `u₁ = (g⁻¹kg) u₂` lies in `U` and in `(g⁻¹kg)U`, so `g⁻¹kg = 1`, so `k = 1`.
    have hk' : (g⁻¹ * k * g) • u₂ = u₁ := by
      have := congrArg (fun z => g⁻¹ • z) hk
      simpa [smul_smul, mul_assoc] using this
    have hk1 : g⁻¹ * k * g = 1 := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj _ hne) ⟨u₂, hu₂, hk'⟩ hu₁
    rw [hk1, one_smul] at hk'
    show g • u₁ = g • u₂
    rw [← hk']
  have hgπ : ∀ (g : Γ) (u : E), π (g • u) = π u := fun g u => (hfib _ _).mpr ⟨g, rfl⟩
  refine ⟨π '' U, ⟨x, hxU, rfl⟩, hπo U hU, range fun g : Γ => g • U, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩; exact h.isOpen_smul hU g
  · -- Distinct translates are disjoint: `gU ∩ g'U ≠ ∅` gives `g'⁻¹g U ∩ U ≠ ∅`, so `g = g'`.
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
  · -- `π⁻¹(π(U)) = ⋃_g gU`.
    ext y
    simp only [mem_preimage, mem_image, mem_sUnion, mem_range]
    constructor
    · rintro ⟨u, hu, huy⟩
      obtain ⟨g, hg⟩ := (hfib _ _).mp huy.symm
      exact ⟨_, ⟨g, rfl⟩, u, hu, hg⟩
    · rintro ⟨_, ⟨g, rfl⟩, u, hu, rfl⟩
      exact ⟨u, hu, (hgπ g u).symm⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨hinj g, ?_, ?_⟩
    · -- `π(gU) = π(U)`.
      ext b
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, (hgπ g u).symm⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨g • u, ⟨u, hu, rfl⟩, hgπ g u⟩
    · -- `W ⊆ π(U)` is open iff `gU ∩ π⁻¹(W)` is: one way `π` is continuous; the other `W` is
      -- the image under the open map `π` of the open set `gU ∩ π⁻¹(W)`.
      intro W hW
      constructor
      · intro hWo
        exact (h.isOpen_smul hU g).inter (hπc W hWo)
      · intro hWo
        have : W = π '' (g • U ∩ π ⁻¹' W) := by
          ext b
          constructor
          · intro hb
            obtain ⟨u, hu, rfl⟩ := hW hb
            exact ⟨g • u, ⟨⟨u, hu, rfl⟩, by show π (g • u) ∈ W; rw [hgπ]; exact hb⟩, hgπ g u⟩
          · rintro ⟨y, ⟨-, hy⟩, rfl⟩
            exact hy
        rw [this]
        exact hπo _ hWo

end OrbitCovering

/-! ## `ℤ` on `ℝ`, `ℤⁿ` on `ℝⁿ`: translation -/

/-- Translation of `ℝ` by `ℤ`: the integer `m` (in `Multiplicative ℤ`) sends `t` to `t + m`. -/
instance intTranslation : MulAction (Multiplicative ℤ) ℝ where
  smul m t := t + ((Multiplicative.toAdd m : ℤ) : ℝ)
  one_smul t := by
    show t + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = t
    simp
  mul_smul a b t := by
    show t + ((Multiplicative.toAdd (a * b) : ℤ) : ℝ) =
      (t + ((Multiplicative.toAdd b : ℤ) : ℝ)) + ((Multiplicative.toAdd a : ℤ) : ℝ)
    rw [toAdd_mul]; push_cast; ring

/-- Unfolding: `m • t = t + m`. -/
theorem intTranslation_smul (m : Multiplicative ℤ) (t : ℝ) :
    m • t = t + ((Multiplicative.toAdd m : ℤ) : ℝ) := rfl

/-- `ex:covering-actions`, in part: `ℤ` acting on `ℝ` by translation is a covering space action:
the open interval `U = (x - ½, x + ½)` has `U + m` disjoint from `U` for every integer `m ≠ 0`. -/
theorem translation_real_isCoveringSpaceAction : IsCoveringSpaceAction (Multiplicative ℤ) ℝ := by
  refine ⟨fun g => continuous_of_mathlib_eq real_toMathlib real_toMathlib
    (by simp only [intTranslation_smul]; fun_prop), fun x => ?_⟩
  refine ⟨Ioo (x - 1 / 2) (x + 1 / 2), ?_, ⟨by linarith, by linarith⟩, fun g hg => ?_⟩
  · -- An open interval is open (Analysis I), through the bridge `real_toMathlib`.
    rw [isOpen_iff_mathlib, real_toMathlib]; exact isOpen_Ioo
  · -- A common point of `U` and `U + m` would give `|m| < 1`, so `m = 0`.
    rw [Set.disjoint_left]
    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩ ⟨h1, h2⟩
    apply hg
    have h1' : x - 1 / 2 < u + ((Multiplicative.toAdd g : ℤ) : ℝ) := h1
    have h2' : u + ((Multiplicative.toAdd g : ℤ) : ℝ) < x + 1 / 2 := h2
    have hm1 : ((Multiplicative.toAdd g : ℤ) : ℝ) < 1 := by linarith
    have hm2 : (-1 : ℝ) < ((Multiplicative.toAdd g : ℤ) : ℝ) := by linarith
    have hm1' : Multiplicative.toAdd g < 1 := by exact_mod_cast hm1
    have hm2' : -1 < Multiplicative.toAdd g := by exact_mod_cast hm2
    exact toAdd_eq_zero.mp (by omega)

/-- Translation of `ℝⁿ = Fin n → ℝ` by `ℤⁿ = Fin n → ℤ` (integer vectors): `v` sends `x` to
`x + v`, coordinatewise. -/
instance latticeTranslation (n : ℕ) : MulAction (Multiplicative (Fin n → ℤ)) (Fin n → ℝ) where
  smul v x := fun i => x i + ((Multiplicative.toAdd v i : ℤ) : ℝ)
  one_smul x := by
    funext i
    show x i + ((Multiplicative.toAdd (1 : Multiplicative (Fin n → ℤ)) i : ℤ) : ℝ) = x i
    simp
  mul_smul a b x := by
    funext i
    show x i + ((Multiplicative.toAdd (a * b) i : ℤ) : ℝ) =
      (x i + ((Multiplicative.toAdd b i : ℤ) : ℝ)) + ((Multiplicative.toAdd a i : ℤ) : ℝ)
    rw [toAdd_mul, Pi.add_apply]; push_cast; ring

/-- Unfolding: `(v • x) i = x i + v i`. -/
theorem latticeTranslation_smul (n : ℕ) (v : Multiplicative (Fin n → ℤ)) (x : Fin n → ℝ)
    (i : Fin n) :
    (v • x) i = x i + ((Multiplicative.toAdd v i : ℤ) : ℝ) := rfl

/-- **Bridge.** The course topology of `ℝⁿ = Fin n → ℝ` (the product topology) is Mathlib's. -/
theorem piReal_toMathlib (n : ℕ) :
    (inferInstance : TopSpace (Fin n → ℝ)).toMathlib =
      (inferInstance : TopologicalSpace (Fin n → ℝ)) := by
  rw [pi_toMathlib]
  -- The factors carry the topology of `ℝ`, which is Mathlib's (`real_toMathlib`).
  exact congrArg (fun m : TopologicalSpace ℝ =>
    @Pi.topologicalSpace (Fin n) (fun _ => ℝ) (fun _ => m))
    real_toMathlib

/-- **Bridge.** The course topology of `ℝ × ℝ` is Mathlib's. -/
theorem prodReal_toMathlib :
    (inferInstance : TopSpace (ℝ × ℝ)).toMathlib = (inferInstance : TopologicalSpace (ℝ × ℝ)) := by
  rw [prod_toMathlib, real_toMathlib]

/-- `ex:covering-actions`, in part: `ℤⁿ` acting on `ℝⁿ` by translation is a covering space action:
the open ball `U` of radius `½` (for the sup metric: every coordinate within `½`) about `x` has
`U + v` disjoint from `U` for every integer vector `v ≠ 0`, since some coordinate `vᵢ` has
`|vᵢ| ≥ 1`. -/
theorem translation_isCoveringSpaceAction (n : ℕ) :
    IsCoveringSpaceAction (Multiplicative (Fin n → ℤ)) (Fin n → ℝ) := by
  refine ⟨fun g => continuous_of_mathlib_eq (piReal_toMathlib n) (piReal_toMathlib n)
    (continuous_pi fun i => by
      show _root_.Continuous fun x : Fin n → ℝ => x i + ((Multiplicative.toAdd g i : ℤ) : ℝ)
      fun_prop), fun x => ?_⟩
  refine ⟨Metric.ball x (1 / 2), ?_, Metric.mem_ball_self (by norm_num), fun g hg => ?_⟩
  · rw [isOpen_iff_mathlib, piReal_toMathlib]; exact Metric.isOpen_ball
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ h2
    apply hg
    -- Every coordinate: `|uᵢ - xᵢ| < ½` and `|uᵢ + gᵢ - xᵢ| < ½`, so `|gᵢ| < 1`, so `gᵢ = 0`.
    have hu' := (dist_pi_lt_iff (by norm_num)).mp (Metric.mem_ball.mp hu)
    have h2' := (dist_pi_lt_iff (by norm_num)).mp (Metric.mem_ball.mp h2)
    refine toAdd_eq_zero.mp (funext fun i => ?_)
    have a1 := hu' i
    have a2 := h2' i
    rw [Real.dist_eq, abs_lt] at a1 a2
    have a2' : -(1 / 2) < u i + ((Multiplicative.toAdd g i : ℤ) : ℝ) - x i ∧
        u i + ((Multiplicative.toAdd g i : ℤ) : ℝ) - x i < 1 / 2 := a2
    have hm1 : ((Multiplicative.toAdd g i : ℤ) : ℝ) < 1 := by
      linarith [a1.1, a1.2, a2'.1, a2'.2]
    have hm2 : (-1 : ℝ) < ((Multiplicative.toAdd g i : ℤ) : ℝ) := by
      linarith [a1.1, a1.2, a2'.1, a2'.2]
    have hm1' : Multiplicative.toAdd g i < 1 := by exact_mod_cast hm1
    have hm2' : -1 < Multiplicative.toAdd g i := by exact_mod_cast hm2
    show Multiplicative.toAdd g i = 0
    omega

/-! ## `ℝ → S¹` is a covering -/

/-- `p : ℝ → S¹` is open: let `V ⊆ ℝ` be open and `z = p(t)` with `t ∈ V`. Take an arc `S¹ ∖ {±1}`
containing `z`; over it `p` has the inverse `σ` (`sec`), continuous (`continuous_sec`), and
`t = σ(z) + n` for an integer `n` (`p_eq_iff_of_mem_arc`). Then `{w ∈ arc : σ(w) + n ∈ V}` is an
open neighbourhood of `z`, and `p(σ(w) + n) = w` puts it inside `p(V)`. -/
theorem isOpenMap_p : IsOpenMap p := by
  intro V hV
  refine isOpen_of_forall_nhd ?_
  rintro _ ⟨t, htV, rfl⟩
  obtain ⟨b, hb⟩ := arc_cover (p t)
  obtain ⟨n, hn⟩ := (p_eq_iff_of_mem_arc hb t).mp rfl
  -- The function `w ↦ σ(w) + n` on the arc, continuous.
  have hg : @_root_.Continuous (arc b) ℝ (inferInstance : TopologicalSpace (arc b))
      (inferInstance : TopologicalSpace ℝ) (fun w => sec b w.1 + n) :=
    (mathlib_continuous_of_eq (subS1_toMathlib _) real_toMathlib (continuous_sec b)).add
      _root_.continuous_const
  have hVm : _root_.IsOpen V := by
    have := (isOpen_iff_mathlib V).mp hV; rwa [real_toMathlib] at this
  have harc : _root_.IsOpen (arc b) := by
    have := (isOpen_iff_mathlib _).mp (isOpen_arc b); rwa [S1_toMathlib] at this
  refine ⟨Subtype.val '' ((fun w : arc b => sec b w.1 + n) ⁻¹' V), ?_, ⟨⟨p t, hb⟩, ?_, rfl⟩, ?_⟩
  · rw [isOpen_iff_mathlib, S1_toMathlib]
    exact harc.isOpenMap_subtype_val _ (hg.isOpen_preimage V hVm)
  · show sec b (p t) + n ∈ V
    rw [← hn]; exact htV
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨sec b w.1 + n, hw, ?_⟩
    rw [p_add_int, p_sec w.2]

/-- `ex:monodromy`, in part (the covering the example needs): `p : ℝ → S¹` is a covering map. It is
the orbit map of the translation action of `ℤ` on `ℝ` (`translation_real_isCoveringSpaceAction`):
`p` is continuous, open (`isOpenMap_p`) and onto, and `p(t) = p(s)` exactly when `t - s ∈ ℤ`
(`p_eq_iff`); so `isCovering_of_openMap_orbits` applies. -/
theorem isCovering_p : IsCovering p :=
  isCovering_of_openMap_orbits translation_real_isCoveringSpaceAction continuous_p isOpenMap_p
    (fun z => by obtain ⟨a, ha⟩ := p_surjective z; exact ⟨a, ha⟩)
    (fun x y => by
      rw [p_eq_iff]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨Multiplicative.ofAdd (-n), by rw [intTranslation_smul]; simp; linarith⟩
      · rintro ⟨g, hg⟩
        exact ⟨-Multiplicative.toAdd g, by
          rw [intTranslation_smul] at hg; push_cast; linarith⟩)


/-! ## The monodromy action of `π₁(S¹, 1)` (`ex:monodromy`) -/

section Monodromy

/-- Every class of loops at `1` in `S¹` is `[s ↦ e^{2πiks}]` for one integer `k`, its degree:
`pi1Circle` is one to one and sends `[windLoop k]` to `k` (`pi1Circle_mk`, `degLoop_windLoop`). -/
theorem pi1_eq_windLoop (a : pi1 (1 : S1)) :
    a = (⟦windLoop (Multiplicative.toAdd (pi1Circle a))⟧ : pi1 (1 : S1)) := by
  apply pi1Circle.injective
  rw [pi1Circle_mk, degLoop_windLoop]
  rfl

/-- The point of the fibre of `ℝ → S¹` over `1` is an integer: `p(t) = 1 = p(0)` gives
`t - 0 ∈ ℤ` (`p_eq_iff`). -/
theorem fibre_exp_int (e : Fibre isCovering_p (1 : S1)) : ∃ m : ℤ, e.1 = m := by
  have h : p 0 = p e.1 := by rw [p_zero]; exact e.2.symm
  obtain ⟨m, hm⟩ := p_eq_iff.mp h
  exact ⟨m, by linarith⟩

/-- `ex:monodromy`, in part: the lift of the loop `[s ↦ e^{2πiks}]` from the integer `m` is
`s ↦ m + ks`, so it ends at `m + k`: the monodromy action of `π₁(S¹, 1)` on the fibre `p⁻¹(1) = ℤ`
of `ℝ → S¹` is by translation. Here `e` is the point `m` of the fibre. -/
theorem monodromy_exp_apply (k : ℤ) (e : Fibre isCovering_p (1 : S1)) (m : ℤ) (hm : e.1 = m) :
    (MulOpposite.op (⟦windLoop k⟧ : pi1 (1 : S1)) • e).1 = (m : ℝ) + k := by
  rw [smul_def]
  show liftEnd isCovering_p (windLoop k) e = _
  rw [liftEnd_eq_of_fun isCovering_p (windLoop k) e (g := fun s : I => (m : ℝ) + k * (s : ℝ))
    (continuous_of_mathlib_eq I_toMathlib real_toMathlib (by fun_prop))
    (fun s => by
      show p ((m : ℝ) + k * (s : ℝ)) = p ((k : ℝ) * (s : ℝ))
      rw [add_comm, p_add_int])
    (by simp [hm])]
  simp

/-- The fibre of `ℝ → S¹` over `1` is `ℤ`: the point `m ∈ ℤ ⊆ ℝ` has `p(m) = 1` (`p_int`). -/
def expFibreEquiv : Fibre isCovering_p (1 : S1) ≃ ℤ where
  toFun e := Classical.choose (fibre_exp_int e)
  invFun m := ⟨(m : ℝ), p_int m⟩
  left_inv e := Fibre.ext (by simp only; exact (Classical.choose_spec (fibre_exp_int e)).symm)
  right_inv m := by
    have h := Classical.choose_spec
      (fibre_exp_int (⟨(m : ℝ), p_int m⟩ : Fibre isCovering_p (1 : S1)))
    have h' : ((m : ℤ) : ℝ) =
        ((Classical.choose
          (fibre_exp_int (⟨(m : ℝ), p_int m⟩ : Fibre isCovering_p (1 : S1))) : ℤ) : ℝ) := h
    exact (Int.cast_injective h').symm

/-- `ex:monodromy`, in part: for `ℝ → S¹` the monodromy action of `π₁(S¹, 1) ≅ ℤ` on the fibre `ℤ`
is translation: `m · a = m + (the degree of a)`. -/
theorem monodromy_exp_translation (a : pi1 (1 : S1)) (e : Fibre isCovering_p (1 : S1)) :
    expFibreEquiv (MulOpposite.op a • e) =
      expFibreEquiv e + Multiplicative.toAdd (pi1Circle a) := by
  set m := expFibreEquiv e with hm
  have hem : e.1 = m := Classical.choose_spec (fibre_exp_int e)
  have hmo := monodromy_exp_apply (Multiplicative.toAdd (pi1Circle a)) e m hem
  rw [← pi1_eq_windLoop] at hmo
  have h2 : (expFibreEquiv.symm (m + Multiplicative.toAdd (pi1Circle a))).1 =
      (MulOpposite.op a • e).1 := by
    rw [hmo]; simp [expFibreEquiv]
  have := congrArg expFibreEquiv (Fibre.ext h2)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- `ex:monodromy`, in part: the action of `π₁(S¹, 1)` on the fibre `ℤ` of `ℝ → S¹` is free: the
class of a loop that fixes a point of the fibre is `1`, because its degree `k` satisfies
`m + k = m`. (The stabiliser of a point is trivial: `p_* π₁(ℝ) = 1`.) -/
theorem monodromy_exp_free (a : pi1 (1 : S1)) (e : Fibre isCovering_p (1 : S1))
    (h : MulOpposite.op a • e = e) : a = 1 := by
  have h1 := monodromy_exp_translation a e
  rw [h] at h1
  have h0 : Multiplicative.toAdd (pi1Circle a) = 0 := by omega
  have : pi1Circle a = 1 := toAdd_eq_zero.mp h0
  simpa using (pi1Circle.map_eq_one_iff).mp this

/-- `ex:monodromy`, in part (the stabiliser form of freeness): the stabiliser of every point of
the fibre of `ℝ → S¹` is trivial. -/
theorem monodromy_exp_stabilizer (e : Fibre isCovering_p (1 : S1)) :
    MulAction.stabilizer (pi1 (1 : S1))ᵐᵒᵖ e = ⊥ := by
  ext a
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · intro h
    have := monodromy_exp_free a.unop e (by simpa using h)
    rw [← MulOpposite.op_unop a, this]; rfl
  · rintro rfl; exact one_smul _ _


/-! ### `z ↦ zⁿ` is a covering, the quotient of `S¹` by the rotations of order `n` -/

section Rotations

open Real

/-- The rotation of `S¹` through the angle `2πc`: `(x, y) ↦ (x cos 2πc - y sin 2πc,
x sin 2πc + y cos 2πc)`, on `S¹` since `(a x - b y)² + (b x + a y)² = (a² + b²)(x² + y²)`. -/
def rotS1 (c : ℝ) (z : S1) : S1 :=
  ⟨(cos (2 * π * c) * z.1.1 - sin (2 * π * c) * z.1.2,
    sin (2 * π * c) * z.1.1 + cos (2 * π * c) * z.1.2), by
    have h1 := S1.sq_add_sq z
    have h2 := cos_sq_add_sin_sq (2 * π * c)
    show (cos (2 * π * c) * z.1.1 - sin (2 * π * c) * z.1.2) ^ 2 +
      (sin (2 * π * c) * z.1.1 + cos (2 * π * c) * z.1.2) ^ 2 = 1
    calc _ = (cos (2 * π * c) ^ 2 + sin (2 * π * c) ^ 2) * (z.1.1 ^ 2 + z.1.2 ^ 2) := by ring
      _ = 1 := by rw [h1, h2, one_mul]⟩

/-- The rotation through `2πc` sends `e^{2πit}` to `e^{2πi(t + c)}`: the addition formulas for
`cos` and `sin` (Analysis I). -/
theorem rotS1_p (c t : ℝ) : rotS1 c (p t) = p (t + c) := by
  apply S1.ext'
  · show cos (2 * π * c) * cos (2 * π * t) - sin (2 * π * c) * sin (2 * π * t) =
      cos (2 * π * (t + c))
    rw [show 2 * π * (t + c) = 2 * π * t + 2 * π * c by ring, cos_add]; ring
  · show sin (2 * π * c) * cos (2 * π * t) + cos (2 * π * c) * sin (2 * π * t) =
      sin (2 * π * (t + c))
    rw [show 2 * π * (t + c) = 2 * π * t + 2 * π * c by ring, sin_add]; ring

/-- Every rotation is continuous (the coordinates are continuous functions of `x`, `y`). -/
theorem continuous_rotS1 (c : ℝ) : Continuous (rotS1 c) :=
  continuous_of_mathlib_eq S1_toMathlib S1_toMathlib
    (_root_.Continuous.subtype_mk (by fun_prop) _)

/-- Rotating twice is rotating through the sum of the angles. -/
theorem rotS1_add (c c' : ℝ) (z : S1) : rotS1 c (rotS1 c' z) = rotS1 (c' + c) z := by
  obtain ⟨t, rfl⟩ := p_surjective z
  rw [rotS1_p, rotS1_p, rotS1_p, add_assoc]

/-- Rotating through `0` does nothing. -/
theorem rotS1_zero (z : S1) : rotS1 0 z = z := by
  obtain ⟨t, rfl⟩ := p_surjective z
  rw [rotS1_p, add_zero]

/-- Rotating through a whole number of turns does nothing. -/
theorem rotS1_add_int (c : ℝ) (m : ℤ) (z : S1) : rotS1 (c + m) z = rotS1 c z := by
  obtain ⟨t, rfl⟩ := p_surjective z
  rw [rotS1_p, rotS1_p, ← add_assoc, p_add_int]

/-- A rotation fixes a point exactly when it is a whole number of turns. -/
theorem rotS1_eq_self_iff (c : ℝ) (z : S1) : rotS1 c z = z ↔ ∃ m : ℤ, c = m := by
  obtain ⟨t, rfl⟩ := p_surjective z
  rw [rotS1_p, eq_comm, p_eq_iff]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by linarith⟩

variable (n : ℕ) [NeZero n]

/-- The rotation of `S¹` by `k/n` turns, for `k ∈ ℤ/n`, using the representative `0 ≤ k.val < n`. -/
def rotZ (k : ZMod n) (z : S1) : S1 := rotS1 ((k.val : ℝ) / n) z

/-- Rotating by the class of an integer `m` is rotating through `m/n` turns: the representative
differs from `m` by a multiple of `n`. -/
theorem rotZ_intCast (m : ℤ) (z : S1) : rotZ n (m : ZMod n) z = rotS1 ((m : ℝ) / n) z := by
  unfold rotZ
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h : (((m : ZMod n).val : ℤ)) = m % n := by
    rw [ZMod.val_intCast]
  have h2 : (((m : ZMod n).val : ℝ)) = (m : ℝ) - n * ((m / (n : ℤ) : ℤ) : ℝ) := by
    have := congrArg (fun a : ℤ => (a : ℝ)) h
    simp only [Int.cast_natCast] at this
    rw [this, Int.emod_def]; push_cast; ring
  have h3 : (((m : ZMod n).val : ℝ)) / n = (m : ℝ) / n + ((-(m / (n : ℤ)) : ℤ) : ℝ) := by
    rw [h2]; push_cast; field_simp; ring
  rw [h3, rotS1_add_int]

/-- The rotations of order `n` form a group action: `ℤ/n` rotates `S¹` by `k/n` turns. -/
instance rotAction : MulAction (Multiplicative (ZMod n)) S1 where
  smul k z := rotZ n (Multiplicative.toAdd k) z
  one_smul z := by
    show rotZ n 0 z = z
    simp [rotZ, rotS1_zero]
  mul_smul a b z := by
    show rotZ n (Multiplicative.toAdd a + Multiplicative.toAdd b) z =
      rotZ n (Multiplicative.toAdd a) (rotZ n (Multiplicative.toAdd b) z)
    have e1 : Multiplicative.toAdd a + Multiplicative.toAdd b =
        (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val : ℤ) : ZMod n) := by
      push_cast; simp
    rw [e1, rotZ_intCast]
    unfold rotZ
    rw [rotS1_add]
    congr 1
    push_cast; ring

/-- Unfolding: `k • z` is the rotation by `k/n` turns. -/
theorem rotAction_smul (k : Multiplicative (ZMod n)) (z : S1) :
    k • z = rotS1 (((Multiplicative.toAdd k).val : ℝ) / n) z := rfl

end Rotations


section PowCovering

open Real

variable (n : ℕ) [NeZero n]

/-- `S¹` is Hausdorff: it is a subspace of the plane (Mathlib: `T2Space` of a subtype). -/
theorem s1_t2 : @T2Space S1 (subspace S1).toMathlib := by
  rw [S1_toMathlib]; infer_instance

/-- The action of `ℤ/n` on `S¹` by rotations is free: a rotation by `k/n` turns, `0 ≤ k < n`, fixes
a point only when `k/n` is a whole number, which forces `k = 0`. -/
theorem rotAction_free (k : Multiplicative (ZMod n)) (z : S1) (h : k • z = z) : k = 1 := by
  obtain ⟨m, hm⟩ := (rotS1_eq_self_iff _ z).mp h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h2 : (((Multiplicative.toAdd k).val : ℕ) : ℝ) = m * n := by
    field_simp at hm; linarith
  have h3 : (((Multiplicative.toAdd k).val : ℕ) : ℤ) = m * n := by exact_mod_cast h2
  have hlt : ((Multiplicative.toAdd k).val : ℤ) < n := by exact_mod_cast ZMod.val_lt _
  have hnpos : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h0 : (0 : ℤ) ≤ ((Multiplicative.toAdd k).val : ℤ) := by positivity
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · nlinarith
    · nlinarith
  rw [hm0, zero_mul] at h3
  exact toAdd_eq_zero.mp ((ZMod.val_eq_zero _).mp (by exact_mod_cast h3))

/-- (`ex:monodromy`, in part: a helper) The rotations of order `n` (`ℤ/n` acting on `S¹`) are a
covering space action, by the lemma on finite free actions on Hausdorff spaces
(`coveringSpaceAction_of_finite_free`); it makes `z ↦ zⁿ` a covering (`isCovering_pow`). -/
theorem rotAction_isCoveringSpaceAction :
    IsCoveringSpaceAction (Multiplicative (ZMod n)) S1 :=
  coveringSpaceAction_of_finite_free s1_t2 (fun _ => continuous_rotS1 _)
    (fun g z h => rotAction_free n g z h)

/-- `z ↦ zⁿ` is an open map for `n ≠ 0`: `zⁿ ∘ p = p ∘ (n ·)`, `p` is open (`isOpenMap_p`), and
multiplication by `n` is open on `ℝ` (Mathlib: `Homeomorph.mulLeft₀`). -/
theorem isOpenMap_pow (m : ℤ) (hm : m ≠ 0) : IsOpenMap (S1.pow m) := by
  intro V hV
  have himg : S1.pow m '' V = p '' ((fun t : ℝ => (m : ℝ) * t) '' (p ⁻¹' V)) := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, rfl⟩ := p_surjective w
      exact ⟨m * t, ⟨t, hw, rfl⟩, (S1.pow_p m t).symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨p t, ht, S1.pow_p m t⟩
  rw [himg]
  refine isOpenMap_p _ ?_
  have hVm : _root_.IsOpen (p ⁻¹' V) := by
    have := (isOpen_iff_mathlib _).mp (continuous_p V hV)
    rwa [real_toMathlib] at this
  rw [isOpen_iff_mathlib, real_toMathlib]
  exact (Homeomorph.mulLeft₀ (m : ℝ) (by exact_mod_cast hm)).isOpenMap _ hVm

/-- `ex:monodromy`, in part (the covering the example needs): `z ↦ zⁿ` is a covering map of `S¹`,
for `n ≥ 1`. It is the orbit map of the rotations of order `n`
(`rotAction_isCoveringSpaceAction`): continuous, open (`isOpenMap_pow`), onto
(`zⁿ(e^{2πit/n}) = e^{2πit}`), and `zⁿ = wⁿ` exactly when `z`, `w` differ by a rotation by `k/n`
turns (`p_eq_iff`), so `isCovering_of_openMap_orbits` applies. -/
theorem isCovering_pow : IsCovering (S1.pow (n : ℤ)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine isCovering_of_openMap_orbits (rotAction_isCoveringSpaceAction n) (S1.continuous_pow _)
    (isOpenMap_pow _ (by exact_mod_cast NeZero.ne n)) (fun z => ?_) (fun x y => ?_)
  · obtain ⟨t, rfl⟩ := p_surjective z
    refine ⟨p (t / n), ?_⟩
    rw [S1.pow_p]
    congr 1
    push_cast; field_simp
  · obtain ⟨s, rfl⟩ := p_surjective x
    obtain ⟨t, rfl⟩ := p_surjective y
    rw [S1.pow_p, S1.pow_p, p_eq_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨Multiplicative.ofAdd ((-m : ℤ) : ZMod n), ?_⟩
      show rotZ n ((-m : ℤ) : ZMod n) (p t) = p s
      rw [rotZ_intCast, rotS1_p, p_eq_iff]
      refine ⟨0, ?_⟩
      push_cast at hm ⊢
      field_simp
      linarith
    · rintro ⟨g, hg⟩
      rw [rotAction_smul, rotS1_p, p_eq_iff] at hg
      obtain ⟨j, hj⟩ := hg
      refine ⟨-(n * j + (Multiplicative.toAdd g).val), ?_⟩
      push_cast
      have hj' : s - (t + ((Multiplicative.toAdd g).val : ℝ) / n) = j := hj
      field_simp at hj'
      linarith

end PowCovering


section PowMonodromy

variable (n : ℕ) [NeZero n]

/-- The points of the fibre of `z ↦ zⁿ` over `1` are the `n`-th roots of unity `e^{2πij/n}`:
`p(t)ⁿ = p(nt) = 1 = p(0)` gives `nt ∈ ℤ` (`p_eq_iff`). -/
theorem fibre_pow (e : Fibre (isCovering_pow n) (1 : S1)) : ∃ j : ℤ, e.1 = p ((j : ℝ) / n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨t, ht⟩ := p_surjective e.1
  have h1 : S1.pow (n : ℤ) (p t) = 1 := by rw [ht]; exact e.2
  rw [S1.pow_p, ← p_zero, eq_comm, p_eq_iff] at h1
  obtain ⟨m, hm⟩ := h1
  refine ⟨m, ?_⟩
  rw [← ht]
  congr 1
  push_cast at hm ⊢
  field_simp
  linarith

/-- `ex:monodromy`, in part: the lift of the loop `[s ↦ e^{2πiks}]` to the cover `z ↦ zⁿ` from
`e^{2πij/n}` is `s ↦ e^{2πi(j + ks)/n}`, so it ends at `e^{2πi(j+k)/n}`: the monodromy action of
the loop of degree `k` on the fibre `p⁻¹(1)` (the `n`-th roots of unity) is the rotation by `k/n`
turns. -/
theorem monodromy_pow_apply (k : ℤ) (e : Fibre (isCovering_pow n) (1 : S1)) (j : ℤ)
    (hj : e.1 = p ((j : ℝ) / n)) :
    (MulOpposite.op (⟦windLoop k⟧ : pi1 (1 : S1)) • e).1 = rotS1 ((k : ℝ) / n) e.1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [smul_def]
  show liftEnd (isCovering_pow n) (windLoop k) e = _
  have hc : Continuous (fun s : I => p (((j : ℝ) + k * (s : ℝ)) / n)) :=
    continuous_of_mathlib_eq I_toMathlib S1_toMathlib
      ((mathlib_continuous_of_eq real_toMathlib S1_toMathlib continuous_p).comp
        (by fun_prop : _root_.Continuous
          (fun s : I => ((j : ℝ) + k * (s : ℝ)) / n)))
  rw [liftEnd_eq_of_fun (isCovering_pow n) (windLoop k) e hc
    (fun s => by
      show S1.pow (n : ℤ) (p (((j : ℝ) + k * (s : ℝ)) / n)) = p ((k : ℝ) * (s : ℝ))
      rw [S1.pow_p]
      have : (((n : ℤ) : ℝ)) * (((j : ℝ) + k * (s : ℝ)) / n) = (k : ℝ) * (s : ℝ) + j := by
        push_cast; field_simp; ring
      rw [this, p_add_int])
    (by simp [hj])]
  rw [hj, rotS1_p]
  congr 1
  simp only [Set.Icc.coe_one, mul_one]
  ring

/-- `ex:monodromy`, in part: the same, written with the rotation action of `ℤ/n` on `S¹`: the loop
of degree `k` acts on the fibre of `z ↦ zⁿ` as the rotation `k mod n` (`rotAction`). So `π₁(S¹)`
acts on the `n` points over `1` through the quotient `ℤ → ℤ/n`. -/
theorem monodromy_pow_rotation (k : ℤ) (e : Fibre (isCovering_pow n) (1 : S1)) :
    (MulOpposite.op (⟦windLoop k⟧ : pi1 (1 : S1)) • e).1 =
      (Multiplicative.ofAdd (k : ZMod n)) • e.1 := by
  obtain ⟨j, hj⟩ := fibre_pow n e
  rw [monodromy_pow_apply n k e j hj]
  exact (rotZ_intCast n k e.1).symm

/-- `ex:monodromy`, in part: the stabiliser of a point of the fibre of `z ↦ zⁿ`. A class
`a ∈ π₁(S¹, 1) ≅ ℤ` of degree `d` fixes a point of the fibre exactly when `n` divides `d`:
the stabiliser is `nℤ`. -/
theorem monodromy_pow_fixed_iff (a : pi1 (1 : S1)) (e : Fibre (isCovering_pow n) (1 : S1)) :
    MulOpposite.op a • e = e ↔ (n : ℤ) ∣ Multiplicative.toAdd (pi1Circle a) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨j, hj⟩ := fibre_pow n e
  have h := monodromy_pow_apply n (Multiplicative.toAdd (pi1Circle a)) e j hj
  rw [← pi1_eq_windLoop] at h
  constructor
  · intro he
    have h2 : rotS1 (((Multiplicative.toAdd (pi1Circle a) : ℤ) : ℝ) / n) e.1 = e.1 := by
      rw [← h, he]
    obtain ⟨m, hm⟩ := (rotS1_eq_self_iff _ _).mp h2
    refine ⟨m, ?_⟩
    field_simp at hm
    exact_mod_cast hm
  · rintro ⟨m, hm⟩
    apply Fibre.ext
    rw [h]
    exact (rotS1_eq_self_iff _ _).mpr ⟨m, by rw [hm]; push_cast; field_simp⟩

/-- `ex:monodromy`, in part (the stabiliser as a subgroup): the stabiliser of every point of the
fibre of `z ↦ zⁿ` is `{a | n ∣ deg a} = nℤ` inside `π₁(S¹, 1) ≅ ℤ`. -/
theorem monodromy_pow_stabilizer (e : Fibre (isCovering_pow n) (1 : S1))
    (a : (pi1 (1 : S1))ᵐᵒᵖ) :
    a ∈ MulAction.stabilizer (pi1 (1 : S1))ᵐᵒᵖ e ↔
      (n : ℤ) ∣ Multiplicative.toAdd (pi1Circle a.unop) := by
  rw [MulAction.mem_stabilizer_iff]
  have := monodromy_pow_fixed_iff n a.unop e
  rwa [MulOpposite.op_unop] at this

/-- `ex:monodromy`, in part: the action of `π₁(S¹, 1)` on the `n` points over `1` is transitive:
the loop of degree `j' - j` carries `e^{2πij/n}` to `e^{2πij'/n}`. -/
theorem monodromy_pow_transitive (e e' : Fibre (isCovering_pow n) (1 : S1)) :
    ∃ a : (pi1 (1 : S1))ᵐᵒᵖ, a • e = e' := by
  obtain ⟨j, hj⟩ := fibre_pow n e
  obtain ⟨j', hj'⟩ := fibre_pow n e'
  refine ⟨MulOpposite.op ⟦windLoop (j' - j)⟧, Fibre.ext ?_⟩
  rw [monodromy_pow_apply n (j' - j) e j hj, hj, hj', rotS1_p]
  congr 1
  push_cast; ring

end PowMonodromy


/-! ### The lens space action on `S³` -/

section Lens

open Real

/-- The rotation of the plane `ℝ² = ℂ` through the angle `2πc`: multiplication by `e^{2πic}`. -/
def rotPlane (c : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (cos (2 * π * c) * v.1 - sin (2 * π * c) * v.2, sin (2 * π * c) * v.1 + cos (2 * π * c) * v.2)

/-- A rotation of the plane keeps `x² + y²`. -/
theorem rotPlane_normSq (c : ℝ) (v : ℝ × ℝ) :
    (rotPlane c v).1 ^ 2 + (rotPlane c v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  have h2 := cos_sq_add_sin_sq (2 * π * c)
  show (cos (2 * π * c) * v.1 - sin (2 * π * c) * v.2) ^ 2 +
      (sin (2 * π * c) * v.1 + cos (2 * π * c) * v.2) ^ 2 = v.1 ^ 2 + v.2 ^ 2
  calc _ = (cos (2 * π * c) ^ 2 + sin (2 * π * c) ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by ring
    _ = _ := by rw [h2, one_mul]

/-- Rotating twice is rotating through the sum of the angles (addition formulas). -/
theorem rotPlane_add (c c' : ℝ) (v : ℝ × ℝ) :
    rotPlane c (rotPlane c' v) = rotPlane (c' + c) v := by
  apply Prod.ext
  · show cos (2 * π * c) * (cos (2 * π * c') * v.1 - sin (2 * π * c') * v.2) -
      sin (2 * π * c) * (sin (2 * π * c') * v.1 + cos (2 * π * c') * v.2) =
      cos (2 * π * (c' + c)) * v.1 - sin (2 * π * (c' + c)) * v.2
    rw [show 2 * π * (c' + c) = 2 * π * c' + 2 * π * c by ring, cos_add, sin_add]; ring
  · show sin (2 * π * c) * (cos (2 * π * c') * v.1 - sin (2 * π * c') * v.2) +
      cos (2 * π * c) * (sin (2 * π * c') * v.1 + cos (2 * π * c') * v.2) =
      sin (2 * π * (c' + c)) * v.1 + cos (2 * π * (c' + c)) * v.2
    rw [show 2 * π * (c' + c) = 2 * π * c' + 2 * π * c by ring, cos_add, sin_add]; ring

/-- Rotating through a whole number of turns does nothing (`2π`-periodicity). -/
theorem rotPlane_add_int (c : ℝ) (m : ℤ) (v : ℝ × ℝ) : rotPlane (c + m) v = rotPlane c v := by
  have h : 2 * π * (c + m) = 2 * π * c + m * (2 * π) := by ring
  unfold rotPlane
  rw [h, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Rotating through `0` does nothing. -/
theorem rotPlane_zero (v : ℝ × ℝ) : rotPlane 0 v = v := by
  unfold rotPlane; simp

/-- A rotation fixes a nonzero vector only if it is through a whole number of turns: if `A = cos θ
- 1` and `B = sin θ`, then `(A x - B y, B x + A y) = 0` gives `(A² + B²)(x² + y²) = 0`, so
`cos θ = 1`, which happens only at multiples of `2π` (Analysis I). -/
theorem rotPlane_eq_self (c : ℝ) (v : ℝ × ℝ) (hv : v ≠ 0) (h : rotPlane c v = v) :
    ∃ m : ℤ, c = m := by
  have h1 : cos (2 * π * c) * v.1 - sin (2 * π * c) * v.2 = v.1 := congrArg Prod.fst h
  have h2 : sin (2 * π * c) * v.1 + cos (2 * π * c) * v.2 = v.2 := congrArg Prod.snd h
  have hpos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra hneg
    have a1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have a2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hv (Prod.ext a1 a2)
  have key : ((cos (2 * π * c) - 1) ^ 2 + sin (2 * π * c) ^ 2) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
    have e : ((cos (2 * π * c) - 1) ^ 2 + sin (2 * π * c) ^ 2) * (v.1 ^ 2 + v.2 ^ 2) =
        ((cos (2 * π * c) - 1) * v.1 - sin (2 * π * c) * v.2) ^ 2 +
        (sin (2 * π * c) * v.1 + (cos (2 * π * c) - 1) * v.2) ^ 2 := by ring
    rw [e, show (cos (2 * π * c) - 1) * v.1 - sin (2 * π * c) * v.2 = 0 by linarith,
      show sin (2 * π * c) * v.1 + (cos (2 * π * c) - 1) * v.2 = 0 by linarith]
    norm_num
  have hc : cos (2 * π * c) = 1 := by
    have := (mul_eq_zero.mp key).resolve_right hpos.ne'
    nlinarith [sq_nonneg (cos (2 * π * c) - 1), sq_nonneg (sin (2 * π * c))]
  obtain ⟨m, hm⟩ := (cos_eq_one_iff _).mp hc
  refine ⟨m, ?_⟩
  have : 2 * π * c = 2 * π * m := by linarith
  exact mul_left_cancel₀ (by positivity) this

/-- The map of `S³` that rotates the two complex coordinates `z`, `w` of `(z, w)` through `2πc`
and `2πd`: `(z, w) ↦ (e^{2πic} z, e^{2πid} w)`. It stays on `S³` (`rotPlane_normSq`). -/
def rotS3 (c d : ℝ) (x : S3) : S3 :=
  ⟨(rotPlane c x.1.1, rotPlane d x.1.2), by
    have h := x.2
    show (rotPlane c x.1.1).1 ^ 2 + (rotPlane c x.1.1).2 ^ 2 + (rotPlane d x.1.2).1 ^ 2 +
      (rotPlane d x.1.2).2 ^ 2 = 1
    have e1 := rotPlane_normSq c x.1.1
    have e2 := rotPlane_normSq d x.1.2
    have h' : x.1.1.1 ^ 2 + x.1.1.2 ^ 2 + x.1.2.1 ^ 2 + x.1.2.2 ^ 2 = 1 := h
    linarith⟩

/-- Every `rotS3 c d` is continuous (its coordinates are polynomials in `x` and `cos`, `sin`). -/
theorem continuous_rotS3 (c d : ℝ) : Continuous (rotS3 c d) :=
  continuous_of_mathlib_eq S3_toMathlib S3_toMathlib
    (_root_.Continuous.subtype_mk (by unfold rotPlane; fun_prop) _)

/-- Rotating twice is rotating through the sums. -/
theorem rotS3_add (c d c' d' : ℝ) (x : S3) :
    rotS3 c d (rotS3 c' d' x) = rotS3 (c' + c) (d' + d) x :=
  Subtype.ext (Prod.ext (rotPlane_add _ _ _) (rotPlane_add _ _ _))

/-- Rotating through whole numbers of turns does nothing. -/
theorem rotS3_add_int (c d : ℝ) (a b : ℤ) (x : S3) : rotS3 (c + a) (d + b) x = rotS3 c d x :=
  Subtype.ext (Prod.ext (rotPlane_add_int _ _ _) (rotPlane_add_int _ _ _))

/-- Rotating through `0` and `0` does nothing. -/
theorem rotS3_zero (x : S3) : rotS3 0 0 x = x :=
  Subtype.ext (Prod.ext (rotPlane_zero _) (rotPlane_zero _))

/-- `S³` is Hausdorff (a subspace of `ℝ⁴`). -/
theorem s3_t2 : @T2Space S3 (subspace S3).toMathlib := by
  rw [S3_toMathlib]; infer_instance

variable (N : ℕ) [NeZero N] (q : ℤ)

/-- The lens space rotation by `k ∈ ℤ/N`: `(z, w) ↦ (ζᵏ z, ζ^{qk} w)` with `ζ = e^{2πi/N}`, that is
the rotation of the two coordinates through `k/N` and `qk/N` turns, with `0 ≤ k.val < N`. -/
def lensAct (k : ZMod N) (x : S3) : S3 :=
  rotS3 ((k.val : ℝ) / N) (((q * (k.val : ℤ) : ℤ) : ℝ) / N) x

/-- Rotating by the class of an integer `m` is rotating by `m/N` and `qm/N` turns: the
representative of `m` differs from `m` by a multiple of `N`. -/
theorem lensAct_intCast (m : ℤ) (x : S3) :
    lensAct N q (m : ZMod N) x = rotS3 ((m : ℝ) / N) (((q * m : ℤ) : ℝ) / N) x := by
  unfold lensAct
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h : (((m : ZMod N).val : ℤ)) = m % N := by rw [ZMod.val_intCast]
  have h2 : (((m : ZMod N).val : ℤ) : ℝ) = (m : ℝ) - N * ((m / (N : ℤ) : ℤ) : ℝ) := by
    have := congrArg (fun a : ℤ => (a : ℝ)) h
    rw [this, Int.emod_def]; push_cast; ring
  have h3 : (((m : ZMod N).val : ℝ)) / N = (m : ℝ) / N + ((-(m / (N : ℤ)) : ℤ) : ℝ) := by
    have := h2
    simp only [Int.cast_natCast] at this
    rw [this]; push_cast; field_simp; ring
  have h4 : (((q * ((m : ZMod N).val : ℤ) : ℤ) : ℝ)) / N =
      ((q * m : ℤ) : ℝ) / N + ((-(q * (m / (N : ℤ))) : ℤ) : ℝ) := by
    have h5 : (((m : ZMod N).val : ℤ) : ℝ) = (m : ℝ) - N * ((m / (N : ℤ) : ℤ) : ℝ) := h2
    push_cast
    rw [show (((m : ZMod N).val : ℝ)) = (((m : ZMod N).val : ℤ) : ℝ) by simp, h5]
    field_simp; ring
  rw [h3, h4, rotS3_add_int]

/-- The lens space action: `ℤ/N` rotates `S³ ⊆ ℂ²` by `(z, w) ↦ (ζᵏ z, ζ^{qk} w)`. -/
def lensAction : MulAction (Multiplicative (ZMod N)) S3 where
  smul k x := lensAct N q (Multiplicative.toAdd k) x
  one_smul x := by
    show lensAct N q 0 x = x
    simp [lensAct, rotS3_zero]
  mul_smul a b x := by
    show lensAct N q (Multiplicative.toAdd a + Multiplicative.toAdd b) x =
      lensAct N q (Multiplicative.toAdd a) (lensAct N q (Multiplicative.toAdd b) x)
    have e1 : Multiplicative.toAdd a + Multiplicative.toAdd b =
        (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val : ℤ) : ZMod N) := by
      push_cast; simp
    rw [e1, lensAct_intCast]
    unfold lensAct
    rw [rotS3_add]
    congr 1 <;> push_cast <;> ring

/-- An element `k` of `ℤ/N` with `k/N` a whole number of turns is `0`: `k.val` is in `[0, N)`. -/
theorem zmod_eq_zero_of_val_div (k : ZMod N) (m : ℤ) (h : (k.val : ℝ) / N = m) : k = 0 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h2 : (((k.val : ℕ) : ℝ)) = m * N := by field_simp at h; linarith
  have h3 : (((k.val : ℕ) : ℤ)) = m * N := by exact_mod_cast h2
  have hlt : (k.val : ℤ) < N := by exact_mod_cast ZMod.val_lt _
  have hnpos : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h0 : (0 : ℤ) ≤ (k.val : ℤ) := by positivity
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · nlinarith
    · nlinarith
  rw [hm0, zero_mul] at h3
  exact (ZMod.val_eq_zero _).mp (by exact_mod_cast h3)

/-- The lens space action is free when `N` and `q` are coprime: a point `(z, w)` has `z ≠ 0` or
`w ≠ 0`; if `z ≠ 0` is fixed, `k/N ∈ ℤ`, so `k = 0`; if `w ≠ 0` is fixed, `qk/N ∈ ℤ`, so `N`
divides `qk`, hence `k` (coprimality), so `k = 0`. -/
theorem lensAction_free (hq : IsCoprime (N : ℤ) q) (k : Multiplicative (ZMod N)) (x : S3)
    (h : lensAct N q (Multiplicative.toAdd k) x = x) : k = 1 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hz : x.1.1 ≠ 0 ∨ x.1.2 ≠ 0 := by
    by_contra hcon
    have a1 : x.1.1 = 0 := not_not.mp (fun hh => hcon (Or.inl hh))
    have a2 : x.1.2 = 0 := not_not.mp (fun hh => hcon (Or.inr hh))
    have h' : x.1.1.1 ^ 2 + x.1.1.2 ^ 2 + x.1.2.1 ^ 2 + x.1.2.2 ^ 2 = 1 := x.2
    rw [a1, a2] at h'
    simp at h'
  have h1 : rotPlane ((Multiplicative.toAdd k).val / (N : ℝ)) x.1.1 = x.1.1 :=
    congrArg (fun y : S3 => y.1.1) h
  have h2 : rotPlane (((q * ((Multiplicative.toAdd k).val : ℤ) : ℤ) : ℝ) / N) x.1.2 = x.1.2 :=
    congrArg (fun y : S3 => y.1.2) h
  apply toAdd_eq_zero.mp
  rcases hz with hz | hz
  · obtain ⟨m, hm⟩ := rotPlane_eq_self _ _ hz h1
    exact zmod_eq_zero_of_val_div N _ m hm
  · obtain ⟨m, hm⟩ := rotPlane_eq_self _ _ hz h2
    have h3 : q * (((Multiplicative.toAdd k).val : ℕ) : ℤ) = N * m := by
      field_simp at hm
      exact_mod_cast hm
    have hd : (N : ℤ) ∣ ((Multiplicative.toAdd k).val : ℤ) := by
      have : (N : ℤ) ∣ q * ((Multiplicative.toAdd k).val : ℤ) := ⟨m, h3⟩
      exact hq.dvd_of_dvd_mul_left this
    have hlt : ((Multiplicative.toAdd k).val : ℤ) < N := by exact_mod_cast ZMod.val_lt _
    have h0 : (0 : ℤ) ≤ ((Multiplicative.toAdd k).val : ℤ) := by positivity
    have hv : ((Multiplicative.toAdd k).val : ℤ) = 0 :=
      Int.eq_zero_of_dvd_of_nonneg_of_lt h0 hlt hd
    exact (ZMod.val_eq_zero _).mp (by exact_mod_cast hv)

/-- `ex:covering-quotients`, in part (lens spaces): for `N` and `q` coprime, the group `ℤ/N` acting
on `S³ ⊆ ℂ²` by `(z, w) ↦ (ζ z, ζ^q w)`, `ζ = e^{2πi/N}`, is a covering space action: it is a finite
group acting continuously, freely (`lensAction_free`) on a Hausdorff space
(`coveringSpaceAction_of_finite_free`). Its quotient is the lens space `L(N, q)`. -/
theorem lensAction_isCoveringSpaceAction (hq : IsCoprime (N : ℤ) q) :
    @IsCoveringSpaceAction (Multiplicative (ZMod N)) S3 _ (lensAction N q) _ := by
  let _ := lensAction N q
  exact coveringSpaceAction_of_finite_free s3_t2 (fun g => continuous_rotS3 _ _)
    (fun g x h => lensAction_free N q hq g x h)

end Lens

end Monodromy

end

end Course

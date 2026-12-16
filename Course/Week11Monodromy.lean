/-
Machine-generated (Claude, Aristotle), no line written by a person. Copyleft: GPL-3.0-or-later.

# Week 11: the fibre functor, monodromy and the lifting criterion

This file proves the part of week 11 of the book that takes a covering `p : E → B` apart through
path lifting. A plan until the lecture.

* The fibre functor (`prop:fibre-functor`): a path class `[γ]` from `x` to `y` gives a map
  `transport [γ] : p⁻¹(x) → p⁻¹(y)`, `e ↦` the end of the lift of `γ` from `e`; it respects
  composition and constants, and a map of coverings `h` commutes with it (`map_transport`).
* The lifting correspondence (`prop:lifting-correspondence`): `Φ[f] = ` the end of the lift of
  `f` from `e` depends on `[f]` only; `p_*` is injective with image the classes of loops whose
  lift from `e` is a loop; if `E` is path-connected, `Φ` is onto the fibre and `Φ[f] = Φ[g]`
  exactly when `[f][g]⁻¹ ∈ H`.
* The monodromy action (`thm:monodromy-action`): `π₁(X, x)` acts on the right on the fibre, the
  stabiliser of `e` is `p_* π₁(E, e)`; the action is transitive if `E` is path-connected, and
  the stabilisers of the points of the fibre are conjugate.
* The lifting criterion (`thm:lifting-criterion`) and `cor:lift-simply-connected`.

Departures from the book:
* The fibre functor `Π₁(X) → Set` is given as its data (`transport`), with the two laws of a
  functor (`transport_refl`, `transport_comp`, the composite `[f]` then `[g]` being
  `[f][g] = comp [f] [g]`) and the naturality of `fibreMap`. The course has no categories
  (`Cov(X)` is not defined), so nothing is packaged as a Mathlib functor here; `Week11Completions`
  packages it: `fibreFunctor` and `fibreFunctorCov : Cov(X) ⥤ [Π₁(X), Set]`.
* The fibre `p⁻¹(x)` is the structure `Fibre hp x` (a point `e` with `p e = x`); the right action of `π₁(X, x)`
  is a Mathlib `MulAction (π₁(X, x))ᵐᵒᵖ` (a right action is an action of the opposite group),
  as in `Week12Deck`.
* The bijection of `prop:lifting-correspondence` (3) is stated as `Φ` onto and
  `Φ a = Φ b ↔ a b⁻¹ ∈ H`, not as a map from the coset space; the bijection from the coset space
  is `lifting_correspondence_bijection` in `Week11Completions`.
* "Locally path-connected" (`LocallyPathConnected`) is defined here from the handout
  `general-topology-tail`: every neighbourhood of a point contains an open neighbourhood in
  which any two points are joined by a path inside it. Neighbourhoods are open, as the preface
  says.
* The criterion is stated for `x = f(y)`, the base point of `π₁(X, x)` being `f(y)`.

New to Lean? Read `Course/README.md` first.
-/
import Course.Week11Covering
import Course.Week06Brouwer
import Course.Week06Invariance

universe u v w

set_option warn.classDefReducibility false

namespace Course

open Set

noncomputable section

/-! ## Locally path-connected spaces -/

/-- Locally path-connected (the handout `general-topology-tail`, Definition 1): every open `W ∋ y`
contains an open `V ∋ y` in which any two points are joined by a path that stays in `V`. -/
def LocallyPathConnected (Y : Type w) [TopSpace Y] : Prop :=
  ∀ (y : Y) (W : Set Y), IsOpen W → y ∈ W → ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ W ∧
    ∀ a ∈ V, ∀ b ∈ V, ∃ γ : Path a b, ∀ s, γ s ∈ V

section Monodromy
variable {E : Type u} {B : Type v} [TopSpace E] [TopSpace B] {p : E → B}

/-! ## Lifts of homotopic paths (`prop:lifting-correspondence` (1), (2)) -/

/-- The book's square: let `F` be a path homotopy from `f` to `g` and `a` a lift of `f`. Lifting
`F` from `a(0)` (the book's lifting theorem for any covering, label thm:lifting-general) gives a continuous `G : I × I → E` over `F` whose bottom
edge is `a` (uniqueness of lifts of paths), whose left edge is the constant `a(0)` and whose
right edge is the constant `a(1)` (the lift of a constant path is constant). -/
theorem exists_lifted_square (hp : IsCovering p) {x y : B} {f g : Path x y}
    (F : PathHomotopy f g) {a : I → E} (ha : Continuous a) (hpa : ∀ s, p (a s) = f s) :
    ∃ G : I × I → E, Continuous G ∧ (∀ q, p (G q) = F.toFun q) ∧ (∀ s, G (s, 0) = a s) ∧
      (∀ t, G (0, t) = a 0) ∧ ∀ t, G (1, t) = a 1 := by
  obtain ⟨G, hG, hpG, hG0⟩ := hp.exists_lift_homotopy F.continuous_toFun (a 0)
    (by rw [hpa, F.zero'])
  have hbot : ∀ s, G (s, 0) = a s := hp.eq_of_lift connected_I (f₁ := fun s => G (s, 0))
    (hG.comp (continuous_id.prodMk continuous_const)) ha
    (fun s => by rw [hpG, F.zero', hpa]) (y₀ := 0) hG0
  refine ⟨G, hG, hpG, hbot, fun t => ?_, fun t => ?_⟩
  · rw [hp.lift_edge_const hG hpG 0 (fun t => by rw [F.source', F.source']) t, hG0]
  · rw [hp.lift_edge_const hG hpG 1 (fun t => by rw [F.target', F.target']) t, hbot]

/-- `prop:lifting-correspondence`: (1), in part, lifts from one point of path-homotopic paths end at the
same point. `F` lifts to a square whose right edge is constant, and its top edge is the lift of
`g` from `a(0)`, which is `b`. -/
theorem lift_end_eq (hp : IsCovering p) {x y : B} {f g : Path x y} (hfg : f.Homotopic g)
    {a b : I → E} (ha : Continuous a) (hb : Continuous b) (hpa : ∀ s, p (a s) = f s)
    (hpb : ∀ s, p (b s) = g s) (h0 : a 0 = b 0) : a 1 = b 1 := by
  obtain ⟨F⟩ := hfg
  obtain ⟨G, hG, hpG, hbot, hleft, hright⟩ := exists_lifted_square hp F ha hpa
  have htop : ∀ s, G (s, 1) = b s := hp.eq_of_lift connected_I (f₁ := fun s => G (s, 1))
    (hG.comp (continuous_id.prodMk continuous_const)) hb
    (fun s => by rw [hpG, F.one', hpb]) (y₀ := 0) (by
      show G (0, 1) = b 0
      rw [hleft, h0])
  rw [← hright 1, htop 1]

/-- If two lifts `a, b : e ⇝ e'` over path-homotopic paths have the same ends, they are path
homotopic: the lifted square of `lift_end_eq` is a path homotopy (its left and right edges are
constant). -/
theorem lift_homotopic (hp : IsCovering p) {x y : B} {f g : Path x y} (hfg : f.Homotopic g)
    {e e' : E} (a b : Path e e') (hpa : ∀ s, p (a s) = f s) (hpb : ∀ s, p (b s) = g s) :
    a.Homotopic b := by
  obtain ⟨F⟩ := hfg
  obtain ⟨G, hG, hpG, hbot, hleft, hright⟩ := exists_lifted_square hp F a.continuous hpa
  have htop : ∀ s, G (s, 1) = b s := hp.eq_of_lift connected_I (f₁ := fun s => G (s, 1))
    (hG.comp (continuous_id.prodMk continuous_const)) b.continuous
    (fun s => by rw [hpG, F.one', hpb]) (y₀ := 0) (by
      show G (0, 1) = b 0
      rw [hleft, a.source, b.source])
  exact ⟨{ toFun := G, continuous_toFun := hG, zero' := fun s => hbot s,
           one' := fun s => htop s,
           source' := fun t => by rw [hleft, a.source],
           target' := fun t => by rw [hright, a.target] }⟩

/-! ## The fibre, and transport along a path (`prop:fibre-functor`) -/

/-- The fibre `p⁻¹(x)` of the covering `hp`, as a type: the points `e` of `E` with `p e = x`. -/
@[ext] structure Fibre (_hp : IsCovering p) (x : B) : Type u where
  /-- The point of `E`. -/
  val : E
  /-- It lies over `x`. -/
  property : p val = x

variable (hp : IsCovering p)

/-- The end of the lift of the path `f` from `e`. The lift exists (`IsCovering.exists_lift_path`);
`liftEnd_eq_of_fun` says that every lift ends there, so the choice never matters. -/
def liftEnd {x y : B} (f : Path x y) (e : Fibre hp x) : E :=
  (Classical.choose (hp.exists_lift_path f.continuous e.1 (by rw [e.2, f.source]))) 1

/-- The lift of `f` from `e`, as a path in `E` from `e` to `liftEnd hp f e`. -/
def liftPath {x y : B} (f : Path x y) (e : Fibre hp x) : Path e.1 (liftEnd hp f e) :=
  have h := Classical.choose_spec (hp.exists_lift_path f.continuous e.1
    (by rw [e.2, f.source]))
  ⟨Classical.choose (hp.exists_lift_path f.continuous e.1 (by rw [e.2, f.source])),
    h.1, h.2.2, rfl⟩

theorem liftPath_over {x y : B} (f : Path x y) (e : Fibre hp x) (s : I) :
    p (liftPath hp f e s) = f s :=
  (Classical.choose_spec (hp.exists_lift_path f.continuous e.1
    (by rw [e.2, f.source]))).2.1 s

theorem liftEnd_over {x y : B} (f : Path x y) (e : Fibre hp x) : p (liftEnd hp f e) = y := by
  have := liftPath_over hp f e 1
  rw [f.target] at this
  exact this

/-- Every lift of `f` from `e` ends at `liftEnd hp f e` (uniqueness of lifts of paths). -/
theorem liftEnd_eq_of_fun {x y : B} (f : Path x y) (e : Fibre hp x) {g : I → E}
    (hg : Continuous g) (hpg : ∀ s, p (g s) = f s) (h0 : g 0 = e.1) : liftEnd hp f e = g 1 := by
  have : (liftPath hp f e).toFun = g :=
    hp.lift_path_unique (liftPath hp f e).continuous hg (fun s => (liftPath_over hp f e s).trans (hpg s).symm)
      ((liftPath hp f e).source.trans h0.symm)
  exact congrFun this 1

/-- Path-homotopic paths have lifts from `e` with the same end (`prop:lifting-correspondence`
(1), `prop:fibre-functor`). -/
theorem liftEnd_congr {x y : B} {f g : Path x y} (hfg : f.Homotopic g) (e : Fibre hp x) :
    liftEnd hp f e = liftEnd hp g e :=
  lift_end_eq hp hfg (liftPath hp f e).continuous (liftPath hp g e).continuous
    (liftPath_over hp f e) (liftPath_over hp g e)
    ((liftPath hp f e).source.trans (liftPath hp g e).source.symm)

/-- `prop:fibre-functor`: in part, on morphisms: the class `[γ]` of a path from `x` to `y` is sent to
the map `p⁻¹(x) → p⁻¹(y)`, `e ↦` the end of the lift of `γ` from `e`. -/
def transport {x y : B} (c : PathClass x y) (e : Fibre hp x) : Fibre hp y :=
  Quotient.liftOn c (fun f => (⟨liftEnd hp f e, liftEnd_over hp f e⟩ : Fibre hp y))
    (fun _ _ h => Fibre.ext (liftEnd_congr hp h e))

theorem transport_mk {x y : B} (f : Path x y) (e : Fibre hp x) :
    (transport hp (⟦f⟧ : PathClass x y) e).1 = liftEnd hp f e := rfl

/-- `prop:fibre-functor`: in part, constants: `[c_x]` is sent to the identity (the lift of a constant
path is constant). -/
theorem transport_refl (x : B) (e : Fibre hp x) : transport hp (PathClass.refl x) e = e := by
  apply Fibre.ext
  show liftEnd hp (Path.refl x) e = e.1
  rw [liftEnd_eq_of_fun hp (Path.refl x) e (g := fun _ => e.1) continuous_const
    (fun s => by simpa using e.2) rfl]

/-- `prop:fibre-functor`: in part, composition: `[f]` then `[g]` is sent to the map "transport along
`f`, then along `g`": the lift of `f · g` is the lift of `f` followed by the lift of `g`. -/
theorem transport_comp {x y z : B} (a : PathClass x y) (b : PathClass y z) (e : Fibre hp x) :
    transport hp (PathClass.comp a b) e = transport hp b (transport hp a e) := by
  induction a using Quotient.ind with | _ f => ?_
  induction b using Quotient.ind with | _ g => ?_
  apply Fibre.ext
  show liftEnd hp (f.trans g) e = liftEnd hp g ⟨liftEnd hp f e, liftEnd_over hp f e⟩
  have h := liftPath hp g ⟨liftEnd hp f e, liftEnd_over hp f e⟩
  rw [liftEnd_eq_of_fun hp (f.trans g) e
    (g := ((liftPath hp f e).trans (liftPath hp g ⟨liftEnd hp f e, liftEnd_over hp f e⟩)).toFun)
    ((liftPath hp f e).trans _).continuous (fun s => ?_) (by simp)]
  · simp
  · rw [show ((liftPath hp f e).trans (liftPath hp g ⟨liftEnd hp f e, liftEnd_over hp f e⟩)).toFun s
        = ((liftPath hp f e).trans (liftPath hp g ⟨liftEnd hp f e, liftEnd_over hp f e⟩)) s
        from rfl, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact liftPath_over hp f e _
    · exact liftPath_over hp g _ _

/-- Transport along `c⁻¹` undoes transport along `c`. -/
theorem transport_inv_transport {x y : B} (c : PathClass x y) (e : Fibre hp x) :
    transport hp (PathClass.inv c) (transport hp c e) = e := by
  rw [← transport_comp, PathClass.comp_inv, transport_refl]

/-- Transport along `c` undoes transport along `c⁻¹`. -/
theorem transport_transport_inv {x y : B} (c : PathClass x y) (e : Fibre hp y) :
    transport hp c (transport hp (PathClass.inv c) e) = e := by
  rw [← transport_comp, PathClass.inv_comp, transport_refl]

/-- A map of coverings `φ : E → E'` (`p' ∘ φ = p`) restricts to the fibres. -/
def fibreMap {E' : Type*} [TopSpace E'] {p' : E' → B} (hp' : IsCovering p') (φ : E → E')
    (hφ : ∀ e, p' (φ e) = p e) {x : B} (e : Fibre hp x) : Fibre hp' x :=
  ⟨φ e.1, (hφ e.1).trans e.2⟩

/-- `prop:fibre-functor`: in part, naturality: a map of coverings `φ` carries `transport [γ] e` to
`transport [γ] (φ e)`: `φ ∘ (the lift of γ from e)` lies over `γ` and starts at `φ(e)`, so it is
the lift from `φ(e)` (uniqueness of lifts). The components of the natural transformation are the
restrictions of `φ` to the fibres. -/
theorem map_transport {E' : Type*} [TopSpace E'] {p' : E' → B} (hp' : IsCovering p')
    {φ : E → E'} (hφc : Continuous φ) (hφ : ∀ e, p' (φ e) = p e) {x y : B} (c : PathClass x y)
    (e : Fibre hp x) :
    fibreMap hp hp' φ hφ (transport hp c e) = transport hp' c (fibreMap hp hp' φ hφ e) := by
  induction c using Quotient.ind with | _ f => ?_
  apply Fibre.ext
  show φ (liftEnd hp f e) = liftEnd hp' f (fibreMap hp hp' φ hφ e)
  rw [liftEnd_eq_of_fun hp' f (fibreMap hp hp' φ hφ e) (g := fun s => φ (liftPath hp f e s))
    (hφc.comp (liftPath hp f e).continuous) (fun s => (hφ _).trans (liftPath_over hp f e s)) (by
      show φ (liftPath hp f e 0) = φ e.1
      rw [(liftPath hp f e).source])]
  rfl

/-! ## The monodromy action (`prop:lifting-correspondence`, `thm:monodromy-action`) -/

/-- **`thm:monodromy-action`**: `π₁(X, x)` acts on the right on the fibre `p⁻¹(x)` by
`e · [f] =` the end of the lift of `f` from `e`. A right action is an action of the opposite
group, `(op a) • e = e · a`. It is an action because the lift of `f · g` is the lift of `f`
followed by the lift of `g` from where it ended (`transport_comp`), and the constant loop acts as
the identity (`transport_refl`). -/
instance monodromyAction (x : B) : MulAction (pi1 x)ᵐᵒᵖ (Fibre hp x) where
  smul a e := transport hp a.unop e
  one_smul e := transport_refl hp x e
  mul_smul a b e := transport_comp hp b.unop a.unop e

theorem smul_def {x : B} (a : pi1 x) (e : Fibre hp x) :
    MulOpposite.op a • e = transport hp a e := rfl

/-- `prop:lifting-correspondence`, `thm:monodromy-action`: (2), in part, and the stabiliser: a
class `a` of loops at `x` fixes `e` (the lift of a loop from `e` is a loop) exactly when `a` is in
the image `H` of `p_* : π₁(E, e) → π₁(B, x)`. If the lift is a loop `L` at `e`, then
`a = p_*[L]`; conversely a loop `g` at `e` is the lift of `p ∘ g`. -/
theorem transport_eq_self_iff {x : B} (e : Fibre hp x) (a : pi1 x) :
    transport hp a e = e ↔ a ∈ (induced p hp.1 e.2).range := by
  constructor
  · intro h
    induction a using Quotient.ind with | _ f => ?_
    have h' : liftEnd hp f e = e.1 := congrArg Fibre.val h
    let L : Path e.1 e.1 := ⟨(liftPath hp f e).toFun, (liftPath hp f e).continuous,
      (liftPath hp f e).source, (liftPath hp f e).target.trans h'⟩
    refine ⟨⟦L⟧, ?_⟩
    have hL : L.map hp.1 e.2 e.2 = f := by
      ext s
      exact liftPath_over hp f e s
    rw [induced_mk, hL]
  · rintro ⟨g, rfl⟩
    induction g using Quotient.ind with | _ g => ?_
    rw [induced_mk]
    apply Fibre.ext
    show liftEnd hp (g.map hp.1 e.2 e.2) e = e.1
    rw [liftEnd_eq_of_fun hp _ e (g := g.toFun) g.continuous (fun s => rfl) g.source]
    exact g.target

/-- `prop:lifting-correspondence`: (2), in part, `p_* : π₁(E, e) → π₁(B, x)` is injective. If
`p ∘ g` is null-homotopic, the lift of the null-homotopy shows `g` null-homotopic
(`lift_homotopic`). -/
theorem induced_injective {x : B} (e : Fibre hp x) : Function.Injective (induced p hp.1 e.2) := by
  rw [injective_iff_map_eq_one]
  intro a h
  induction a using Quotient.ind with | _ g => ?_
  rw [induced_mk] at h
  have hh : (g.map hp.1 e.2 e.2).Homotopic (Path.refl x) := Quotient.exact h
  exact Quotient.sound (lift_homotopic hp hh g (Path.refl e.1) (fun s => rfl) (fun s => e.2))

/-- `prop:lifting-correspondence`: (3), in part, the equality: `Φ[f] = Φ[g]` exactly when the lift of
`f · ḡ` from `e` is a loop, that is when `[f][g]⁻¹ ∈ H`. (For paths from `x` to any `y`.) -/
theorem transport_eq_iff {x y : B} (a b : PathClass x y) (e : Fibre hp x) :
    transport hp a e = transport hp b e ↔
      PathClass.comp a (PathClass.inv b) ∈ (induced p hp.1 e.2).range := by
  rw [← transport_eq_self_iff hp e, transport_comp]
  constructor
  · intro h
    rw [h]
    exact transport_inv_transport hp b e
  · intro h
    have := congrArg (transport hp b) h
    rwa [transport_transport_inv] at this

/-- `prop:lifting-correspondence`: (3), in part, onto: if `E` is path-connected, every point of the fibre
is `Φ[f]` for some `f`: a path in `E` from `e` to `e'` projects to a loop whose lift from `e`
ends at `e'`. -/
theorem transport_surjective (hE : PathConnected E) {x : B} (e e' : Fibre hp x) :
    ∃ a : pi1 x, transport hp a e = e' := by
  obtain ⟨γ⟩ := hE.2 e.1 e'.1
  refine ⟨⟦γ.map hp.1 e.2 e'.2⟧, Fibre.ext ?_⟩
  show liftEnd hp (γ.map hp.1 e.2 e'.2) e = e'.1
  rw [liftEnd_eq_of_fun hp _ e (g := γ.toFun) γ.continuous (fun s => rfl) γ.source]
  exact γ.target

/-- **`thm:monodromy-action`**, transitivity: if `E` is path-connected, the action is transitive. -/
theorem monodromy_isPretransitive (hE : PathConnected E) (x : B) :
    MulAction.IsPretransitive (pi1 x)ᵐᵒᵖ (Fibre hp x) where
  exists_smul_eq e e' := by
    obtain ⟨a, ha⟩ := transport_surjective hp hE e e'
    exact ⟨MulOpposite.op a, ha⟩

/-- **`thm:monodromy-action`**, conjugate stabilisers: if `e' = e · c`, then `g` fixes `e'`
exactly when `c g c⁻¹` fixes `e`: the stabiliser of `e'` is `c⁻¹ H c`, `H` that of `e`. -/
theorem stabiliser_conj {x : B} (e e' : Fibre hp x) (c : pi1 x) (hc : transport hp c e = e')
    (g : pi1 x) :
    g ∈ (induced p hp.1 e'.2).range ↔ c * g * c⁻¹ ∈ (induced p hp.1 e.2).range := by
  rw [← transport_eq_self_iff hp e' g]
  subst hc
  refine Iff.trans ?_ (transport_eq_iff hp (c * g) c e)
  rw [show transport hp (c * g) e = transport hp g (transport hp c e) from
    transport_comp hp c g e]

/-! ## The lifting criterion (`thm:lifting-criterion`, `cor:lift-simply-connected`) -/

variable {Y : Type w} [TopSpace Y]

/-- **`thm:lifting-criterion`**, the easy direction: if `f` lifts to `g` with `g(y) = e`, then
`f_* = p_* g_*`, so `f_* π₁(Y, y) ⊆ p_* π₁(E, e)`. -/
theorem range_le_of_lift {f : Y → B} (hf : Continuous f) {y : Y} {e : E} {x : B}
    (hx : f y = x) (he : p e = x)
    {g : Y → E} (hg : Continuous g) (hpg : ∀ z, p (g z) = f z) (hgy : g y = e) :
    (induced f hf hx).range ≤ (induced p hp.1 he).range := by
  subst hx
  rintro _ ⟨a, rfl⟩
  induction a using Quotient.ind with | _ γ => ?_
  refine ⟨⟦γ.map hg hgy hgy⟧, ?_⟩
  rw [induced_mk, induced_mk]
  congr 1
  ext s
  exact hpg (γ s)

include hp in
/-- **`thm:lifting-criterion`**, uniqueness: two lifts of `f` from a path-connected `Y` that agree at
one point are equal. Along a path `γ` from `y` to `z`, `g₁ ∘ γ` and `g₂ ∘ γ` are lifts of the same
path from the same point, so they are equal, as in `lem:unique-lift`, in the form `lift_path_unique` (that lemma is for a
connected `Y`; here `Y` is path-connected). -/
theorem lift_unique (hY : PathConnected Y) {f : Y → B} {g₁ g₂ : Y → E} (h₁ : Continuous g₁)
    (h₂ : Continuous g₂) (hp₁ : ∀ z, p (g₁ z) = f z) (hp₂ : ∀ z, p (g₂ z) = f z) {y : Y}
    (h : g₁ y = g₂ y) : g₁ = g₂ := by
  funext z
  obtain ⟨γ⟩ := hY.2 y z
  have := hp.lift_path_unique (g₁ := fun s => g₁ (γ s)) (g₂ := fun s => g₂ (γ s))
    (h₁.comp γ.continuous) (h₂.comp γ.continuous) (fun s => (hp₁ _).trans (hp₂ _).symm)
    (by show g₁ (γ 0) = g₂ (γ 0); rw [γ.source]; exact h)
  have h1 : g₁ (γ 1) = g₂ (γ 1) := congrFun this 1
  rwa [γ.target] at h1

/-- **`thm:lifting-criterion`**, the hard direction. The book's proof: for `z ∈ Y` choose a path
`γ` from `y` to `z` and let `g(z)` be the end of the lift of `f γ` from `e`.
*Well defined*: for another `γ'`, the loop `fγ · \overline{fγ'}` is `f_*[γ γ̄']`, so it is in
`p_* π₁(E, e)`, and the lifts end at the same point (`transport_eq_iff`).
*Continuous* (this is where local path-connectedness is used): let `U` be evenly covered around
`f(z)`, `S` the sheet containing `g(z)`, and for an open `W ∋ g(z)` let `V ∋ z` be a path-connected
open set with `f(V) ⊆ p(S ∩ W)` (this set is open, `p` being open, and contains `f(z)`).
For `v ∈ V` reach `v` by `γ` followed by a path `η` in `V`; the lift of `f η` from `g(z)` is
`(p|_S)⁻¹ f η` (`MapsHomeomorphically.exists_lift`), so `g(v) ∈ S`, with `p g(v) = f(v) ∈
p(S ∩ W)`, hence `g(v) ∈ W` as `p` is one to one on `S`. -/
theorem exists_lift_of_le (hY : PathConnected Y) (hL : LocallyPathConnected Y) {f : Y → B}
    (hf : Continuous f) {y : Y} {e : E} {x : B} (hx : f y = x) (he : p e = x)
    (hle : (induced f hf hx).range ≤ (induced p hp.1 he).range) :
    ∃ g : Y → E, Continuous g ∧ (∀ z, p (g z) = f z) ∧ g y = e := by
  subst hx
  let e0 : Fibre hp (f y) := ⟨e, he⟩
  have hγ : ∀ z, Nonempty (Path y z) := hY.2 y
  have hs : ∀ {a b : Y} (γ : Path a b), γ.symm.map hf rfl rfl = (γ.map hf rfl rfl).symm :=
    fun γ => by ext s; rfl
  have hloop : ∀ {z : Y} (γ γ' : Path y z),
      PathClass.comp (⟦γ.map hf rfl rfl⟧ : PathClass (f y) (f z))
        (PathClass.inv ⟦γ'.map hf rfl rfl⟧) = induced f hf rfl ⟦γ.trans γ'.symm⟧ := by
    intro z γ γ'
    rw [induced_mk, Path.map_trans γ γ'.symm hf rfl rfl rfl, hs, PathClass.inv_mk, PathClass.comp_mk]
  -- Well defined.
  have hT : ∀ (z : Y) (γ γ' : Path y z),
      (transport hp (⟦γ.map hf rfl rfl⟧ : PathClass (f y) (f z)) e0).1 =
        (transport hp (⟦γ'.map hf rfl rfl⟧ : PathClass (f y) (f z)) e0).1 := by
    intro z γ γ'
    refine congrArg Fibre.val ((transport_eq_iff hp _ _ e0).mpr ?_)
    rw [hloop]
    exact hle ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Y → E, ∀ (z : Y) (γ : Path y z),
      g z = (transport hp (⟦γ.map hf rfl rfl⟧ : PathClass (f y) (f z)) e0).1 :=
    ⟨fun z => (transport hp (⟦(Classical.choice (hγ z)).map hf rfl rfl⟧ :
        PathClass (f y) (f z)) e0).1, fun z γ => hT z _ γ⟩
  have hgover : ∀ z, p (g z) = f z := by
    intro z
    obtain ⟨γ⟩ := hγ z
    rw [hg z γ]
    exact (transport hp _ e0).2
  have hgy : g y = e := by
    rw [hg y (Path.refl y), Path.map_refl]
    exact congrArg Fibre.val (transport_refl hp _ e0)
  refine ⟨g, ?_, hgover, hgy⟩
  intro W hW
  apply isOpen_of_forall_nhd
  intro z hz
  have hgz : g z ∈ W := hz
  obtain ⟨U, hzU, hUo, 𝒮, hSo, -, hpre, hhom⟩ := hp.2 (f z)
  obtain ⟨S, hS𝒮, hgS⟩ : g z ∈ ⋃₀ 𝒮 :=
    hpre ▸ (show p (g z) ∈ U by rw [hgover z]; exact hzU)
  obtain ⟨hinj, himg, -⟩ := hhom S hS𝒮
  have hsubU : p '' (S ∩ W) ⊆ U := himg ▸ image_mono inter_subset_left
  have hW' : IsOpen (p '' (S ∩ W)) := hp.isOpenMap _ ((hSo S hS𝒮).inter hW)
  obtain ⟨V, hVo, hzV, hVW', hVpath⟩ :=
    hL z (f ⁻¹' (p '' (S ∩ W))) (hf _ hW') ⟨g z, ⟨hgS, hgz⟩, hgover z⟩
  refine ⟨V, hVo, hzV, fun v hv => ?_⟩
  obtain ⟨η, hη⟩ := hVpath z hzV v hv
  obtain ⟨γ⟩ := hγ z
  obtain ⟨σ, hσc, hσS, hσp⟩ := MapsHomeomorphically.exists_lift (hhom S hS𝒮) (hSo S hS𝒮)
    (h := fun s : I => f (η s)) (hf.comp η.continuous) (fun s => hsubU (hVW' (hη s)))
  have hσ0 : σ 0 = g z :=
    hinj (hσS 0) hgS ((hσp 0).trans (by rw [η.source, hgover z]))
  have hmid : transport hp (⟦γ.map hf rfl rfl⟧ : PathClass (f y) (f z)) e0 =
      ⟨g z, hgover z⟩ := Fibre.ext (hg z γ).symm
  have hgv : g v = σ 1 := by
    rw [hg v (γ.trans η)]
    show (transport hp (⟦(γ.trans η).map hf rfl rfl⟧ : PathClass (f y) (f v)) e0).1 = σ 1
    rw [Path.map_trans γ η hf rfl rfl rfl, ← PathClass.comp_mk, transport_comp, hmid]
    exact liftEnd_eq_of_fun hp (η.map hf rfl rfl) ⟨g z, hgover z⟩ hσc hσp hσ0
  obtain ⟨s, ⟨hsS, hsW⟩, hsp⟩ := hVW' hv
  have : σ 1 = s := hinj (hσS 1) hsS (by rw [hσp 1, η.target, hsp])
  show g v ∈ W
  rw [hgv, this]
  exact hsW

/-- **`thm:lifting-criterion`**: let `p : (E, e) → (B, f(y))` be a covering and `Y` path-connected
and locally path-connected. A map `f : (Y, y) → (B, f(y))` has a lift `g : (Y, y) → (E, e)` if and
only if `f_* π₁(Y, y) ⊆ p_* π₁(E, e)`, and the lift is then unique. -/
theorem lifting_criterion (hY : PathConnected Y) (hL : LocallyPathConnected Y) {f : Y → B}
    (hf : Continuous f) {y : Y} {e : E} {x : B} (hx : f y = x) (he : p e = x) :
    ((∃ g : Y → E, Continuous g ∧ (∀ z, p (g z) = f z) ∧ g y = e) ↔
      (induced f hf hx).range ≤ (induced p hp.1 he).range) ∧
    ∀ g₁ g₂ : Y → E, Continuous g₁ → Continuous g₂ → (∀ z, p (g₁ z) = f z) →
      (∀ z, p (g₂ z) = f z) → g₁ y = e → g₂ y = e → g₁ = g₂ :=
  ⟨⟨fun ⟨_, hg, hpg, hgy⟩ => range_le_of_lift hp hf hx he hg hpg hgy,
    exists_lift_of_le hp hY hL hf hx he⟩,
   fun _ _ h₁ h₂ hp₁ hp₂ h1 h2 => lift_unique hp hY h₁ h₂ hp₁ hp₂ (h1.trans h2.symm)⟩

include hp in
/-- **`cor:lift-simply-connected`**: let `Y` be simply connected and locally path-connected,
`y ∈ Y`, and `p` a covering. A map `f : Y → B` has exactly one lift taking `y` to each point
`e` of `p⁻¹(f(y))`. -/
theorem lift_simply_connected (hY : SimplyConnected Y) (hL : LocallyPathConnected Y) {f : Y → B}
    (hf : Continuous f) {y : Y} {e : E} (he : p e = f y) :
    ∃! g : Y → E, Continuous g ∧ (∀ z, p (g z) = f z) ∧ g y = e := by
  have hcrit := lifting_criterion hp hY.1 hL hf rfl he
  have hle : (induced f hf rfl).range ≤ (induced p hp.1 he).range := by
    rintro _ ⟨a, rfl⟩
    rw [hY.2 y a, map_one]
    exact one_mem _
  obtain ⟨g, hg⟩ := hcrit.1.mpr hle
  exact ⟨g, hg, fun g' hg' => hcrit.2 g' g hg'.1 hg.1 hg'.2.1 hg.2.1 hg'.2.2 hg.2.2⟩

/-- **`cor:lift-simply-connected`**, the last sentence: `f` lifts if and only if the fibre
`p⁻¹(f(y))` is not empty. -/
theorem lift_simply_connected_iff (hY : SimplyConnected Y) (hL : LocallyPathConnected Y)
    {f : Y → B} (hf : Continuous f) (y : Y) :
    (∃ g : Y → E, Continuous g ∧ ∀ z, p (g z) = f z) ↔ Nonempty (Fibre hp (f y)) := by
  constructor
  · rintro ⟨g, hg, hpg⟩
    exact ⟨⟨g y, hpg y⟩⟩
  · rintro ⟨e⟩
    obtain ⟨g, hg, -⟩ := lift_simply_connected hp hY hL hf e.2
    exact ⟨g, hg.1, hg.2.1⟩

end Monodromy
end

end Course

import Submission.TuranLower.Layouts
import Submission.TuranLower.Packing
import Submission.TuranLower.Power

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Generic absence of a fixed ordinary rooted power in the polynomial host.
This statement is over arbitrary extension fields; the finite-field density
argument can be applied afterwards. -/

namespace TuranLower
open MvPolynomial Fintype
open scoped Sym2

abbrev EdgeVar (b : ℕ) := Fin b ⊕ Fin b
abbrev HostVert (E : Type) (b : ℕ) := Bool × (Fin b → E)
abbrev Coeff (a b d : ℕ) := Fin a × Mon (EdgeVar b) d

def orderedPair {E : Type} {b : ℕ} (w : EdgeVar b → E) : Sym2 (HostVert E b) :=
  s((false, w ∘ Sum.inl), (true, w ∘ Sum.inr))

/-- Bipartite polynomial host on two tagged copies of affine `b`-space. -/
noncomputable def host {E : Type} [Field E] {a b d : ℕ} (c : Coeff a b d → E) :
    SimpleGraph (HostVert E b) := SimpleGraph.fromEdgeSet
      (orderedPair '' {w : EdgeVar b → E | ∀ i : Fin a, atPoint (fun m ↦ c (i,m)) w = 0})

private def subList {r a t h : ℕ} (f : Fin t ↪ Fin h) : PowerVert r a t ↪ PowerVert r a h :=
  (Function.Embedding.refl _).sumMap (f.prodMap (.refl _))

private lemma sub_place {r a t h : ℕ} (f : Fin t ↪ Fin h) (j : Fin t) (x : BaseVert r a) :
    subList f (place j x) = place (f j) x := by cases x <;> rfl

/-- Every ordered sublist of a copy supplies a layout with `b*(r+a*t)`
scalar slots and `t*b` **distinct** zero evaluations. The scalar observed in
each member is one coordinate of the same distinguished nonroot. -/
private theorem lift_sublist {E : Type} [Field E] {a b r d t h : ℕ} {c : Coeff a b d → E}
    {T : Pattern r a b} (F : (T.power h).Copy (host c)) (f : Fin t ↪ Fin h) (v : Fin a) (l : Fin b) :
    LayoutObs (PowerVert r a t × Fin b) (Fin t × Fin b) c (fun j ↦ (F (.inr (f j, v))).2 l) := by
  classical
  let u : PowerVert r a t → HostVert E b := F ∘ subList f
  have hu : Function.Injective u := F.injective.comp (subList f).injective
  let src (p : Fin t × Fin b) := place p.1 (T.src p.2)
  let dst (p : Fin t × Fin b) := place p.1 (T.dst p.2)
  have hadj (p) : (host c).Adj (u (src p)) (u (dst p)) := by
    simp only [u, src, dst, Function.comp_apply, sub_place]
    exact F.toHom.map_rel (T.power_adj (f p.1) p.2)
  have hpoint (p) : ∃ w : EdgeVar b → E, (∀ i, atPoint (fun m ↦ c (i,m)) w = 0) ∧
      orderedPair w = s(u (src p), u (dst p)) := ((SimpleGraph.fromEdgeSet_adj _).mp (hadj p)).1
  choose w hw hedge using hpoint
  have hwinj : Function.Injective w := by
    intro p q hpq
    apply T.powerEdge_injective
    apply Sym2.map.injective hu
    exact ((hedge p).symm.trans (congrArg orderedPair hpq)).trans (hedge q)
  let x (idx : PowerVert r a t × Fin b) := (u idx.1).2 idx.2
  have hslots (p j) : ∃ idx, x idx = w p j := by
    rcases Sym2.eq_iff.mp (hedge p) with ⟨hL,hR⟩ | ⟨hL,hR⟩
    · cases j with
      | inl k => exact ⟨(src p,k), congrArg (fun y : HostVert E b ↦ y.2 k) hL.symm⟩
      | inr k => exact ⟨(dst p,k), congrArg (fun y : HostVert E b ↦ y.2 k) hR.symm⟩
    · cases j with
      | inl k => exact ⟨(dst p,k), congrArg (fun y : HostVert E b ↦ y.2 k) hL.symm⟩
      | inr k => exact ⟨(src p,k), congrArg (fun y : HostVert E b ↦ y.2 k) hR.symm⟩
  choose pt hpt using hslots
  have heq : (fun p ↦ x ∘ pt p) = w := funext fun p ↦ funext (hpt p)
  refine ⟨x, pt, fun j ↦ (.inr (j,v),l), heq ▸ hwinj, ?_, rfl⟩
  intro i j
  simpa only [show x ∘ pt j = w j from congrFun heq j] using hw j i

/-- For one fixed degree at least `b*(b*r+1)-1`, outside one fixed nonzero
coefficient polynomial, the host excludes a fixed ordinary power of **every**
independent-root template with these counts, in every extension field. The
same vertex counts allow a common obstruction because all choices of slots
were included in `layout_projection_bound`. -/
theorem generic_power_free (k : Type) [Field k] {r a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : (b*r+1)*b - 1 ≤ d) :
    ∃ (g : MvPolynomial (Coeff a b d) k) (H : ℕ), g ≠ 0 ∧
      ∀ {E : Type} [Field E] [Algebra k E] (c : Coeff a b d → E), aeval c g ≠ 0 →
        ∀ (T : Pattern r a b) (h : ℕ), H ≤ h → (T.power h).Free (host c) := by
  classical
  let t := b*r+1
  let V := PowerVert r a t × Fin b
  let Row := Fin t × Fin b
  have hdim : card V < t + card (Fin a) * card Row := by
    simp only [V, Row, PowerVert, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have he : (r + t*a)*b = b*r + a*(t*b) := by ring
    rw [he]; dsimp [t]; omega
  obtain ⟨g,B,hg,hB⟩ := layout_projection_bound (k := k) (V := V) (I := Fin a) (Row := Row)
    (σ := EdgeVar b) (Sum.inl ⟨0,hb⟩) (d := d) (by simpa [Row,t] using hd) hdim
  refine ⟨g, 2*B^b+1, hg, ?_⟩
  rintro E _ _ c hc T h hh ⟨F⟩
  let v : Fin a := ⟨0,ha⟩
  let atV (j : Fin h) := F (Sum.inr (j,v))
  have hv : Function.Injective atV := fun i j hij ↦ congrArg Prod.fst (Sum.inr.inj (F.injective hij))
  have hle := bound_tagged_packing (fun j ↦ (atV j).1) (fun j ↦ (atV j).2) hv
    (LayoutObs V Row c (t := t)) (hB c hc) (fun l f ↦ lift_sublist F f v l)
  simp only [Fintype.card_fin, Fintype.card_bool] at hle
  omega

end TuranLower

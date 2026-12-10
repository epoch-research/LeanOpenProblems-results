import Submission.PrefixGeometry

/-!
# First differences of pairs of incident sites

Unlike a center-prefix chart, where one site supplies the direction of all
pairs of centers in its star, the third *label* of a mark controls the chord
between the other two sites. Cutting the **site roster** supplies two different
residue points for every crossing mark, with the control value determined by
that pair of children. There is no need to sum estimates across prefix levels
in this geometric construction.
-/

noncomputable section
open Finset
open Erdos104.PrefixGeometry
namespace Erdos104.SiteChord
variable {F G V E A : Type*} [Field F] [LinearOrderedCommGroupWithZero G]

/-- A residue point viewed as an affine score function of the direction. -/
def score {k : Type*} [Field k] (p : k×k) (t : k) := p.2-t*p.1

/-- Decoder for the sole possible direction of a true separated child pair. -/
def decode {k : Type*} [Field k] (p q : k×k) := (p.2-q.2)/(p.1-q.1)

lemma score_inj {k : Type*} [Field k] : Function.Injective (score (k:=k)) := by
  intro p q he
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  simp only [score,zero_mul,sub_zero] at h₀
  simp only [score,one_mul,h₀] at h₁
  exact Prod.ext (sub_right_inj.mp h₁) h₀

lemma separated {k : Type*} [Field k] {p q : k×k} {t : k} (hne : p≠q) (h : score p t=score q t) :
    p.1≠q.1 ∧ t=decode p q := by
  unfold score at h
  have hx : p.1≠q.1 := fun eq ↦ hne (Prod.ext eq (sub_left_inj.mp (eq ▸ h)))
  exact ⟨hx,(eq_div_iff (sub_ne_zero.mpr hx)).mpr (by linear_combination -h)⟩

/-- Actual normalized chord coefficient (it may depend on the mark), with
unary residue. Unlike a pointwise approximate derivative, it gives data even
when a query stays inside a single child on the current cut. -/
def Chords (v : Valuation F G) (M : Finset E) (b c : E → V) (t : E → K v) (z w : V → F) : Prop :=
  ∀ e ∈ M, ∃ s : O v, red v s=t e ∧ w (b e)-w (c e)=(s:F)*(z (b e)-z (c e))

/-- Chart on the site roster `U`. No new incidence is asserted: the inherited
marks with both endpoints in this subset satisfy the displayed scores. -/
structure Local (v : Valuation F G) (M : Finset E) (b c : E → V) (t : E → K v)
    (z w : V → F) (U : Finset V) where
  box : Box v U z w
  nonconstant : ∃ u ∈ U, box.pos u≠box.pos box.origin
  agrees : ∀ e ∈ M, b e∈U → c e∈U → score (box.pos (b e)) (t e)=score (box.pos (c e)) (t e)

/-- Uniform site chart at every subset, preserving the original label maps. -/
theorem cut {v : Valuation F G} {M : Finset E} {b c : E → V} {t : E → K v} {z w : V → F}
    (h : Chords v M b c t z w) (U : Finset V) (hU : 1<U.card)
    (hi : Set.InjOn (fun j ↦ (z j,w j)) (U:Set V)) : Nonempty (Local v M b c t z w U) := by
  obtain ⟨B,hd⟩ := nontrivial_box v U z w hU hi
  refine ⟨B,hd,fun e he hb hc ↦ ?_⟩
  obtain ⟨s,hred,hs⟩ := h e he
  rw [← hred]; apply (B.affine_iff s hb hc).mpr
  rw [hs,sub_self,v.map_zero]; exact v.pos_iff.mpr B.scale_ne

namespace Local
variable {v : Valuation F G} {M : Finset E} {b c : E → V} {t : E → K v} {z w : V → F} {U : Finset V}
variable (L : Local v M b c t z w U)

open Classical in
/-- The actual site labels belonging to a particular residue child. -/
def child (p : K v × K v) := U.filter (fun u ↦ L.box.pos u=p)

lemma smaller (p : K v × K v) : (L.child p).card < U.card := by
  classical
  apply card_lt_card (filter_ssubset.mpr ?_)
  obtain ⟨u,hu,neq⟩ := L.nonconstant
  by_cases eq : L.box.pos L.box.origin=p
  · exact ⟨u,hu,fun h ↦ neq (h.trans eq.symm)⟩
  · exact ⟨_,L.box.origin_mem,eq⟩

open Classical in
/-- Set of true marks splitting in this single cut. These have distinct
residue score functions, even if other unmarked coordinate pairs coincide. -/
def crossing : Finset E := M.filter (fun e ↦ b e∈U ∧ c e∈U ∧ L.box.pos (b e) ≠ L.box.pos (c e))

theorem crossed {e : E} (he : e ∈ L.crossing) :
    e ∈ M ∧ b e∈U ∧ c e∈U ∧ score (L.box.pos (b e)) ≠ score (L.box.pos (c e)) ∧
    score (L.box.pos (b e)) (t e) = score (L.box.pos (c e)) (t e) ∧
    (L.box.pos (b e)).1≠(L.box.pos (c e)).1 ∧ t e=decode (L.box.pos (b e)) (L.box.pos (c e)) := by
  classical
  obtain ⟨hm,hb,hc,neq⟩ := mem_filter.mp he
  have ha := L.agrees e hm hb hc
  exact ⟨hm,hb,hc,fun eq ↦ neq (score_inj eq),ha,separated neq ha⟩

/-- Decoder does not require an ordering of the two site rosters. -/
theorem decode_comm {k : Type*} [Field k] (p q : k×k) : decode p q=decode q p := by
  unfold decode; rw [show q.2-p.2=-(p.2-q.2) by ring,show q.1-p.1=-(p.1-q.1) by ring,neg_div_neg_eq]

open Classical in
include L in
/-- The native finitary partition/decoder interface: nontrivial on `U`,
valid affine ties on every genuine internal edge, unique direction on all
crossing edges, and the `U`-cardinality strictly decreases on every child. -/
theorem split_rule : ∃ θ : V → K v×K v, 1 < (U.image θ).card ∧
    (∀ p, (U.filter (fun j ↦ θ j=p)).card < U.card) ∧
    (∀ e ∈ M, b e ∈ U → c e ∈ U → score (θ (b e)) (t e)=score (θ (c e)) (t e)) ∧
    (∀ e ∈ M, b e ∈ U → c e ∈ U → θ (b e)≠θ (c e) →
      (θ (b e)).1≠(θ (c e)).1 ∧ t e=decode (θ (b e)) (θ (c e))) := by
  classical
  refine ⟨L.box.pos,?_,L.smaller,L.agrees,fun _ he hb hc hn ↦ separated hn (L.agrees _ he hb hc)⟩
  obtain ⟨j,hj,ne⟩ := L.nonconstant
  exact one_lt_card.mpr ⟨_,mem_image_of_mem _ hj,_,mem_image_of_mem _ L.box.origin_mem,ne⟩

end Local

end Erdos104.SiteChord
end

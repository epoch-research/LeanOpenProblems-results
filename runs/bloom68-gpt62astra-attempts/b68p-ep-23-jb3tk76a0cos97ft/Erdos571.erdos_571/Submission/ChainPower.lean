import Submission.ChainCounts
import Submission.ChainGlue

/-! # Native clean-power counts and labelled/oriented copy interfaces -/
namespace E571.Chain
open Finset SimpleGraph Erdos571Clean Piece

theorem slice_eq_iff {V : Type*} {R : Finset V} {t : ℕ} {i j : Fin t} {x y : V} :
    rootSlice R i x = rootSlice R j y ↔ x = y ∧ (i = j ∨ x ∈ R) := by
  classical
  constructor
  · intro he; have hxy : x = y := by simpa using congrArg rootForget he
    subst y; by_cases h : x ∈ R
    · exact ⟨rfl,Or.inr h⟩
    · exact ⟨rfl,Or.inl (by simpa [rootSlice,h] using he)⟩
  · rintro ⟨rfl,h|h⟩
    · rw [h]
    · simp [rootSlice,h]

open scoped Classical in
/-- Each unpowered edge has exactly one occurrence per slice. This is true
for the root predicates of the saturated tests too. -/
theorem clean_edges {V : Type*} [Fintype V] (G : SimpleGraph V) (R : Finset V) (t : ℕ)
    (hi : G.IsIndepSet R) : (cleanPower G R t).edgeFinset.card = t*G.edgeFinset.card := by
  classical
  let put (p : Fin t × G.edgeSet) : (cleanPower G R t).edgeSet :=
    ⟨p.2.val.map (rootSlice R p.1),by
      obtain ⟨i,⟨e,he⟩⟩ := p
      induction e using Sym2.ind with | _ x y => exact ⟨i,x,y,he,rfl,rfl⟩⟩
  have inj : Function.Injective put := by
    have same {x y u v : V} {i j : Fin t} (ha : G.Adj x y)
        (hx : rootSlice R i x = rootSlice R j u) (hy : rootSlice R i y = rootSlice R j v) : i=j ∧ x=u ∧ y=v := by
      obtain ⟨hxu,hx⟩ := slice_eq_iff.mp hx; obtain ⟨hyv,hy⟩ := slice_eq_iff.mp hy
      exact ⟨hx.elim id (fun hx' => hy.resolve_right (fun hy' => hi hx' hy' ha.ne ha)),hxu,hyv⟩
    rintro ⟨i,⟨e,he⟩⟩ ⟨j,⟨e',he'⟩⟩
    induction e using Sym2.ind with | _ x y =>
      induction e' using Sym2.ind with | _ u v =>
        intro h
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
          obtain ⟨h,h₁,h₂⟩ := same he h₁ h₂ <;> apply Prod.ext h (Subtype.ext (Sym2.eq_iff.mpr ?_))
        · exact Or.inl ⟨h₁,h₂⟩
        · exact Or.inr ⟨h₁,h₂⟩
  have surj : Function.Surjective put := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with | _ x y =>
      obtain ⟨i,u,v,ha,hx,hy⟩ := he
      exact ⟨(i,⟨s(u,v),ha⟩),Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨hx,hy⟩))⟩
  rw [edgeFinset_card, ← Fintype.card_congr (Equiv.ofBijective put ⟨inj,surj⟩),Fintype.card_prod,Fintype.card_fin,card_edgeSet]

theorem clean_edges_nat {V : Type*} [Fintype V] (G : SimpleGraph V) (R : Finset V) (t : ℕ) (hi : G.IsIndepSet R) :
    Nat.card (cleanPower G R t).edgeSet = t*Nat.card G.edgeSet := by
  classical
  simpa only [Nat.card_eq_fintype_card,card_edgeSet] using clean_edges G R t hi

namespace Piece.Placement
variable {V : Type*} {G : SimpleGraph V} {S : Piece} {k t : ℕ} {r : Role → Prop} [DecidablePred r]

@[simp] theorem toCopy_apply (f : Placement G S k r t) (v : RootPowerVertex (S.roots k r) t) : f.toCopy v = f.get (name v) := rfl
@[simp] theorem ofCopy_name [Nonempty V] (f : (S.Power k r t).Copy G) (v : RootPowerVertex (S.roots k r) t) :
    (ofCopy f).get (name v) = f v := by simp [ofCopy,dif_pos (name_live v)]

theorem ofSlices_stamp [Nonempty V] (ht : 0 < t) (f : Fin t → (S.graph k).Copy G)
    (hc : ∀ i j (v w : S.Vertex k), f i v = f j w ↔ v = w ∧ (i = j ∨ r v.val)) (i : Fin t) (v : S.Vertex k) :
    (ofSlices ht f hc).get (stamp r i v.val) = f i v := by
  classical
  rw [← name_slice i v]; unfold ofSlices; rw [ofCopy_name]
  by_cases h : r v.val
  · simp [rootSlice,h]; exact (hc ⟨0,ht⟩ i v v).mpr ⟨rfl,Or.inr h⟩
  · simp [rootSlice,h]; rfl

theorem select_stamp {q : ℕ} (f : Placement G S k r q) (e : Fin t ↪ Fin q) (i : Fin t) (x : Role) :
    (f.select e).get (stamp r i x) = f.get (stamp r (e i) x) := by by_cases h : r x <;> simp [select,stamp,h]

/-- On a fixed supported piece the equality of slice labels is exactly the
intended clean equivalence. Valid even with zero roots or zero slices. -/
theorem get_eq_iff (f : Placement G S k r t) {i j : Fin t} {x y : Role}
    (hx : x ∈ S.verts k) (hy : y ∈ S.verts k) : f.get (stamp r i x) = f.get (stamp r j y) ↔
      x = y ∧ (i=j ∨ r x) := by
  have hh : f.get (stamp r i x) = f.get (stamp r j y) ↔ stamp r i x = stamp r j y :=
    ⟨fun he => f.clean (stamp_live i hx) (stamp_live j hy) he,congrArg f.get⟩
  rw [hh]; constructor
  · intro he; obtain rfl : x=y := congrArg (fun z : Name t => z.2) he
    by_cases h : r x
    · exact ⟨rfl,Or.inr h⟩
    · exact ⟨rfl,Or.inl (by simpa [stamp,h] using he)⟩
  · rintro ⟨rfl,h|h⟩; exacts [h ▸ rfl,by simp [stamp,h]]

end Piece.Placement

namespace Word
variable (W : Word)
open scoped Classical in
theorem power_edges (t : ℕ) : (W.power t).edgeFinset.card = t*W.measure := by
  classical
  rw [← W.edge_count, edgeFinset_card,← Nat.card_eq_fintype_card,edgeFinset_card,← Nat.card_eq_fintype_card]
  exact clean_edges_nat W.graph W.roots t W.independent

theorem power_order (t : ℕ) : Fintype.card (RootPowerVertex W.roots t) = W.longCount+1 + t*(W.measure-W.longCount) := by
  rw [card_rootPowerVertex,W.free_count,W.root_count]

theorem occurs_iff {n : ℕ} [Nonempty (Fin n)] (H : Host n) (base : Bool) (t : ℕ) : W.Occurs H base t ↔
    ∃ f : Placement H.G W.shape W.k (Permanent W.k) t, f.Oriented (H := H) base := by
  constructor
  · rintro ⟨f,h⟩; refine ⟨Placement.ofCopy f,fun p hp => ?_⟩
    have eqn := name_decode p hp
    rw [← eqn,Placement.ofCopy_name,name_snd]; exact h _
  · rintro ⟨f,h⟩; exact ⟨f.toCopy,fun v => by simpa only [Placement.toCopy_apply,name_snd] using h _ (name_live v)⟩

end Word
end E571.Chain

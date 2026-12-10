import Submission.NearGeomBase

/-! Matching two equal multiset rows, with duplicate observations kept separate. -/
noncomputable section
namespace Erdos66.Geom
open Finset
section Finite
variable {α β γ : Type*}

open Classical in
private def sliceEquiv (S : Finset α) (a : α → γ) (y : γ) :
    {x : S // a x.val = y} ≃ (S.filter (a · = y)) where
  toFun x := ⟨x.val.val,mem_filter.mpr ⟨x.val.property,x.property⟩⟩
  invFun x := ⟨⟨x.val,(mem_filter.mp x.property).1⟩,(mem_filter.mp x.property).2⟩

/-- Match the *occurrences* with the same observation. No injectivity of either
observation map is needed. -/
theorem equiv_of_map_eq {S : Finset α} {T : Finset β} {a : α → γ} {b : β → γ}
    (h : S.val.map a = T.val.map b) : ∃ e : S ≃ T, ∀ x : S, b (e x).val = a x.val := by
  classical
  have hs (y : γ) : (S.filter (a · = y)).card = (T.filter (b · = y)).card := by
    have eq := congrArg (Multiset.count y) h
    calc
      _ = ((S.val.map a).count y) := by rw [Multiset.count_map,←filter_val]; apply congrArg Finset.card; ext; simp [eq_comm]
      _ = _ := eq
      _ = _ := by rw [Multiset.count_map,←filter_val]; apply congrArg Finset.card; ext; simp [eq_comm]
  let slice (y : γ) : {x : S // a x.val = y} ≃ {x : T // b x.val = y} :=
    (sliceEquiv S a y).trans (((S.filter (a · = y)).equivFin.trans ((finCongr (hs y)).trans
      (T.filter (b · = y)).equivFin.symm)).trans (sliceEquiv T b y).symm)
  exact ⟨Equiv.ofFiberEquiv slice, Equiv.ofFiberEquiv_map slice⟩

/-- If a transport injects actual edges and preserves marks, their marked
multiset is a submultiset of the destination; use both directions for equality. -/
lemma map_le_of_transport {S : Finset α} {T : Finset β} {a : α → γ} {b : β → γ}
    (φ : α → β) (ht : Set.MapsTo φ ↑S ↑T) (hj : Set.InjOn φ ↑S) (hm : ∀ x ∈ S, b (φ x)=a x) :
    S.val.map a ≤ T.val.map b := by
  classical
  apply Multiset.le_iff_count.mpr
  intro y
  simp only [Multiset.count_map,←filter_val]
  apply card_le_card_of_injOn φ
  · intro x hx; obtain ⟨hx,hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ht hx,hy.trans (hm x hx).symm⟩
  · exact hj.mono (filter_subset _ _)
end Finite

namespace Layout
variable {A : Layout} {f i j d d' c α : ℕ}

lemma reg_eq_of_row (hr : A.row f i j d c = A.row f i j d' c) :
    A.reg f i j d c α ↔ A.reg f i j d' c α := by
  classical
  have hh := congrArg (Multiset.countP (fun o : ℕ × ℕ × ℕ => o.1=α)) hr
  change Multiset.countP _ (Multiset.map _ _) = Multiset.countP _ (Multiset.map _ _) at hh
  simp only [Multiset.countP_map,obs] at hh
  exact iff_of_eq (congrArg (fun k : ℕ => k ≤ 1) hh)

/-- Deterministic matching on digit pairs for previously fixed labels and carry.
Off its relevant fiber it is allowed to be arbitrary (here the identity). -/
def rowMatch (A : Layout) (f i j d d' c : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := by
  classical
  exact if h : A.row f i j d c = A.row f i j d' c ∧ v ∈ A.fiber f i j d c then
    ((equiv_of_map_eq h.1).choose ⟨v,h.2⟩).val else v

lemma rowMatch_mem (hr : A.row f i j d c = A.row f i j d' c) {v : ℕ × ℕ} (hv : v ∈ A.fiber f i j d c) :
    A.rowMatch f i j d d' c v ∈ A.fiber f i j d' c := by
  classical simp only [rowMatch,dif_pos (And.intro hr hv)]; exact Subtype.property _

lemma rowMatch_obs (hr : A.row f i j d c = A.row f i j d' c) {v : ℕ × ℕ} (hv : v ∈ A.fiber f i j d c) :
    A.obs f i j c (A.rowMatch f i j d d' c v) = A.obs f i j c v := by
  classical simp only [rowMatch,dif_pos (And.intro hr hv)]; exact (equiv_of_map_eq hr).choose_spec ⟨v,hv⟩

lemma rowMatch_inj (hr : A.row f i j d c = A.row f i j d' c) :
    Set.InjOn (A.rowMatch f i j d d' c) ↑(A.fiber f i j d c) := by
  classical
  intro v hv w hw e
  change v ∈ A.fiber f i j d c at hv; change w ∈ A.fiber f i j d c at hw
  simp only [rowMatch,dif_pos (And.intro hr hv),dif_pos (And.intro hr hw)] at e
  exact congrArg Subtype.val ((equiv_of_map_eq hr).choose.injective (Subtype.ext e))
end Layout
end Erdos66.Geom

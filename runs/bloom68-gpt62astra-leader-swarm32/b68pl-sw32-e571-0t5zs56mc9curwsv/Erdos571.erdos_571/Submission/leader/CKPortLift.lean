import Submission.CKProxy
import Submission.CKPortDef
import Submission.CKLightLift

/-! # Turning the surviving family of colored paths into an anchored model -/

open Finset SimpleGraph Function
open scoped Classical

namespace Erdos571.CK

namespace PortRealization
variable {l : ℕ} {V : Type*} [DecidableEq V]
private abbrev Lw (w : Port.Word l V) := w (Port.L l)
private abbrev Rw (w : Port.Word l V) := w (Port.R l)
private abbrev XV (Q : Finset (Port.Word l V)) := (Q.image Lw) ⊕ (Q.image Rw)
private abbrev E (Q : Finset (Port.Word l V)) (h : Set.InjOn Port.pair (↑Q : Set (Port.Word l V))) :=
  OE (portProxy Q Lw Rw h) Sum.isRight

private def lv (Q : Finset (Port.Word l V)) (q:Q) : Q.image Lw :=
  ⟨Lw q.val, mem_image_of_mem _ q.prop⟩
private def rv (Q : Finset (Port.Word l V)) (q:Q) : Q.image Rw :=
  ⟨Rw q.val, mem_image_of_mem _ q.prop⟩

private lemma label_exists (Q : Finset (Port.Word l V)) (he : Set.InjOn Port.pair (↑Q : Set (Port.Word l V)))
    (e : E Q he) : ∃ q : Q, e.val.1 = .inl (lv Q q) ∧ e.val.2 = .inr (rv Q q) := by
  rcases e with ⟨⟨a|a,b|b⟩, hadj, hc, hd⟩ <;> try contradiction
  obtain ⟨q,hq₁,hq₂⟩ := (portProxy_adj_lr Q Lw Rw he).mp hadj
  exact ⟨q, congrArg Sum.inl (Subtype.ext hq₁.symm), congrArg Sum.inr (Subtype.ext hq₂.symm)⟩

private noncomputable def lbl (Q : Finset (Port.Word l V)) (he : Set.InjOn Port.pair (↑Q : Set (Port.Word l V))) : E Q he ↪ Q where
  toFun e := (label_exists Q he e).choose
  inj' e f h := by
    obtain ⟨a,b⟩ := (label_exists Q he e).choose_spec
    obtain ⟨a',b'⟩ := (label_exists Q he f).choose_spec
    change (label_exists Q he e).choose = (label_exists Q he f).choose at h
    exact Subtype.ext (Prod.ext (a.trans ((congrArg (fun q => Sum.inl (lv Q q)) h).trans a'.symm))
      (b.trans ((congrArg (fun q => Sum.inr (rv Q q)) h).trans b'.symm)))

private def physical (Q : Finset (Port.Word l V)) : XV Q → V := Sum.elim (↑) (↑)
private def ix {l : ℕ} (i : Fin (l+2)) : Fin (l+4) := ⟨i.val+1, by omega⟩

private def caps (x y : V) (hxy : x ≠ y) : Bool ↪ V where
  toFun b := if b then y else x
  inj' := by rintro (a|a) (b|b) h <;> simp_all

private lemma slot_ne (l : ℕ) : Port.L l ≠ Port.R l := by
  intro h; have := congrArg Fin.val h; simp at this

private def points (Q : Finset (Port.Word l V)) (φ : V → Fin (l+4))
    (pL : ∀ a : Q.image Lw, φ a = Port.L l) (pR : ∀ b : Q.image Rw, φ b = Port.R l) : XV Q ↪ V where
  toFun := physical Q
  inj' := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (slot_ne l <| (pL _).symm.trans ((congrArg φ h).trans (pR _)))
    · exact False.elim (slot_ne l <| (pL _).symm.trans ((congrArg φ h.symm).trans (pR _)))
    · exact congrArg Sum.inr (Subtype.ext h)

/-- Every thinned family whose words have a simultaneous coloring by positions
represents a subdivision of its own proxy, including the two anchors. -/
theorem model_of_words {G : SimpleGraph V} (Q : Finset (Port.Word l V)) {x y : V}
    (φ : V → Fin (l+4)) (hxy : x ≠ y)
    (ha : ∀ w ∈ Q, w 0 = x ∧ w (Fin.last (l+3)) = y ∧ ∀ i, φ (w i) = i)
    (hs : ∀ w ∈ Q, Port.Steps G w)
    (he : Set.InjOn Port.pair (↑Q : Set (Port.Word l V))) (hd : (↑Q : Set (Port.Word l V)).PairwiseDisjoint Port.foot) :
    Nonempty (AnchorModel (portProxy Q Lw Rw he) Sum.isRight l G) := by
  have hL (a : Q.image Lw) : φ a = Port.L l := by
    obtain ⟨w,hw,hwa⟩ := mem_image.mp a.prop
    exact hwa ▸ (ha w hw).2.2 _
  have hR (a : Q.image Rw) : φ a = Port.R l := by
    obtain ⟨w,hw,hwa⟩ := mem_image.mp a.prop
    exact hwa ▸ (ha w hw).2.2 _
  let old := points Q φ hL hR
  let cap := caps x y hxy
  let word (e : E Q he) := (lbl Q he e).val
  have hw (e : E Q he) : word e ∈ Q := (lbl Q he e).prop
  let path (e : E Q he) (i : Fin (l+2)) : V := word e (ix i)
  have hcapx (h : Q.Nonempty) : φ x = 0 := by
    obtain ⟨w,hw'⟩ := h
    exact (ha w hw').1 ▸ (ha w hw').2.2 0
  have hcapy (h : Q.Nonempty) : φ y = Fin.last (l+3) := by
    obtain ⟨w,hw'⟩ := h
    exact (ha w hw').2.1 ▸ (ha w hw').2.2 _
  have hoc (u : XV Q) (b : Bool) : old u ≠ cap b := by
    have hne : Q.Nonempty := by
      rcases u with v | v <;> exact Finset.image_nonempty.mp ⟨v.val,v.prop⟩
    have hx := hcapx hne; have hy := hcapy hne
    intro h
    have e := congrArg φ h
    rcases u with v|v <;> cases b <;> change φ (v : V) = _ at e
    · change φ _ = φ x at e; rw [hL, hx] at e; exact Fin.ne_of_val_ne (by simp) e
    · change φ _ = φ y at e; rw [hL, hy] at e; exact Fin.ne_of_val_ne (by simp) e
    · change φ _ = φ x at e; rw [hR, hx] at e; exact Fin.ne_of_val_ne (by simp) e
    · change φ _ = φ y at e; rw [hR, hy] at e; exact Fin.ne_of_val_ne (by simp) e
  have hmi (e : E Q he) (i : Fin l) : φ (path e i.castSucc.succ) = Port.mid i :=
    (ha (word e) (hw e)).2.2 _
  refine ⟨AnchorModel.ofPaths old cap path hoc ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro e i u h
    have eq := congrArg φ h
    rw [hmi] at eq
    rcases u with v|v <;> change Port.mid i = φ v at eq
    · rw [hL] at eq; have := congrArg Fin.val eq; simp at this
    · rw [hR] at eq; have hh := congrArg Fin.val eq; simp at hh; omega
  · intro e i b h
    have eq := congrArg φ h
    rw [hmi] at eq
    cases b
    · change Port.mid i = φ x at eq; rw [hcapx ⟨_,hw e⟩] at eq
      have := congrArg Fin.val eq; simp at this
    · change Port.mid i = φ y at eq; rw [hcapy ⟨_,hw e⟩] at eq
      have hh := congrArg Fin.val eq; simp at hh; omega
  · rintro ⟨e,i⟩ ⟨f,j⟩ hij
    change path e i.castSucc.succ = path f j.castSucc.succ at hij
    have hi' : i = j := Port.mid_inj.mp <| (hmi e i).symm.trans ((congrArg φ hij).trans (hmi f j))
    have hf (e' : E Q he) (i' : Fin l) : path e' i'.castSucc.succ ∈ Port.foot (word e') :=
      Port.mem_foot.mpr ⟨i',rfl⟩
    have he' : word e = word f := by
      by_contra h
      exact Finset.disjoint_left.mp (hd (hw e) (hw f) h) (hf e i) (hij.symm ▸ hf f j)
    exact Prod.ext ((lbl Q he).injective (Subtype.ext he')) hi'
  · rintro (v|v)
    · obtain ⟨w,hw',hh⟩ := mem_image.mp v.prop
      change G.Adj v.val x
      rw [← hh, ← (ha w hw').1]; exact (Port.steps_left (hs _ hw')).symm
    · obtain ⟨w,hw',hh⟩ := mem_image.mp v.prop
      change G.Adj v.val y
      rw [← hh, ← (ha w hw').2.1]; exact Port.steps_right (hs _ hw')
  · intro e
    obtain ⟨h,-⟩ := (label_exists Q he e).choose_spec
    rw [h]; rfl
  · intro e
    obtain ⟨-,h⟩ := (label_exists Q he e).choose_spec
    rw [h]; rfl
  · intro e i
    exact hs _ (hw e) (show Fin (l+3) from ⟨i.val+1,by omega⟩)
end PortRealization

/-- Lift a copy of the old connected pattern through the proxy of a separated
family of paths. The proper coloring may agree with or reverse that of the proxy. -/
theorem model_of_port_copy {U V : Type*} [DecidableEq V] {H : SimpleGraph U} {c : U → Bool} {G : SimpleGraph V}
    {l : ℕ} (Q : Finset (Port.Word l V)) {x y : V} (φ : V → Fin (l+4)) (hxy : x ≠ y)
    (ha : ∀ w ∈ Q, w 0 = x ∧ w (Fin.last (l+3)) = y ∧ ∀ i, φ (w i) = i)
    (hs : ∀ w ∈ Q, Port.Steps G w) (he : Set.InjOn Port.pair (↑Q : Set (Port.Word l V)))
    (hd : (↑Q : Set (Port.Word l V)).PairwiseDisjoint Port.foot) (hH : H.Preconnected) (hc : IsColor H c)
    (h : H ⊑ portProxy Q (· (Port.L l)) (· (Port.R l)) he) : Nonempty (AnchorModel H c l G) := by
  obtain ⟨M⟩ := PortRealization.model_of_words Q φ hxy ha hs he hd
  exact M.of_copy hH hc (fun _ _ hadj => portProxy_proper Q _ _ he hadj) h.some

end Erdos571.CK

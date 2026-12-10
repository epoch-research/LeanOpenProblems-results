import Submission.PathBase
import Submission.LightColor
import Submission.LightPack

/-! The light path lemma: a large family of simple paths with bounded proper fibers
contains a dense capped shadow with private interiors. -/
namespace Ex571
open Finset

namespace Light

open Classical in
/-- Turn a colored, compatible link family into a capped shadow. The ordered edges
are the image of `Link.edge`; injectivity on the family preserves its cardinality. -/
private theorem caps_of_links {V : Type} [Fintype V] {G : SimpleGraph V} {k Δ : ℕ}
    {s t : V} (st : s ≠ t) (deg : ∀ v, G.degree v ≤ Δ) (D : Finset (Link V))
    (valid : ∀ q ∈ D, Valid G k s t q) (c : V → Fin 3) (col : ∀ q ∈ D, Colored c q)
    (inj : Set.InjOn Link.edge (↑D : Set (Link V)))
    (sep : ∀ q ∈ D, ∀ r ∈ D, q ≠ r → q.mid.Disjoint r.mid) :
    ∃ H : Caps G k, H.L.card + H.R.card ≤ 2*Δ ∧ H.E.card = D.card := by
  classical
  let L := D.image Link.x
  let R := D.image Link.y
  let E := D.image Link.edge
  have left (x : V) (hx : x ∈ L) : G.Adj s x ∧ c x = 0 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact ⟨(valid _ hq).leftAdj, (col _ hq).1⟩
  have right (y : V) (hy : y ∈ R) : G.Adj t y ∧ c y = 1 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact ⟨(valid _ hq).rightAdj, (col _ hq).2.1⟩
  have outside (v : V) (hv : v ∈ L ∪ R) : v ≠ s ∧ v ≠ t := by
    have hex : ∃ q ∈ D, v ∈ q.between := by
      rcases mem_union.mp hv with hx | hy
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
        exact ⟨q,hq,q.x_mem⟩
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
        exact ⟨q,hq,q.y_mem⟩
    obtain ⟨q,hq,hv⟩ := hex
    exact ⟨fun h => (valid q hq).avoid_s (h ▸ hv), fun h => (valid q hq).avoid_t (h ▸ hv)⟩
  let rep (e : V × V) : Link V :=
    if he : e ∈ E then (mem_image.mp he).choose else ⟨e.1, [], e.2⟩
  have hr (e : V × V) (he : e ∈ E) : rep e ∈ D ∧ (rep e).edge = e := by
    simpa only [rep, dif_pos he] using (mem_image.mp he).choose_spec
  let H : Caps G k := {
    s := s, t := t, st := st, L := L, R := R
    disj := disjoint_left.mpr fun x hx hy => (by decide : (0 : Fin 3) ≠ 1)
      ((left x hx).2.symm.trans (right x hy).2)
    outside := ⟨fun hs => (outside s hs).1 rfl, fun ht => (outside t ht).2 rfl⟩
    leftAdj := fun x hx => (left x hx).1
    rightAdj := fun y hy => (right y hy).1
    E := E
    ends := by
      intro e he
      obtain ⟨q,hq,rfl⟩ := mem_image.mp he
      exact ⟨mem_image_of_mem Link.x hq, mem_image_of_mem Link.y hq⟩
    mid := fun e => (rep e).mid
    len := fun e he => (valid _ (hr e he).1).len
    chain := by
      intro e he
      have hx : (rep e).x = e.1 := congrArg Prod.fst (hr e he).2
      have hy : (rep e).y = e.2 := congrArg Prod.snd (hr e he).2
      simpa only [Link.between, List.cons_append, hx, hy] using (valid _ (hr e he).1).chain
    nodup := fun e he => (valid _ (hr e he).1).mid_nodup
    privateV := by
      intro e he v hv
      have hq := (hr e he).1
      have val := valid _ hq
      have hc := (col _ hq).2.2 v hv
      have hb := Link.mid_mem hv
      refine ⟨fun h => val.avoid_s (h ▸ hb), fun h => val.avoid_t (h ▸ hb), ?_⟩
      intro h
      rcases mem_union.mp h with hl | hr'
      · exact (by decide : (2 : Fin 3) ≠ 0) (hc.symm.trans (left _ hl).2)
      · exact (by decide : (2 : Fin 3) ≠ 1) (hc.symm.trans (right _ hr').2)
    privateE := by
      intro e he f hf hef
      apply sep _ (hr e he).1 _ (hr f hf).1
      exact fun h => hef ((hr e he).2.symm.trans ((congrArg Link.edge h).trans (hr f hf).2)) }
  have hL : L ⊆ G.neighborFinset s := fun x hx => (G.mem_neighborFinset ..).mpr (left x hx).1
  have hR : R ⊆ G.neighborFinset t := fun y hy => (G.mem_neighborFinset ..).mpr (right y hy).1
  have dL : L.card ≤ Δ := (card_le_card hL).trans (deg s)
  have dR : R.card ≤ Δ := (card_le_card hR).trans (deg t)
  exact ⟨H, (Nat.add_le_add dL dR).trans_eq (two_mul Δ).symm, card_image_of_injOn inj⟩

end Light
open Light

/-- With light segment fibers, a loss depending only on `k,B` suffices after
pigeonholing the two caps. The proof also works with empty middles (`k = 1`). -/
theorem light_lemma : LightLemma := by
  classical
  intro k B hk
  refine ⟨3^(k+1) * (B+(k-1)^2*B^2), ?_⟩
  intro V _ G Δ deg A hA paths bound
  obtain ⟨s,t,P,hmass,memA⟩ := common_caps hk hA paths
  have valid (q : Link V) (hq : q ∈ P) := valid_of_path paths (memA q hq)
  obtain ⟨c,T,hTP,hcolor,col⟩ := separate_roles hk P valid
  obtain ⟨D,hDT,hpack,inj,sep⟩ := pack_links hk paths bound T (fun q hq => memA q (hTP hq))
  have hP : P.Nonempty := by
    by_contra h
    have hem := not_nonempty_iff_eq_empty.mp h
    exact (not_le_of_gt (card_pos.mpr hA)) (by simpa [hem] using hmass)
  obtain ⟨q,hq⟩ := hP
  obtain ⟨H,hdeg,hE⟩ := caps_of_links (valid q hq).st deg D (fun r hr => valid r (hTP (hDT hr)))
    c (fun r hr => col r (hDT hr)) inj sep
  refine ⟨H,hdeg,?_⟩
  rw [hE]
  calc
    A.card ≤ (Fintype.card V)^2 * P.card := hmass
    _ ≤ (Fintype.card V)^2 * (3^(k+1) * T.card) := Nat.mul_le_mul_left _ hcolor
    _ ≤ (Fintype.card V)^2 * (3^(k+1) * ((B+(k-1)^2*B^2)*D.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpack)
    _ = _ := by ac_rfl

end Ex571

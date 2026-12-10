import Submission.SpokeBatch
import Submission.Splice

/-! Request indexing for the two-spoke batches, and reconstruction from a routing. -/

namespace EGWithin
open EGSpokes SimpleGraph
open scoped Classical
universe u
variable {V : Type u}

/-- One local two-spoke pairing, together with its conflict-free batch labels. -/
structure Plan (S : Finset (V × V)) where
  Q : Pairing S
  k : ℕ
  col : Spoke V V → Fin k
  strict : ∀ p ∈ Q.packets, ∀ q ∈ Q.packets, col p = col q → Clash p q → p = q

/-- Color fiber of a two-spoke plan. -/
noncomputable def Plan.group {S : Finset (V × V)} (P : Plan S) (j : Fin P.k) :=
  P.Q.packets.filter (fun p ↦ P.col p = j)

lemma card_le_row_on (S : Finset (V × V)) (H : Finset V) (sub : ∀ e ∈ S, e.1 ∈ H) {D : ℕ}
    (hD : ∀ v, rowDegree S v ≤ D) : S.card ≤ H.card * D := by
  classical
  calc S.card = ∑ v ∈ H, rowDegree S v := Finset.card_eq_sum_card_fiberwise sub
       _ ≤ ∑ _v ∈ H, D := Finset.sum_le_sum (fun v _ ↦ hD v)
       _ = _ := by simp

lemma center_on {S : Finset (V × V)} (Q : Pairing S) (H : Finset V)
    (sub : ∀ e ∈ S, e.1 ∈ H) (v : V) : (Q.packets.filter (·.x = v)).card ≤ H.card := by
  classical
  apply Finset.card_le_card_of_injOn Spoke.a
  · intro p hp
    exact sub (p.a,p.x) (Q.sub p (Finset.mem_filter.mp hp).1 (by simp))
  · intro p hp q hq he
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hy⟩ := Finset.mem_filter.mp hq
    exact Q.unique_of_edge hp hq (e := (p.a,v)) (by simp [hx]) (by simp [he,hy])

/-- Make the plan with a bound depending on the cardinal of the actual block
`H`, without changing the ambient type of its physical vertices. -/
theorem exists_plan (S : Finset (V × V)) (H : Finset V) (sub : ∀ e ∈ S, e.1 ∈ H)
    {D cap : ℕ} (hc : 0 < cap) (hdc : D ≤ cap) (hd : ∀ v, rowDegree S v ≤ D) :
    ∃ P : Plan S, P.k = H.card + 2*D + H.card + 1 ∧ ∀ j, (P.group j).card ≤ cap := by
  classical
  obtain ⟨Q⟩ := exists_pairing S
  have hbound (p : Spoke V V) : (Q.packets.filter (Clash p)).card ≤ H.card + 2 * D := by
    let c := Q.packets.filter (·.x = p.x)
    let a := Q.packets.filter (p.a ∈ ·.ends)
    let b := Q.packets.filter (p.b ∈ ·.ends)
    have hs : Q.packets.filter (Clash p) ⊆ c ∪ (a ∪ b) := by
      intro q hq
      obtain ⟨hq,h⟩ := Finset.mem_filter.mp hq
      rcases h with hx | he
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq,hx.symm⟩)
      · obtain ⟨v,hv,hw⟩ := Finset.not_disjoint_iff.mp he
        rcases Finset.mem_insert.mp hv with rfl | ht
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq,hw⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, Finset.mem_singleton.mp ht ▸ hw⟩))
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_union_le c (a ∪ b)
    have h3 := Finset.card_union_le a b
    have h4 : c.card ≤ H.card := center_on Q H sub p.x
    have h5 : a.card ≤ D := (Q.row_bound p.a).trans (hd _)
    have h6 : b.card ≤ D := (Q.row_bound p.b).trans (hd _)
    omega
  obtain ⟨col,hp,hsize⟩ := cap_color _ Clash (fun _ _ ↦ Clash.symm) hc (fun p _ ↦ hbound p)
    (Q.card_packets_le.trans ((card_le_row_on S H sub hd).trans (Nat.mul_le_mul_left _ hdc)))
  exact ⟨⟨Q,_,col,hp⟩,rfl,hsize⟩

namespace Plan
variable {S : Finset (V × V)} (P : Plan S)

/-- The request at a site connects its packet's last anchor to the first
anchor of the next packet in its color class (cyclically). -/
abbrev Site := (j : Fin P.k) × ↥(P.group j)

abbrev packet (i : P.Site) := i.2.val
abbrev batch (i : P.Site) := i.1

lemma packet_mem (i : P.Site) : P.packet i ∈ P.Q.packets := (Finset.mem_filter.mp i.2.property).1
lemma col_packet (i : P.Site) : P.col (P.packet i) = i.1 := (Finset.mem_filter.mp i.2.property).2

noncomputable def packetEquiv : P.Site ≃ ↥P.Q.packets where
  toFun i := ⟨P.packet i,P.packet_mem i⟩
  invFun p := ⟨P.col p, p.val, Finset.mem_filter.mpr ⟨p.property,rfl⟩⟩
  left_inv := by rintro ⟨j,p,hp⟩; have he := (Finset.mem_filter.mp hp).2; subst j; rfl
  right_inv := by intro p; rfl

lemma card_site : Fintype.card P.Site = P.Q.packets.card := by
  rw [Fintype.card_congr P.packetEquiv,Fintype.card_coe]

lemma packet_injective : Function.Injective P.packet := by
  intro i j h; exact P.packetEquiv.injective (Subtype.ext h)

noncomputable def rotate (j : Fin P.k) : Equiv.Perm (↥(P.group j)) :=
  ((P.group j).equivFin.trans (finRotate _)).trans (P.group j).equivFin.symm

noncomputable def next : Equiv.Perm P.Site := Equiv.sigmaCongrRight P.rotate

@[simp] lemma batch_next (i : P.Site) : P.batch (P.next i) = P.batch i := rfl

noncomputable def src (i : P.Site) := (P.packet i).b
noncomputable def dst (i : P.Site) := (P.packet (P.next i)).a

lemma different {i j : P.Site} (hbatch : P.batch i = P.batch j) (hne : i ≠ j) :
    ¬Clash (P.packet i) (P.packet j) := by
  intro h
  exact hne (P.packet_injective (P.strict _ (P.packet_mem i) _ (P.packet_mem j)
    ((P.col_packet i).trans (hbatch.trans (P.col_packet j).symm)) h))

lemma anchors_distinct {i j : P.Site} (hb : P.batch i = P.batch j) :
    (P.packet i).b ≠ (P.packet j).a := by
  by_cases he : i = j
  · subst j; exact (P.Q.proper _ (P.packet_mem i)).symm
  · have hd : Disjoint (P.packet i).ends (P.packet j).ends :=
      Classical.not_not.mp (fun hh ↦ P.different hb he (.inr hh))
    intro hx
    exact Finset.disjoint_left.mp hd (by simp [Spoke.ends] : (P.packet i).b ∈ (P.packet i).ends)
      (by rw [hx]; simp [Spoke.ends])

lemma src_ne_dst (i : P.Site) : P.src i ≠ P.dst i := P.anchors_distinct rfl

lemma inj_x {i j : P.Site} (hb : P.batch i = P.batch j) (hx : (P.packet i).x = (P.packet j).x) : i=j := by
  by_contra hn; exact P.different hb hn (.inl hx)

lemma disjoint_endpoints {i j : P.Site} (hb : P.batch i = P.batch j) (hn : i ≠ j) :
    Disjoint ({P.src i,P.dst i} : Finset V) {P.src j,P.dst j} := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with hy | hy
  · apply P.different hb hn
    right; rw [Finset.not_disjoint_iff]; exact ⟨P.src i, by simp [Spoke.ends,src], by rw [hy]; simp [Spoke.ends,src]⟩
  · exact P.anchors_distinct (i := i) (j := P.next j) (by simpa) hy
  · exact P.anchors_distinct (i := j) (j := P.next i) (by simpa using hb.symm) hy.symm
  · apply P.different (i := P.next i) (j := P.next j) (by simpa) (fun h ↦ hn (P.next.injective h))
    right; rw [Finset.not_disjoint_iff]; exact ⟨P.dst i, by simp [Spoke.ends,dst], by rw [hy]; simp [Spoke.ends,dst]⟩

lemma src_load (x : V) : ((Finset.univ : Finset P.Site).filter (fun i ↦ P.src i = x)).card ≤ rowDegree S x := by
  classical
  refine le_trans (Finset.card_le_card_of_injOn P.packet ?_ P.packet_injective.injOn) (P.Q.row_bound x)
  intro i hi
  exact Finset.mem_filter.mpr ⟨P.packet_mem i, by rw [← (Finset.mem_filter.mp hi).2]; simp [src,Spoke.ends]⟩

lemma dst_load (x : V) : ((Finset.univ : Finset P.Site).filter (fun i ↦ P.dst i = x)).card ≤ rowDegree S x := by
  classical
  refine le_trans (Finset.card_le_card_of_injOn (fun i ↦ P.packet (P.next i)) ?_
    (P.packet_injective.comp P.next.injective).injOn) (P.Q.row_bound x)
  intro i hi
  exact Finset.mem_filter.mpr ⟨P.packet_mem _, by rw [← (Finset.mem_filter.mp hi).2]; simp [dst,Spoke.ends]⟩

lemma batch_load (j : Fin P.k) : ((Finset.univ : Finset P.Site).filter (fun i ↦ P.batch i = j)).card ≤ (P.group j).card := by
  classical
  apply Finset.card_le_card_of_injOn P.packet _ P.packet_injective.injOn
  intro i hi
  exact Finset.mem_filter.mpr ⟨P.packet_mem i, (P.col_packet i).trans (Finset.mem_filter.mp hi).2⟩

lemma mem_edge_left (i : P.Site) : ((P.packet i).a,(P.packet i).x) ∈ S := P.Q.sub _ (P.packet_mem i) (by simp)
lemma mem_edge_right (i : P.Site) : ((P.packet i).b,(P.packet i).x) ∈ S := P.Q.sub _ (P.packet_mem i) (by simp)

/-- A site in the cyclic enumeration of one color. -/
noncomputable def enum (j : Fin P.k) (i : Fin (P.group j).card) : P.Site := ⟨j,(P.group j).equivFin.symm i⟩

@[simp] lemma batch_enum {j} (i : Fin (P.group j).card) : P.batch (P.enum j i) = j := rfl

lemma enum_inj (j : Fin P.k) : Function.Injective (P.enum j) := by
  intro i l he
  have h := congrArg P.packet he
  exact (P.group j).equivFin.symm.injective (Subtype.ext h)

lemma enum_surj {j} (z : P.Site) (hz : P.batch z = j) : ∃ i, P.enum j i = z := by
  obtain ⟨k,z⟩ := z
  change k=j at hz; subst j
  exact ⟨(P.group k).equivFin z, by simp [enum]⟩

lemma next_enum {j} [NeZero (P.group j).card] (i : Fin (P.group j).card) :
    P.next (P.enum j i) = P.enum j (i+1) := by
  simp [next,enum,rotate,Equiv.sigmaCongrRight_apply,finRotate_apply]

/-- The routed edges of the batch together with the two-link packets in that
batch form the edge set of one ordinary simple cycle. -/
theorem cycle (G : SimpleGraph V) (hs : ∀ e ∈ S, G.Adj e.1 e.2) {j : Fin P.k}
    (hj : (P.group j).Nonempty) (r : ∀ i : P.Site, G.Walk (P.src i) (P.dst i))
    (hr : ∀ i, (r i).IsPath)
    (hrd : ∀ i k, P.batch i = P.batch k → i ≠ k → (r i).support.Disjoint (r k).support)
    (hmask : ∀ i k, P.batch i = P.batch k → (P.packet i).x ∉ (r k).support) :
    ∃ v, ∃ g : G.Walk v v, g.IsCycle ∧ ∀ e,
      e ∈ g.edges ↔ ∃ i : P.Site, P.batch i = j ∧
        (e = s((P.packet i).a,(P.packet i).x) ∨ e = s((P.packet i).b,(P.packet i).x) ∨ e ∈ (r i).edges) := by
  classical
  let n := (P.group j).card
  have hn : 0<n := Finset.card_pos.mpr hj
  letI : NeZero n := NeZero.of_pos hn
  let f : Fin n → P.Site := P.enum j
  let cen i := (P.packet (f i)).x
  have hc : Function.Injective cen := fun i l he ↦ P.enum_inj j (P.inj_x rfl he)
  have h₁ (i : Fin n) : G.Adj (cen i) (P.src (f i)) := (hs _ (P.mem_edge_right _)).symm
  have hnxt (i : Fin n) : P.next (f i) = f (i+1) := P.next_enum i
  have h₂ (i : Fin n) : G.Adj (P.dst (f i)) (cen (i+1)) := by
    change G.Adj (P.packet (P.next (f i))).a (P.packet (f (i+1))).x
    rw [hnxt]
    exact hs _ (P.mem_edge_left _)
  have hlen : 3 ≤ 2*n + ∑ i : Fin n, (r (f i)).length := by
    have hpos : 0 < (r (f 0)).length := by
      by_contra! hh
      have he : (r (f 0)).Nil := Walk.length_eq_zero_iff.mp (by omega)
      exact P.src_ne_dst _ he.eq
    have hb := Finset.single_le_sum (f := fun i : Fin n ↦ (r (f i)).length) (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin n))
    omega
  obtain ⟨g,hg,hmem⟩ := EGSplice.splice (G := G) cen (P.src ∘ f) (P.dst ∘ f) h₁ h₂
    (fun i ↦ r (f i)) (fun i ↦ hr _) (fun _ _ hij ↦ hrd _ _ rfl ((P.enum_inj j).ne hij))
    (fun _ _ ↦ hmask _ _ rfl) hc hlen
  refine ⟨_,g,hg,fun e ↦ ?_⟩
  rw [hmem]
  constructor
  · rintro ⟨i,ha|hb|he⟩
    · exact ⟨f i,rfl,.inr <| .inl <| ha.trans (Sym2.eq_swap)⟩
    · exact ⟨f i,rfl,.inr <| .inr hb⟩
    · refine ⟨f (i+1),rfl,.inl ?_⟩
      simpa only [Function.comp_apply,dst,hnxt,cen] using he
  · rintro ⟨p,hp,hp'⟩
    obtain ⟨i,rfl⟩ := P.enum_surj p hp
    change _ ∨ _ ∨ _ at hp'
    rcases hp' with he|he|he
    · obtain ⟨i',hrot⟩ := (finRotate n).surjective i
      rw [finRotate_apply] at hrot
      refine ⟨i',.inr <| .inr ?_⟩
      simpa only [Function.comp_apply,dst,hnxt,hrot,cen] using he
    · exact ⟨i,.inl (he.trans Sym2.eq_swap)⟩
    · exact ⟨i,.inr <| .inl he⟩

end Plan
end EGWithin

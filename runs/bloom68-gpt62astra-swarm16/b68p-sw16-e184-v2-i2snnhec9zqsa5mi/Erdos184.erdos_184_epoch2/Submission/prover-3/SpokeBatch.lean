import FormalConjecturesUtil

/-! Pairing and batching the links between a router block and outside vertices. -/
namespace EGSpokes
open scoped Classical
universe u v

/-- A two-link path `a--x--b`, with ends in a block of type `A` and center outside. -/
@[ext] structure Spoke (A : Type u) (B : Type v) where
  a : A
  x : B
  b : A
  deriving DecidableEq

variable {A : Type u} {B : Type v}

noncomputable def Spoke.edges (p : Spoke A B) : Finset (A × B) := {(p.a,p.x),(p.b,p.x)}
noncomputable def Spoke.ends (p : Spoke A B) : Finset A := {p.a,p.b}

@[simp] lemma Spoke.mk_mem_edges {p : Spoke A B} {a : A} {x : B} :
    (a,x) ∈ p.edges ↔ (a = p.a ∨ a = p.b) ∧ x = p.x := by simp [Spoke.edges]; tauto

/-- The supplied links are partitioned into two-link packets, with at most one
unpaired link incident with each outside vertex. -/
structure Pairing (S : Finset (A × B)) where
  packets : Finset (Spoke A B)
  proper : ∀ p ∈ packets, p.a ≠ p.b
  sub : ∀ p ∈ packets, p.edges ⊆ S
  disjoint : (packets : Set (Spoke A B)).PairwiseDisjoint Spoke.edges
  sparse : ∀ {a b x}, (a,x) ∈ S \ packets.biUnion Spoke.edges →
    (b,x) ∈ S \ packets.biUnion Spoke.edges → a = b

noncomputable def Pairing.rem {S : Finset (A × B)} (Q : Pairing S) : Finset (A × B) :=
  S \ Q.packets.biUnion Spoke.edges

lemma Pairing.unique_of_edge {S : Finset (A × B)} (Q : Pairing S) {p q : Spoke A B}
    (hp : p ∈ Q.packets) (hq : q ∈ Q.packets) {e : A × B} (he : e ∈ p.edges)
    (hf : e ∈ q.edges) : p = q := by
  by_contra h
  exact Finset.disjoint_left.mp (Q.disjoint hp hq h) he hf

lemma exists_pairing (S : Finset (A × B)) : Nonempty (Pairing S) := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases ex : ∃ a b x, (a,x) ∈ S ∧ (b,x) ∈ S ∧ a ≠ b
  · obtain ⟨a,b,x,ha,hb,hab⟩ := ex
    let p : Spoke A B := ⟨a,x,b⟩
    let T := S \ p.edges
    have hsub : p.edges ⊆ S := by
      intro e he
      simp [p, Spoke.edges] at he
      rcases he with rfl | rfl <;> assumption
    have hT : T ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro ht
      have : (a,x) ∉ T := by simp [T,p]
      exact this (ht ▸ ha)
    obtain ⟨Q⟩ := ih T hT
    have hd (q) (hq : q ∈ Q.packets) : Disjoint p.edges q.edges := by
      refine Finset.disjoint_left.mpr (fun e he hq' ↦ ?_)
      exact (Finset.mem_sdiff.mp (Q.sub q hq hq')).2 he
    refine ⟨{ packets := insert p Q.packets
              proper := ?_
              sub := ?_
              disjoint := ?_
              sparse := ?_ }⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hab
      · exact Q.proper q hq
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hsub
      · exact (Q.sub q hq).trans Finset.sdiff_subset
    · intro q hq r hr hqr
      rcases Finset.mem_insert.mp hq with rfl | hq <;> rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (hqr rfl).elim
      · exact hd _ hr
      · exact (hd _ hq).symm
      · exact Q.disjoint hq hr hqr
    · have heq : S \ (insert p Q.packets).biUnion Spoke.edges = T \ Q.packets.biUnion Spoke.edges := by
        ext z; simp [T, and_assoc]
      intro a b x ha hb; rw [heq] at ha hb; exact Q.sparse ha hb
  · refine ⟨{ packets := ∅
              proper := by simp
              sub := by simp
              disjoint := by simp
              sparse := ?_ }⟩
    intro a b x ha hb
    simp at ha hb
    exact Classical.byContradiction (fun hn ↦ ex ⟨a,b,x,ha,hb,hn⟩)

/-- Source degree in the bipartite link relation. -/
noncomputable def rowDegree (S : Finset (A × B)) (a : A) : ℕ :=
  (S.filter (fun z ↦ z.1 = a)).card

lemma Spoke.mem_edges_iff {a : A} {x : B} {p : Spoke A B} :
    (a,x) ∈ p.edges ↔ a ∈ p.ends ∧ x = p.x := by simp [Spoke.ends]

namespace Pairing
variable {S : Finset (A × B)} (Q : Pairing S)

lemma row_bound (a : A) : (Q.packets.filter (a ∈ ·.ends)).card ≤ rowDegree S a := by
  classical
  apply Finset.card_le_card_of_injOn (fun p : Spoke A B ↦ (a,p.x))
  · intro p hp
    obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Q.sub p hp (Spoke.mem_edges_iff.mpr ⟨hr,rfl⟩), rfl⟩
  · intro p hp q hq he
    obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hs⟩ := Finset.mem_filter.mp hq
    apply Q.unique_of_edge hp hq (e := (a,p.x))
    · exact Spoke.mem_edges_iff.mpr ⟨hr,rfl⟩
    · exact Spoke.mem_edges_iff.mpr ⟨hs, congrArg Prod.snd he⟩

lemma center_bound [Fintype A] (x : B) :
    (Q.packets.filter (·.x = x)).card ≤ Fintype.card A := by
  classical
  change _ ≤ (Finset.univ : Finset A).card
  apply Finset.card_le_card_of_injOn Spoke.a (fun _ _ ↦ Finset.mem_univ _)
  intro p hp q hq he
  obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq,hy⟩ := Finset.mem_filter.mp hq
  exact Q.unique_of_edge hp hq (e := (p.a,x)) (by simp [hx]) (by simp [he,hy])

lemma card_packets_le : Q.packets.card ≤ S.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun p : Spoke A B ↦ (p.a,p.x))
  · intro p hp; exact Q.sub p hp (by simp)
  · intro p hp q hq he
    exact Q.unique_of_edge hp hq (e := (p.a,p.x)) (by simp) (by dsimp at he; rw [he]; simp)

end Pairing

lemma card_le_of_row_degree [Fintype A] (S : Finset (A × B)) {D : ℕ}
    (hD : ∀ a, rowDegree S a ≤ D) : S.card ≤ Fintype.card A * D := by
  classical
  calc S.card = ∑ a, rowDegree S a := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)
       _ ≤ ∑ _a : A, D := Finset.sum_le_sum (fun a _ ↦ hD a)
       _ = _ := by simp

/-- Conflict between two paths: a common outside center or a common block anchor. -/
def Clash (p q : Spoke A B) : Prop := p.x = q.x ∨ ¬Disjoint p.ends q.ends

lemma Clash.symm {p q : Spoke A B} (h : Clash p q) : Clash q p := by
  rcases h with h|h
  · exact .inl h.symm
  · exact .inr (fun hh ↦ h hh.symm)

lemma Pairing.clash_bound [Fintype A] {S : Finset (A × B)} (Q : Pairing S)
    {D : ℕ} (hd : ∀ a, rowDegree S a ≤ D) (p : Spoke A B) :
    (Q.packets.filter (Clash p)).card ≤ Fintype.card A + 2*D := by
  classical
  let c := Q.packets.filter (·.x = p.x)
  let a := Q.packets.filter (p.a ∈ ·.ends)
  let b := Q.packets.filter (p.b ∈ ·.ends)
  have hsub : Q.packets.filter (Clash p) ⊆ c ∪ (a ∪ b) := by
    intro q hq
    obtain ⟨hq,h⟩ := Finset.mem_filter.mp hq
    rcases h with hx | he
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq,hx.symm⟩)
    · obtain ⟨v,hv,hw⟩ := Finset.not_disjoint_iff.mp he
      rcases Finset.mem_insert.mp hv with rfl | ht
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq,hw⟩))
      · have h := Finset.mem_singleton.mp ht
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,h ▸ hw⟩))
  have hc := Q.center_bound p.x
  have ha := (Q.row_bound p.a).trans (hd p.a)
  have hb := (Q.row_bound p.b).trans (hd p.b)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le c (a ∪ b)
  have h3 := Finset.card_union_le a b
  dsimp only [c,a,b] at h1 h2 h3
  omega

/-- Greedy bounded-capacity coloring. Items see at most `d` conflicting items,
and even a full assortment can fill at most `l` bins. -/
lemma cap_color {ι : Type*} (items : Finset ι) (R : ι → ι → Prop)
    (symmR : ∀ x y, R x y → R y x) {d l cap : ℕ} (hcap : 0 < cap)
    (hdeg : ∀ p ∈ items, (items.filter (R p)).card ≤ d)
    (hsize : items.card ≤ l * cap) :
    ∃ col : ι → Fin (d+l+1),
      (∀ p ∈ items, ∀ q ∈ items, col p = col q → R p q → p = q) ∧
      ∀ j, (items.filter (fun p ↦ col p = j)).card ≤ cap := by
  classical
  suffices hh : ∀ s ⊆ items, ∃ col : ι → Fin (d+l+1),
      (∀ p ∈ s, ∀ q ∈ s, col p = col q → R p q → p = q) ∧
      ∀ j, (s.filter (fun p ↦ col p = j)).card ≤ cap by
    exact hh items (fun _ h ↦ h)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨fun _ ↦ 0, by simp, by simp⟩
  | @insert p s hp ih =>
    intro hsub
    have hs : s ⊆ items := (Finset.subset_insert _ _).trans hsub
    have hpi := hsub (Finset.mem_insert_self p s)
    obtain ⟨col, proper, sizes⟩ := ih hs
    let U := (s.filter (R p)).image col
    let B := (Finset.univ : Finset (Fin (d+l+1))).filter (fun j ↦ cap ≤ (s.filter (fun z ↦ col z = j)).card)
    have hU : U.card ≤ d := by
      apply Finset.card_image_le.trans
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (hdeg p hpi)
    have hB : B.card ≤ l := by
      have hh : B.card * cap ≤ s.card := calc
        _ = ∑ _j ∈ B, cap := by simp
        _ ≤ ∑ j ∈ B, (s.filter (fun x ↦ col x = j)).card :=
          Finset.sum_le_sum (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ j, (s.filter (fun x ↦ col x = j)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
        _ = s.card := (Finset.card_eq_sum_card_fiberwise (f := col) (fun _ _ ↦ Finset.mem_univ _)).symm
      exact Nat.le_of_mul_le_mul_right (hh.trans ((Finset.card_le_card hs).trans hsize)) hcap
    have hlt : (U ∪ B).card < (Finset.univ : Finset (Fin (d+l+1))).card := by
      have := Finset.card_union_le U B
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hfree : ∀ q ∈ s, R p q → col q ≠ j := by
      intro q hq hr he
      apply hj
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      exact ⟨q,Finset.mem_filter.mpr ⟨hq,hr⟩,he⟩
    have hfree2 : (s.filter (fun x ↦ col x = j)).card < cap := by
      by_contra! hh
      exact hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    let col' := Function.update col p j
    have cp : col' p = j := Function.update_self ..
    have cq {q : ι} (hq : q ∈ s) : col' q = col q := by
      apply Function.update_of_ne (a := q) (a' := p); rintro rfl; exact hp hq
    refine ⟨col', ?_, ?_⟩
    · intro x hx y hy he hr
      rcases Finset.mem_insert.mp hx with hx' | hxs
      · subst x
        rcases Finset.mem_insert.mp hy with hy' | hys
        · exact hy'.symm
        · exact False.elim ((hfree _ hys hr) ((cq hys).symm.trans (he.symm.trans cp)))
      · rcases Finset.mem_insert.mp hy with hy' | hys
        · subst y
          exact False.elim ((hfree _ hxs (symmR _ _ hr)) ((cq hxs).symm.trans (he.trans cp)))
        · exact proper _ hxs _ hys ((cq hxs).symm.trans (he.trans (cq hys))) hr
    · intro i
      have hfilter : s.filter (fun x ↦ col' x = i) = s.filter (fun x ↦ col x = i) :=
        Finset.filter_congr (fun _ h ↦ by rw [cq h])
      by_cases hi : j = i
      · subst i
        rw [Finset.filter_insert, if_pos cp,hfilter,Finset.card_insert_of_notMem]
        · omega
        · exact fun hh ↦ hp (Finset.mem_filter.mp hh).1
      · rw [Finset.filter_insert, if_neg (by simpa [cp] using hi),hfilter]
        exact sizes i

/-- At most `2 * |A| + 2 * D + 1` bounded batches suffice for the paired
links, assuming each anchor supplies at most `D` links and a batch can handle
`cap ≥ D` paths. -/
theorem Pairing.exists_batch [Fintype A] {S : Finset (A × B)} (Q : Pairing S)
    {D cap : ℕ} (hpos : 0 < cap) (hle : D ≤ cap) (hd : ∀ a, rowDegree S a ≤ D) :
    ∃ col : Spoke A B → Fin (Fintype.card A + 2*D + Fintype.card A + 1),
      (∀ p ∈ Q.packets, ∀ q ∈ Q.packets, col p = col q → Clash p q → p = q) ∧
      ∀ j, (Q.packets.filter (fun p ↦ col p = j)).card ≤ cap :=
  cap_color _ Clash (fun _ _ ↦ Clash.symm) hpos (fun p _ ↦ Q.clash_bound hd p)
    (Q.card_packets_le.trans ((card_le_of_row_degree S hd).trans (Nat.mul_le_mul_left _ hle)))

end EGSpokes

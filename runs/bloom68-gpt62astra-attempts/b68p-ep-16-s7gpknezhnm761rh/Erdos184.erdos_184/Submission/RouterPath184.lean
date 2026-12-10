import Submission.RouterLayers184

/-! # One connection with an assigned passive palette

Pick a common palette vertex and descend twice. The auxiliary graph omits
used edges and **every** edge not incident to a permitted internal vertex.
Loop erasure is in this same graph. Thus, in particular, a connection never
needs a port-port edge, even if the original graph contains one.
-/

namespace EG184.Router

universe u
variable {V : Type u}
set_option exponentiation.threshold 2048

/-- The palette can vary from request to request, even within one cluster. -/
structure Request (V : Type u) where
  src : V
  dst : V
  palette : Finset V

open Classical in
/-- Deterministic input from a palette labeling. Only the tests in the finite
index set `L.tests` have to be checked, in addition to the cluster itself. -/
structure PaletteDense {E : Finset (Sym2 V)} {C : Finset V} {t : ℕ} (L : Layers E C t)
    (Y : Finset V) : Prop where
  own : t^980 ≤ (C ∩ Y).card
  lists : ∀ p ∈ L.tests, t^980 ≤ (L.pred p.1 p.2 ∩ Y).card

open Classical in
/-- Hypotheses on a request: both endpoints are passive vertices in the
cluster; only the portion of its palette in that cluster need be passive. -/
structure Admissible {E : Finset (Sym2 V)} {C : Finset V} {t : ℕ} (L : Layers E C t)
    (passive : Finset V) (q : Request V) : Prop where
  src : q.src ∈ C ∩ passive
  dst : q.dst ∈ C ∩ passive
  palette_passive : C ∩ q.palette ⊆ passive
  dense : PaletteDense L q.palette

open Classical in
/-- An oriented vertex list serving one request. `palette_edge` is stronger
than passivity: every edge touches an eligible **non-endpoint**. -/
structure Routed (E : Finset (Sym2 V)) (C passive Z : Finset V) (t : ℕ)
    (q : Request V) (p : List V) : Prop where
  src : p.head? = some q.src
  dst : p.getLast? = some q.dst
  simple : p.Nodup
  steps : (lineEdges p).length ≤ t^15
  coincident : q.src = q.dst → p = [q.src]
  vertices : ∀ v ∈ p, v ∈ C ∩ passive
  internal : ∀ v ∈ p, v ≠ q.src → v ≠ q.dst → v ∈ q.palette \ Z
  edges : edgeListSet p ⊆ E
  on_passive : On (edgeListSet p) (C ∩ passive)
  palette_edge : ∀ a b, s(a,b) ∈ edgeListSet p →
    (a ∈ q.palette \ Z ∧ a ≠ q.src ∧ a ≠ q.dst) ∨ (b ∈ q.palette \ Z ∧ b ≠ q.src ∧ b ≠ q.dst)

private def available (E F : Finset (Sym2 V)) (A : Finset V) : SimpleGraph V where
  Adj x y := s(x,y) ∈ E ∧ s(x,y) ∉ F ∧ (x ∈ A ∨ y ∈ A) ∧ x ≠ y
  symm := ⟨fun x y h => by rw [Sym2.eq_swap]; exact ⟨h.1,h.2.1,h.2.2.1.symm,h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.2 rfl⟩

private theorem pick {T B : Finset V} (h : B.card < T.card) : ∃ v ∈ T, v ∉ B :=
  Finset.not_subset.mp fun hs => h.not_ge (Finset.card_le_card hs)

/-- Route in the presence of arbitrary previously used edges `F` of bounded
cluster degree, avoiding both fixed exceptions `Z` and temporary exclusions
`S` *internally*. Endpoints may themselves be excluded. -/
theorem route_one {E : Finset (Sym2 V)} {C passive Z : Finset V} {t : ℕ} (L : Layers E C t)
    (ht : 8 ≤ t) (hZ : Z.card ≤ t^450) {q : Request V} (ok : Admissible L passive q)
    (F : Finset (Sym2 V)) (deg : ∀ z ∈ C, (nb F C z).card ≤ t^975)
    (S : Finset V) (hS : S.card ≤ t^52) : ∃ p, Routed E C passive Z t q p ∧
      Disjoint (edgeListSet p) F ∧ ∀ v ∈ p, v ≠ q.src → v ≠ q.dst → v ∉ S := by
  classical
  let a := q.src
  let b := q.dst
  have ha : a ∈ C := (Finset.mem_inter.mp ok.src).1
  have hb : b ∈ C := (Finset.mem_inter.mp ok.dst).1
  by_cases hab : a = b
  · refine ⟨[a], ⟨rfl, congrArg some hab, by simp, by simp [lineEdges],
      fun _ => rfl, by simpa using ok.src, by simp [a], by simp [edgeListSet,lineEdges], ?_, ?_⟩,
      by simp [edgeListSet,lineEdges], by simp [a]⟩
    · simp [On, edgeListSet, lineEdges]
    · simp [edgeListSet,lineEdges]
  let D := insert a (insert b (Z ∪ S ∪ nb F C a ∪ nb F C b))
  let A := (C ∩ q.palette) \ D
  let G := available E F A
  have memD (v : V) : v ∈ D ↔ v = a ∨ v = b ∨ v ∈ Z ∨ v ∈ S ∨ v ∈ nb F C a ∨ v ∈ nb F C b := by
    simp [D]
  have sub : A ⊆ C := Finset.sdiff_subset.trans Finset.inter_subset_left
  have safe {v : V} (h : v ∈ A) : v ∈ q.palette \ Z ∧ v ≠ a ∧ v ≠ b := by
    obtain ⟨hCY,hD⟩ := Finset.mem_sdiff.mp h
    rw [memD] at hD
    exact ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hCY).2, fun hz => hD (by tauto)⟩,
      fun he => hD (Or.inl he), fun he => hD (Or.inr (Or.inl he))⟩
  have h1 : 1 ≤ t := by omega
  have hD : D.card ≤ 5*t^975 := by
    have d₁ := Finset.card_union_le Z S
    have d₂ := Finset.card_union_le (Z ∪ S) (nb F C a)
    have d₃ := Finset.card_union_le (Z ∪ S ∪ nb F C a) (nb F C b)
    have d₄ := Finset.card_insert_le b (Z ∪ S ∪ nb F C a ∪ nb F C b)
    have d₅ := Finset.card_insert_le a (insert b (Z ∪ S ∪ nb F C a ∪ nb F C b))
    have hZ' := hZ.trans (Nat.pow_le_pow_right h1 (by decide : 450 ≤ 975))
    have hS' := hS.trans (Nat.pow_le_pow_right h1 (by decide : 52 ≤ 975))
    have two := scale_le h1 (by omega : 2 ≤ t) (by decide : 0+1 ≤ 975)
    simp only [pow_zero, Nat.mul_one] at two
    have := deg a ha
    have := deg b hb
    dsimp only [D]; omega
  have budget := scale_lt (by omega : 6 < t) (by decide : 975+1 ≤ 980)
  obtain ⟨w, hwY, hwD⟩ := pick (T := C ∩ q.palette) (B := D) (by have := ok.dense.own; omega)
  have hw : w ∈ A := Finset.mem_sdiff.mpr ⟨hwY, hwD⟩
  have arms (r : V) (hr : r = a ∨ r = b) : ∃ p : G.Walk w r, p.length ≤ t^10 ∧
      ∀ v ∈ p.support, v = r ∨ v ∈ A := by
    have hrC : r ∈ C := hr.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    have base : ∀ z ∈ A, z ≠ r → L.rank r z = 0 → G.Adj z r := by
      intro z hz hne hzero
      have hnot := mt (memD z).mpr (Finset.mem_sdiff.mp hz).2
      refine ⟨(L.base r hrC z (sub hz) hzero).resolve_left hne, ?_, Or.inl hz, hne⟩
      intro he
      have hzN : z ∈ nb F C r := Finset.mem_filter.mpr ⟨sub hz, Sym2.eq_swap ▸ he⟩
      rcases hr with rfl | rfl <;> exact hnot (by tauto)
    have step : ∀ z ∈ A, 0 < L.rank r z → ∃ y ∈ L.pred r z, y ∈ A ∧ G.Adj z y := by
      intro z hz hpos
      have hpre := ok.dense.lists (r,z) (L.mem_tests.mpr ⟨hrC,sub hz,hpos⟩)
      have hcost := Finset.card_union_le D (nb F C z)
      have hdeg := deg z (sub hz)
      obtain ⟨v,hv,hout⟩ := pick (T := L.pred r z ∩ q.palette) (B := D ∪ nb F C z) (by
        change t^980 ≤ (L.pred r z ∩ q.palette).card at hpre
        omega)
      obtain ⟨hp,hy⟩ := Finset.mem_inter.mp hv
      obtain ⟨hvC,he,hlt⟩ := L.down r hrC z (sub hz) v hp
      have hvA : v ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvC,hy⟩,
        fun h => hout (Finset.mem_union_left _ h)⟩
      exact ⟨v,hp,hvA,he,fun h => hout (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvC,h⟩)),
        Or.inl hz,fun h => (h ▸ hlt).false⟩
    obtain ⟨p,_,hl,_,hv⟩ := L.descend G hrC A sub base step w hw
    exact ⟨p, hl.trans (L.height r hrC w (sub hw)), fun v h => (hv v h).imp_right And.left⟩
  obtain ⟨p,hp,vp⟩ := arms a (Or.inl rfl)
  obtain ⟨q',hq,vq⟩ := arms b (Or.inr rfl)
  let walk := p.reverse.append q'
  let path := walk.bypass
  have loc {v : V} (hv : v ∈ path.support) : v = a ∨ v = b ∨ v ∈ A := by
    have hm := walk.support_bypass_subset_support hv
    rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp hm with h | h
    · simp only [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
      exact (vp v h).imp_right Or.inr
    · exact Or.inr (vq v h)
  have inside {v : V} (hv : v ∈ path.support) : v ∈ C ∩ passive := by
    rcases loc hv with rfl | rfl | h
    · exact ok.src
    · exact ok.dst
    · exact Finset.mem_inter.mpr ⟨sub h, ok.palette_passive (Finset.mem_sdiff.mp h).1⟩
  have edge {x y : V} (he : s(x,y) ∈ edgeListSet path.support) : G.Adj x y :=
    path.adj_of_mem_edges (by simpa [edgeListSet, lineEdges_support] using he)
  refine ⟨path.support, ⟨?_, ?_, walk.bypass_isPath.support_nodup, ?_, fun h => (hab h).elim,
    fun _ h => inside h, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [List.head?_eq_some_head path.support_ne_nil, a]
  · simp [List.getLast?_eq_some_getLast path.support_ne_nil, b]
  · rw [lineEdges_support, SimpleGraph.Walk.length_edges]
    apply walk.length_bypass_le_length.trans
    simp only [walk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    have := scale_le h1 (by omega : 2 ≤ t) (by decide : 10+1 ≤ 15)
    omega
  · intro v hv h₁ h₂
    exact (safe (((loc hv).resolve_left h₁).resolve_left h₂)).1
  · intro e he
    obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
    exact (edge he).1
  · intro x y he
    have hmem : s(x,y) ∈ path.edges := by simpa [edgeListSet, lineEdges_support] using he
    exact ⟨inside (path.fst_mem_support_of_mem_edges hmem), inside (path.snd_mem_support_of_mem_edges hmem),
      (edge he).ne⟩
  · intro x y he
    exact (edge he).2.2.1.imp safe safe
  · apply Finset.disjoint_left.mpr
    intro e he
    obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
    exact (edge he).2.1
  · intro v hv h₁ h₂ hS'
    have hvA := ((loc hv).resolve_left h₁).resolve_left h₂
    exact (Finset.mem_sdiff.mp hvA).2 ((memD _).mpr (by tauto))

end EG184.Router

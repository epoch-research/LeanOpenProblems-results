import Submission.ESSmallModel
import Mathlib.Data.Finset.Card

/-! # Common-endpoint chains in a rank-three signotope

Two chains of opposite signs with the same extreme labels fit together along
that chord. Conversely, the chord between the extremes of any good set splits
it into two such chains. In particular the finite obstruction can be stated
in terms of chain lengths, without a search through convexity certificates.
-/

namespace ES107Small

variable {N : ℕ} {s : Table N} {a z : Fin N} {S U V : Finset (Fin N)}

/-- A chain of one sign, with prescribed least and greatest label. -/
structure EndChain (s : Table N) (b : Bool) (a z : Fin N) (S : Finset (Fin N)) : Prop where
  first : a ∈ S
  last : z ∈ S
  bounds : ∀ i ∈ S, a ≤ i ∧ i ≤ z
  homogeneous : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → s i j k = b

private theorem packet_split {p q r t : Bool} (h : Packet p q r t) (hne : q ≠ r) :
    p = q ∧ r = t := h.resolve_right fun x => hne x.2

/-- In a good set, the triple sign is determined by the label in the middle. -/
theorem GoodOn.middle (good : GoodOn s S) (ha : a ∈ S) (hz : z ∈ S)
    {i j k : Fin N} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hai : a ≤ i) (hij : i < j) (hjk : j < k) (hkz : k ≤ z) : s i j k = s a j z := by
  calc s i j k = s i j z := by
         rcases hkz.eq_or_lt with rfl | h
         · rfl
         · exact (good i hi j hj k hk z hz hij hjk h).1
       _ = s a j z := by
         rcases hai.eq_or_lt with rfl | h
         · rfl
         · exact (good a ha i hi j hj z hz h hij (hjk.trans_le hkz)).2.symm

/-- Filter a good set by the side of its extreme chord, keeping the extremes. -/
theorem GoodOn.endChain (good : GoodOn s S) (ha : a ∈ S) (hz : z ∈ S)
    (bounds : ∀ i ∈ S, a ≤ i ∧ i ≤ z) (b : Bool) :
    EndChain s b a z (S.filter (fun i => i = a ∨ i = z ∨ s a i z = b)) := by
  refine ⟨Finset.mem_filter.mpr ⟨ha, Or.inl rfl⟩, Finset.mem_filter.mpr ⟨hz, Or.inr (Or.inl rfl)⟩,
    fun i hi => bounds i (Finset.mem_filter.mp hi).1, ?_⟩
  intro i hi j hj k hk hij hjk
  obtain ⟨hi,_⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hside⟩ := Finset.mem_filter.mp hj
  obtain ⟨hk,_⟩ := Finset.mem_filter.mp hk
  exact (good.middle ha hz hi hj hk (bounds i hi).1 hij hjk (bounds k hk).2).trans
    ((hside.resolve_left ((bounds i hi).1.trans_lt hij).ne').resolve_left (hjk.trans_le (bounds k hk).2).ne)

section Glue
variable (hs : Signotope s) (cup : EndChain s true a z U) (cap : EndChain s false a z V)

include cup cap in
private theorem side_mem {x : Fin N} (hx : x ∈ U ∪ V) (hax : a < x) (hxz : x < z) :
    (x ∈ U ↔ s a x z = true) ∧ (x ∈ V ↔ s a x z = false) := by
  have l (h : x ∈ U) := cup.homogeneous a cup.first x h z cup.last hax hxz
  have r (h : x ∈ V) := cap.homogeneous a cap.first x h z cap.last hax hxz
  rcases Finset.mem_union.mp hx with h|h
  · simp_all
  · simp_all

include hs cup cap in
private theorem side_pair {x y : Fin N} (hx : x ∈ U ∪ V) (hy : y ∈ U ∪ V)
    (hax : a < x) (hxy : x < y) (hyz : y < z) :
    s a x y = s a x z ∧ s x y z = s a y z := by
  by_cases h : s a x z = s a y z
  · have mx := side_mem cup cap hx hax (hxy.trans hyz)
    have my := side_mem cup cap hy (hax.trans hxy) hyz
    cases h' : s a y z with
    | true =>
      have hx' := mx.1.mpr (h.trans h'); have hy' := my.1.mpr h'
      exact ⟨(cup.homogeneous _ cup.first _ hx' _ hy' hax hxy).trans (h.trans h').symm,
        cup.homogeneous _ hx' _ hy' _ cup.last hxy hyz⟩
    | false =>
      have hx' := mx.2.mpr (h.trans h'); have hy' := my.2.mpr h'
      exact ⟨(cap.homogeneous _ cap.first _ hx' _ hy' hax hxy).trans (h.trans h').symm,
        cap.homogeneous _ hx' _ hy' _ cap.last hxy hyz⟩
  · have pr := packet_split (hs _ _ _ _ hax hxy hyz) h
    exact ⟨pr.1,pr.2.symm⟩

include hs cup cap in
private theorem side_triple {x y w : Fin N} (hx : x ∈ U ∪ V) (hy : y ∈ U ∪ V) (hw : w ∈ U ∪ V)
    (hxy : x < y) (hyw : y < w) : s x y w = s a y z := by
  have bounds {t : Fin N} (ht : t ∈ U ∪ V) : a ≤ t ∧ t ≤ z :=
    (Finset.mem_union.mp ht).elim (cup.bounds t) (cap.bounds t)
  rcases (bounds hx).1.eq_or_lt with rfl|hax
  · rcases (bounds hw).2.eq_or_lt with rfl|hwz
    · rfl
    · exact (side_pair hs cup cap hy hw hxy hyw hwz).1
  rcases (bounds hw).2.eq_or_lt with rfl|hwz
  · exact (side_pair hs cup cap hx hy hax hxy hyw).2
  have pxy := side_pair hs cup cap hx hy hax hxy (hyw.trans hwz)
  have pyw := side_pair hs cup cap hy hw (hax.trans hxy) hyw hwz
  have pxw := side_pair hs cup cap hx hw hax (hxy.trans hyw) hwz
  by_cases h : s a x z = s a y z
  · by_cases h' : s a y z = s a w z
    · have mx := side_mem cup cap hx hax (hxy.trans (hyw.trans hwz))
      have my := side_mem cup cap hy (hax.trans hxy) (hyw.trans hwz)
      have mw := side_mem cup cap hw ((hax.trans hxy).trans hyw) hwz
      cases e : s a y z with
      | true => exact (cup.homogeneous _ (mx.1.mpr (h.trans e)) _ (my.1.mpr e) _
          (mw.1.mpr (h'.symm.trans e)) hxy hyw)
      | false => exact (cap.homogeneous _ (mx.2.mpr (h.trans e)) _ (my.2.mpr e) _
          (mw.2.mpr (h'.symm.trans e)) hxy hyw)
    · have hp := packet_split (hs _ _ _ _ hxy hyw hwz) (by rwa [pxy.2,pxw.2])
      exact hp.1.trans pxy.2
  · have hp := packet_split (hs _ _ _ _ hax hxy hyw) (by rwa [pxw.1,pyw.1])
    exact hp.2.symm.trans pyw.1

include hs cup cap in
/-- The two boundary chains of opposite signs fit together to form a good set. -/
theorem EndChain.goodOn_union : GoodOn s (U ∪ V) := by
  intro i hi j hj k hk l hl hij hjk hkl
  exact ⟨(side_triple hs cup cap hi hj hk hij hjk).trans
      (side_triple hs cup cap hi hj hl hij (hjk.trans hkl)).symm,
    (side_triple hs cup cap hi hk hl (hij.trans hjk) hkl).trans
      (side_triple hs cup cap hj hk hl hjk hkl).symm⟩

include cup cap in
/-- Only the prescribed endpoints are counted in both chains. -/
theorem EndChain.inter_eq : U ∩ V = {a,z} := by
  ext i
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ⟨hu,hv⟩
    by_contra! bad
    have hx := cup.bounds i hu
    have h1 := cup.homogeneous _ cup.first _ hu _ cup.last (lt_of_le_of_ne hx.1 bad.1.symm) (lt_of_le_of_ne hx.2 bad.2)
    have h2 := cap.homogeneous _ cap.first _ hv _ cap.last (lt_of_le_of_ne hx.1 bad.1.symm) (lt_of_le_of_ne hx.2 bad.2)
    simp_all
  · rintro (rfl | rfl)
    · exact ⟨cup.first,cap.first⟩
    · exact ⟨cup.last,cap.last⟩

end Glue

/-- Two endpoint chains whose combined polygon has at least `n` vertices. -/
def LongPair (s : Table N) (n : ℕ) : Prop :=
  ∃ a z : Fin N, a < z ∧ ∃ U V, EndChain s true a z U ∧ EndChain s false a z V ∧
    n+2 ≤ U.card + V.card

/-- Exact common-endpoint length test. Lengths count vertices, so adding the
two lengths counts two endpoints twice. -/
theorem good_iff_longPair {n : ℕ} (hn : 2 ≤ n) (hs : Signotope s) :
    (∃ S : Finset (Fin N), S.card = n ∧ GoodOn s S) ↔ LongPair s n := by
  classical
  constructor
  · intro h
    obtain ⟨S,hcard,hS⟩ := h
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' hne; let z := S.max' hne
    have ha : a ∈ S := S.min'_mem _
    have hz : z ∈ S := S.max'_mem _
    have bounds (i) (hi : i ∈ S) : a ≤ i ∧ i ≤ z := ⟨S.min'_le i hi,S.le_max' i hi⟩
    have haz : a < z := by
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
      rcases lt_or_gt_of_ne hxy with hh|hh
      · exact ((bounds x hx).1.trans_lt hh).trans_le (bounds y hy).2
      · exact ((bounds y hy).1.trans_lt hh).trans_le (bounds x hx).2
    let C (b : Bool) := S.filter fun i => i = a ∨ i = z ∨ s a i z = b
    have c (b) : EndChain s b a z (C b) := hS.endChain ha hz bounds b
    have hu : C true ∪ C false = S := by
      ext x
      cases e : s a x z <;> simp [C,e] <;> tauto
    refine ⟨a,z,haz,C true,C false,c _,c _,?_⟩
    have cnt := Finset.card_union_add_card_inter (C true) (C false)
    rw [hu,(c true).inter_eq (c false), Finset.card_pair haz.ne,hcard] at cnt
    exact cnt.le
  · intro h
    obtain ⟨a,z,haz,U,V,cu,cv,hsize⟩ := h
    have hcnt := Finset.card_union_add_card_inter U V
    rw [cu.inter_eq cv, Finset.card_pair haz.ne] at hcnt
    obtain ⟨S,hsub,hcard⟩ := Finset.exists_subset_card_eq (s := U ∪ V) (show n ≤ _ by omega)
    exact ⟨S,hcard,fun i hi j hj k hk l hl => EndChain.goodOn_union hs cu cv i (hsub hi) j
      (hsub hj) k (hsub hk) l (hsub hl)⟩

theorem forcesPolygon_iff_lengths {n : ℕ} (hn : 2 ≤ n) :
    ForcesPolygon n N ↔ ∀ s : Table N, Signotope s → Rooted s → LongPair s n :=
  ⟨fun h s hs hr => (good_iff_longPair hn hs).mp (h s hs hr),
    fun h s hs hr => (good_iff_longPair hn hs).mpr (h s hs hr)⟩

end ES107Small

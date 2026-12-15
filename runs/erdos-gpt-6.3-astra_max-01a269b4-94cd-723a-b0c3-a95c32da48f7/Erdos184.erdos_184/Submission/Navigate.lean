import Submission.Waves
import Submission.Routes
import Submission.Sampling

/-!
## Connecting through a small set of vertices

Pick a set `H` that meets every sufficiently large set of possible
predecessors in a breadth first search in at least `4*L` vertices. The
sets to be hit are specified *before* we begin using edges. Later, even
when `F` is forbidden, we can still trace a path through `H` by avoiding
vertices incident with too many forbidden edges.
-/

namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {G F : ES V} {H U : Finset V} {k L s : ℕ}

/-- A reserve hitting all the large predecessor sets. -/
def Hits (G : ES V) (U H : Finset V) (s k L : ℕ) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ i ≤ k,
    s ≤ (nb G y ∩ wave G U s x i).card →
    4 * L ≤ ((nb G y ∩ wave G U s x i) ∩ H).card

lemma exists_hits (g : On G U) (k : ℕ) {q : ℕ} (hq : 2 ≤ q)
    (cnt : 4 * (U.card * U.card * (k+1)) * (4*L) ≤ 2^q)
    (hs : 4 * L * q^2 ≤ s) :
    ∃ H ⊆ U, H.card * q ≤ 4 * U.card ∧ Hits G U H s k L := by
  let sets (p : (V × V) × ℕ) := nb G p.1.2 ∩ wave G U s p.1.1 p.2
  let J := ((U ×ˢ U) ×ˢ range (k+1)).filter fun p => s ≤ (sets p).card
  have hc : 4 * J.card * (4 * L) ≤ 2 ^ q := by
    have h := card_le_card (show J ⊆ (U ×ˢ U) ×ˢ range (k+1) from filter_subset ..)
    rw [card_product,card_product,card_range] at h
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)).trans cnt
  obtain ⟨H,hU,sz,ok,_⟩ := sample U J sets (∅ : Finset ℕ) (fun _ => ∅)
    q (4*L) 0 hq hc (by simp) (fun p _ => inter_subset_left.trans (g.nb_sub _))
    (fun _ hp => hs.trans (mem_filter.mp hp).2) (by simp)
  refine ⟨_,hU,sz,?_⟩
  intro x hx y hy i hi h
  exact ok ((x,y),i) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_product.mpr ⟨hx,hy⟩, mem_range.mpr (by omega)⟩, h⟩)

lemma few_busy (F : ES V) (U : Finset V) (hL : 0 < L) (hf : 2 * F.card ≤ L * L) :
    (U.filter (fun z => L < deg F z)).card ≤ L := by
  let Z := U.filter (fun z => L < deg F z)
  refine Nat.le_of_mul_le_mul_right ?_ hL
  calc
    Z.card * L = ∑ _z ∈ Z, L := (sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ z ∈ Z, deg F z := sum_le_sum fun _ hz => (mem_filter.mp hz).2.le
    _ ≤ _ := (sum_deg_le ..).trans hf

lemma Hits.choose {x y : V} (hit : Hits G U H s k L) (g : On G U)
    (hL : 0 < L) (hf : 2 * F.card ≤ L * L)
    (hx : x ∈ U) (hy : y ∈ U) (dx : deg F x ≤ L) (dy : deg F y ≤ L)
    {i : ℕ} (hi : i ≤ k) (h : s ≤ (nb G y ∩ wave G U s x i).card) :
    ∃ z ∈ H, z ∈ wave G U s x i ∧ s(y,z) ∈ G ∧ s(y,z) ∉ F ∧ s(x,z) ∉ F ∧ deg F z ≤ L := by
  let Z := U.filter (fun z => L < deg F z)
  have hz : Z.card ≤ L := few_busy F U hL hf
  have hd : (Z ∪ nb F x ∪ nb F y).card < ((nb G y ∩ wave G U s x i) ∩ H).card := by
    have := card_union_le Z (nb F x)
    have := card_union_le (Z ∪ nb F x) (nb F y)
    have := hit x hx y hy i hi h
    unfold deg at dx dy
    omega
  obtain ⟨z,hz,no⟩ := exists_mem_notMem_of_card_lt_card hd
  obtain ⟨⟨e,w⟩,hH⟩ := by simpa only [mem_inter,mem_nb] using hz
  simp only [Z,mem_union,mem_nb,mem_filter,g.right e,true_and,not_or,not_lt] at no
  exact ⟨z,hH,w,e,no.2,no.1.2,no.1.1⟩

/-- The internal part of the route, built from the low-index waves outwards. -/
lemma Hits.link {x z : V} (hit : Hits G U H s k L) (g : On G U)
    (hL : 0 < L) (hf : 2 * F.card ≤ L * L) (hx : x ∈ U \ H) (dx : deg F x ≤ L)
    {i : ℕ} (hi : i ≤ k) (hz : z ∈ H) (hw : z ∈ wave G U s x i)
    (dz : deg F z ≤ L) (ex : s(x,z) ∉ F) :
    ∃ A P, Line x z A P ∧ A ⊆ insert x (H ∩ wave G U s x i) ∧
      P ⊆ touch G H \ F ∧ P.card ≤ i+1 := by
  obtain ⟨hx,xh⟩ := mem_sdiff.mp hx
  induction i generalizing z with
  | zero =>
    have e := mem_nb.mp (show z ∈ nb G x from hw)
    exact ⟨_,_,.one (g.ne e),insert_subset (mem_insert_self ..)
      (singleton_subset_iff.mpr (mem_insert_of_mem (mem_inter.mpr ⟨hz,hw⟩))),
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_touch.mpr ⟨e,.inr hz⟩,ex⟩),by simp⟩
  | succ i ih =>
    have hik : i ≤ k := by omega
    have sub : insert x (H ∩ wave G U s x i) ⊆ insert x (H ∩ wave G U s x (i+1)) :=
      insert_subset_insert x (inter_subset_inter Subset.rfl (wave_succ ..))
    by_cases h : z ∈ wave G U s x i
    · obtain ⟨A,P,p,t,s,c⟩ := ih hik hz h dz ex
      exact ⟨A,P,p,t.trans sub,s,by omega⟩
    have zhi := hw
    rw [wave,spread] at hw
    obtain ⟨zu,bs⟩ := mem_filter.mp ((mem_union.mp hw).resolve_left h)
    obtain ⟨v,hv,w,ev,ne,exv,dv⟩ := hit.choose g hL hf hx zu dx dz hik bs
    obtain ⟨A,P,p,t,ps,c⟩ := ih hik hv w dv exv
    have za : z ∉ A := by
      intro he
      rcases mem_insert.mp (t he) with rfl|he
      · exact xh hz
      · exact h (mem_inter.mp he).2
    have e : s(v,z) ∈ touch G H \ F :=
      mem_sdiff.mpr ⟨mem_touch.mpr ⟨flip ev, .inl hv⟩, fun e => ne (flip e)⟩
    exact ⟨_,_,p.snoc za,insert_subset (mem_insert_of_mem (mem_inter.mpr ⟨hz,zhi⟩)) (t.trans sub),
      insert_subset e ps,(card_insert_le ..).trans (by omega)⟩

lemma Hits.routes (hit : Hits G U H s k L) (g : On G U) (hL : 2 ≤ L)
    (hf : 2 * (U.card * (k+2)) ≤ L * L) (hd : ∀ x ∈ U, s ≤ deg G x)
    (full : ∀ x ∈ U, wave G U s x k = U) :
    Routes (U \ H) (touch G H) U.card (k+2) := by
  intro F hF x hx y hy ne dx dy
  have cap := (Nat.mul_le_mul_left 2 hF).trans hf
  have xu := (mem_sdiff.mp hx).1
  obtain ⟨yu,yn⟩ := mem_sdiff.mp hy
  have h : s ≤ (nb G y ∩ wave G U s x k).card := by
    rw [full x xu,inter_eq_left.mpr (g.nb_sub _)]
    exact hd y yu
  obtain ⟨v,hv,w,e,ey,ex,dv⟩ := hit.choose g (by omega) cap xu yu (dx.trans hL)
    (dy.trans hL) le_rfl h
  obtain ⟨A,P,p,t,sP,c⟩ := hit.link g (by omega) cap hx (dx.trans hL) le_rfl hv w dv ex
  have hu (a : V) (ha : a ∈ A) : a = x ∨ a ∈ H := (mem_insert.mp (t ha)).imp_right
    fun he => (mem_inter.mp he).1
  have ya : y ∉ A := fun h => (hu _ h).elim ne.symm yn
  have ev : s(v,y) ∈ touch G H \ F :=
    mem_sdiff.mpr ⟨mem_touch.mpr ⟨flip e,.inl hv⟩, fun e => ey (flip e)⟩
  refine ⟨_,_,p.snoc ya,insert_subset ev sP,?_,?_,(card_insert_le ..).trans (by omega)⟩
  · intro a ha h
    rcases mem_insert.mp ha with rfl|ha
    · exact .inr rfl
    · exact .inl ((hu _ ha).resolve_right (mem_sdiff.mp h).2)
  · have xv : x ≠ v := by intro eq; exact (mem_sdiff.mp hx).2 (eq ▸ hv)
    have hh := card_le_card (show ({x,v} : Finset V) ⊆ A from
      insert_subset p.first (singleton_subset_iff.mpr p.last))
    rw [card_pair xv] at hh
    rw [card_insert_of_notMem ya]; omega
end EG

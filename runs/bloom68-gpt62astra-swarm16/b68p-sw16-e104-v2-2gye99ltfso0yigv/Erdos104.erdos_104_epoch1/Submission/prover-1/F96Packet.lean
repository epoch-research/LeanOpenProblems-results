import Submission.F96Cleanup

/-! # Fixed-menu witnesses for packets of actual stars (f121 §I)

Throughout, `a` is the free row role, `b` is the menu/pin role, and `c` is hidden.
Restriction changes only the finite set of input marks. In particular packet `Cell`s
are absolute cells and the endpoint graph is literally the one in `F96Cleanup`.
-/

noncomputable section
open Finset Function
open Classical in
attribute [local instance] propDecidable

namespace Erdos104.F96Cleanup.Stars

variable {E : Type*} (D : Stars E) {H : Finset E}

def restrict (H : Finset E) : Stars E := {D with es := H}

theorem row_restrict_subset (hH : H ⊆ D.es) (z : ℂ) : (D.restrict H).row z ⊆ D.row z :=
  filter_subset_filter _ hH

variable {D}

theorem Certified.restrict (G : D.Certified) (hH : H ⊆ D.es) : (D.restrict H).Certified :=
  ⟨fun e he => G.genuine e (hH he), fun e he => G.distinct e (hH he),
   fun e he => G.centers e (hH he), G.actual_inj.mono hH⟩

theorem Loads.restrict {M : ℕ} (h : D.Loads M) (hH : H ⊆ D.es) : (D.restrict H).Loads M := by
  have b (f : E → ℂ) (z x : ℂ) : fiber ((D.restrict H).row z) f x ⊆ fiber (D.row z) f x :=
    filter_subset_filter _ (D.row_restrict_subset hH z)
  exact ⟨fun z x => (card_le_card (b D.a z x)).trans (h.ac z x),
    fun z x => (card_le_card (b D.b z x)).trans (h.bc z x),
    fun z x => (card_le_card (b D.q' z x)).trans (h.alternate z x)⟩

variable (D)

theorem goodTriples_restrict_subset (hH : H ⊆ D.es) :
    (D.restrict H).goodTriples ⊆ D.goodTriples := by
  intro u hu
  obtain ⟨hall,hg⟩ := (D.restrict H).mem_goodTriples.mp hu
  have h := (D.restrict H).mem_allTriples.mp hall
  exact D.mem_goodTriples.mpr ⟨D.mem_allTriples.mpr fun j => ⟨hH (h j).1,(h j).2⟩,hg⟩

theorem goodEdges_restrict_subset (hH : H ⊆ D.es) :
    (D.restrict H).goodEdges ⊆ D.goodEdges := image_subset_image (D.goodTriples_restrict_subset hH)

end Erdos104.F96Cleanup.Stars

namespace Erdos104.F96Packet

open F96Cleanup F96Cleanup.Stars

variable {E : Type*} (D : Stars E)

abbrev SiteTuple := Fin 3 → ℂ

def rowTuples : Finset SiteTuple := D.goodEdges.image Prod.fst

theorem slot_of_goodEdge {r p : SiteTuple} (h : (r,p) ∈ D.goodEdges) (j : Fin 3) :
    ∃ e ∈ D.es, D.a e = r j ∧ D.b e = p j := by
  obtain ⟨u,hu,he⟩ := mem_image.mp h
  exact ⟨u j, (D.mem_allTriples.mp (D.mem_goodTriples.mp hu).1 j).1,
    congrFun (congrArg Prod.fst he) j, congrFun (congrArg Prod.snd he) j⟩

theorem rowTuples_subset : rowTuples D ⊆ cube (D.es.image D.a) := by
  rintro r hr
  obtain ⟨⟨r,p⟩,h,rfl⟩ := mem_image.mp hr
  apply mem_cube.mpr
  intro j
  obtain ⟨e,he,ha,-⟩ := slot_of_goodEdge D h j
  exact mem_image.mpr ⟨e,he,ha⟩

theorem card_rowTuples_le : (rowTuples D).card ≤ (D.es.image D.a).card^3 := by
  simpa only [card_cube] using card_le_card (rowTuples_subset D)

def RichRow (s : ℕ) (W : Finset ℂ) : Prop :=
  ∃ r ∈ rowTuples D, ∃ P ⊆ cube W, P.card = s ∧ ∀ p ∈ P, (r,p) ∈ D.goodEdges

theorem richRow_of_moment {s : ℕ} {W : Finset ℂ} (hW : D.es.image D.b ⊆ W)
    (hm : (s-1)*(rowTuples D).card < D.goodEdges.card) : RichRow D s W := by
  classical
  obtain ⟨r,hr,hrich⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := D.goodEdges) (t := rowTuples D) (f := Prod.fst) (fun _ he => mem_image_of_mem _ he)
    (by simpa only [Nat.mul_comm] using hm)
  let F := D.goodEdges.filter (fun v => v.1 = r)
  let Q := F.image Prod.snd
  have onrow {v : SiteTuple × SiteTuple} (hv : v ∈ F) : v.1 = r := (mem_filter.mp hv).2
  have hcard : Q.card = F.card := card_image_of_injOn fun v hv w hw he =>
    Prod.ext ((onrow hv).trans (onrow hw).symm) he
  change s-1 < F.card at hrich
  obtain ⟨P,hP,cP⟩ := exists_subset_card_eq (s := Q) (n := s) (by omega)
  have edge {p : SiteTuple} (hp : p ∈ P) : (r,p) ∈ D.goodEdges := by
    obtain ⟨⟨x,y⟩,hv,rfl⟩ := mem_image.mp (hP hp)
    exact onrow hv ▸ (mem_filter.mp hv).1
  refine ⟨r,hr,P,?_,cP,fun _ => edge⟩
  intro p hp
  apply mem_cube.mpr
  intro j
  obtain ⟨e,he,-,hb⟩ := slot_of_goodEdge D (edge hp) j
  exact hW (mem_image.mpr ⟨e,he,hb⟩)

def commonRows (P : Finset SiteTuple) : Finset SiteTuple :=
  (rowTuples D).filter (fun r => ∀ p ∈ P, (r,p) ∈ D.goodEdges)

def CommonCap (s T' : ℕ) : Prop := ∀ P : Finset SiteTuple, P.card = s → (commonRows D P).card ≤ T'

theorem CommonCap.of_relation {s T' : ℕ} {R : SiteTuple → SiteTuple → Prop}
    (hedge : ∀ r p, (r,p) ∈ D.goodEdges → R r p)
    (cap : ∀ X P : Finset SiteTuple, P.card = s → (∀ r ∈ X, ∀ p ∈ P, R r p) → X.card ≤ T') :
    CommonCap D s T' := fun P hP => cap _ P hP fun r hr p hp => hedge r p ((mem_filter.mp hr).2 p hp)

def abMarks (x y : ℂ) : Finset E := D.es.filter (fun e => D.a e = x ∧ D.b e = y)

def ABCap : Prop := ∀ x y, (abMarks D x y).card ≤ 2

private def named (P : Finset SiteTuple) : Finset E :=
  if h : P.Nonempty then (commonRows D P).biUnion fun r => abMarks D (r 0) (h.choose 0) else ∅

def Hit (s : ℕ) (W : Finset ℂ) : Finset E := ((cube W).powersetCard s).biUnion (named D)

theorem mark_of_mem_Hit {s : ℕ} {W : Finset ℂ} {e : E} (he : e ∈ Hit D s W) :
    e ∈ D.es ∧ D.b e ∈ W := by
  obtain ⟨P,hP,h⟩ := mem_biUnion.mp he
  by_cases hn : P.Nonempty
  · rw [named,dif_pos hn] at h
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp h
    obtain ⟨he,_,hb⟩ := mem_filter.mp hr
    exact ⟨he,hb ▸ mem_cube.mp ((mem_powersetCard.mp hP).1 hn.choose_spec) 0⟩
  · simp [named,hn] at h

theorem Hit_subset (s : ℕ) (W : Finset ℂ) : Hit D s W ⊆ D.es := fun _ he => (mark_of_mem_Hit D he).1

theorem Hit_mono {W W' : Finset ℂ} (hW : W ⊆ W') (s : ℕ) : Hit D s W ⊆ Hit D s W' :=
  biUnion_subset_biUnion_of_subset_left _ (powersetCard_mono
    (fun _ h => mem_cube.mpr (fun j => hW (mem_cube.mp h j))))

private theorem card_union_bound {I V : Type*} [DecidableEq V] (A : Finset I) (f : I → Finset V)
    (C : ℕ) (h : ∀ i ∈ A, (f i).card ≤ C) : (A.biUnion f).card ≤ A.card * C :=
  card_biUnion_le.trans (sum_le_card_nsmul A _ C h)

theorem card_Hit_le_choose {s T' : ℕ} (cap : CommonCap D s T') (ab : ABCap D) (W : Finset ℂ) :
    (Hit D s W).card ≤ 2*T'*(W.card^3).choose s := by
  have h (P : Finset SiteTuple) (hp : P ∈ (cube W).powersetCard s) : (named D P).card ≤ 2*T' := by
    by_cases hn : P.Nonempty
    · rw [named,dif_pos hn]
      calc
        _ ≤ (commonRows D P).card * 2 := card_union_bound _ _ 2 (fun _ _ => ab ..)
        _ ≤ T'*2 := Nat.mul_le_mul_right _ (cap _ (mem_powersetCard.mp hp).2)
        _ = _ := Nat.mul_comm ..
    · simp [named,hn]
  simpa only [Hit, card_powersetCard, card_cube, mul_comm (2*T')] using
    card_union_bound _ _ (2*T') h

theorem card_Hit_le {s T' : ℕ} (cap : CommonCap D s T') (ab : ABCap D) (W : Finset ℂ) :
    (Hit D s W).card ≤ 2*T'*W.card^(3*s) := by
  rw [pow_mul]
  exact (card_Hit_le_choose D cap ab W).trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow ..))

theorem hit_of_richRow {H : Finset E} (hH : H ⊆ D.es) {s : ℕ} (hs : 0 < s) {W : Finset ℂ}
    (h : RichRow (D.restrict H) s W) : (H ∩ Hit D s W).Nonempty := by
  obtain ⟨r,_,P,hPW,hP,hrow⟩ := h
  have hne : P.Nonempty := card_pos.mp (hP ▸ hs)
  have hfirst := hrow hne.choose hne.choose_spec
  obtain ⟨e,he,ha,hb⟩ := slot_of_goodEdge _ hfirst 0
  have global := D.goodEdges_restrict_subset hH
  have hr : r ∈ commonRows D P := mem_filter.mpr
    ⟨mem_image_of_mem Prod.fst (global hfirst),fun p hp => global (hrow p hp)⟩
  have hn : e ∈ named D P := by
    rw [named,dif_pos hne]
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hH he,ha,hb⟩⟩
  exact ⟨e, mem_inter.mpr ⟨he,mem_biUnion.mpr ⟨P,mem_powersetCard.mpr ⟨hPW,hP⟩,hn⟩⟩⟩

theorem hit_of_moment {H : Finset E} (hH : H ⊆ D.es) {s : ℕ} (hs : 0 < s) {W : Finset ℂ}
    (hW : H.image D.b ⊆ W)
    (hm : (s-1)*(rowTuples (D.restrict H)).card < (D.restrict H).goodEdges.card) :
    (H ∩ Hit D s W).Nonempty := hit_of_richRow D hH hs (richRow_of_moment _ hW hm)

theorem card_hits_le_sum {s T' : ℕ} (cap : CommonCap D s T') (ab : ABCap D)
    (menu : Finset (Finset ℂ)) :
    (menu.biUnion (Hit D s)).card ≤ 2*T' * ∑ W ∈ menu, W.card^(3*s) := by
  rw [mul_sum]
  exact card_biUnion_le.trans (sum_le_sum fun W _ => card_Hit_le D cap ab W)

theorem packet_count_le {I : Type*} (packets : Finset I) (H : I → Finset E) (menu : Finset (Finset ℂ))
    {s T' J : ℕ} (cap : CommonCap D s T') (ab : ABCap D)
    (hit : ∀ i ∈ packets, ∃ W ∈ menu, (H i ∩ Hit D s W).Nonempty)
    (overlap : ∀ e ∈ D.es, (packets.filter (fun i => e ∈ H i)).card ≤ J) :
    packets.card ≤ J*(2*T' * ∑ W ∈ menu, W.card^(3*s)) := by
  classical
  let U := menu.biUnion (Hit D s)
  have bound : packets.card * 1 ≤ U.card * J :=
    card_mul_le_card_mul (fun i e => e ∈ H i) (fun i hi => by
      obtain ⟨W,hW,e,he⟩ := hit i hi
      obtain ⟨hh,hhit⟩ := mem_inter.mp he
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_biUnion.mpr ⟨W,hW,hhit⟩,hh⟩⟩)
      (fun e he => by
        obtain ⟨W,_,hW⟩ := mem_biUnion.mp he
        exact overlap e (Hit_subset D s W hW))
  rw [Nat.mul_one, Nat.mul_comm] at bound
  exact bound.trans (Nat.mul_le_mul_left J (card_hits_le_sum D cap ab menu))

variable {F : Type*}

end Erdos104.F96Packet
end

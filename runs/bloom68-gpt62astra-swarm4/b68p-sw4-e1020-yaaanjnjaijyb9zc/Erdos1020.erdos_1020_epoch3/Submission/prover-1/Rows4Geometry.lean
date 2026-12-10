import Submission.Rows4Board
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Finset.Powerset

/-! # Labeled finite-set interface to the 1112 row board

Only upper shadow and lowering *within* a block are used here. In particular,
there is no assumption that an optional edge meets an arm. -/
namespace Erdos1020.Rows4
open PB

def vertex (j a : Fin 4) : Fin 19 := ⟨4*j.val+a.val,by omega⟩
def hole : Edge := {16,17,18}
def block (j : Fin 4) : Edge := unpack (15 <<< (4*j.val))
def arm (j a : Fin 4) : Edge := insert (vertex j a) hole

def WithinShifted (F : Finset Edge) : Prop := ∀ e ∈ F, ∀ (j a b : Fin 4), a < b →
  vertex j b ∈ e → vertex j a ∉ e → insert (vertex j a) (e.erase (vertex j b)) ∈ F

def UpperShadow (A R : Finset Edge) : Prop := ∀ e ∈ A, ∀ v ∉ e, insert v e ∈ R

def readRow (A R : Finset Edge) (i : Nat) : Bool := if i<256 then decide (edge i ∈ R) else decide (edge i ∈ A)

/-- Inverse to `slot` on the row board; blank = 4. -/
def encode (t : Fin 4 → Nat) : Nat :=
  if t 0=4 then 256+t 1+4*t 2+16*t 3 else if t 1=4 then 320+t 0+4*t 2+16*t 3
  else if t 2=4 then 384+t 0+4*t 1+16*t 3 else if t 3=4 then 448+t 0+4*t 1+16*t 2
  else t 0+4*t 1+16*t 2+64*t 3

/-- Semantic tuple-to-vertex bridge. -/
theorem mem_edge : ∀ (i : Fin 512) (v : Fin 19), v ∈ edge i ↔ v.val<16 ∧ slot i (v.val/4) = v.val%4 := by decide +kernel

theorem encode_slot : ∀ i : Fin 512, encode (fun j => slot i j) = i := by decide +kernel

def predRow (i : Nat) (j : Fin 4) : Nat := encode (fun k => if k=j then slot i j - 1 else slot i k)

def oldValue (i : Nat) (j : Fin 4) : Fin 4 := ⟨slot i j % 4, Nat.mod_lt _ (by decide)⟩
def newValue (i : Nat) (j : Fin 4) : Fin 4 := ⟨(slot i j - 1)%4, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pred_coords : ∀ (i : Fin 512) (j : Fin 4), 0 < slot i j →
    predRow i j < i ∧ ∀ k : Fin 4, slot (predRow i j) k = if k=j then slot i j - 1 else slot i k := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pred_geom : ∀ (i : Fin 512) (j : Fin 4), 0 < slot i j →
    (if slot i j = 4 then
      256 ≤ i.val ∧ predRow i j < 256 ∧ vertex j 3 ∉ edge i ∧ edge (predRow i j) = insert (vertex j 3) (edge i)
     else
      (predRow i j < 256 ↔ i.val < 256) ∧ newValue i j < oldValue i j ∧ vertex j (oldValue i j) ∈ edge i ∧
      vertex j (newValue i j) ∉ edge i ∧ edge (predRow i j) = insert (vertex j (newValue i j)) ((edge i).erase (vertex j (oldValue i j)))) := by decide +kernel

private theorem read_pred (A R : Finset Edge) (ha : WithinShifted A) (hr : WithinShifted R) (hu : UpperShadow A R)
    (i : Fin 512) (j : Fin 4) (hj : 0 < slot i j) (hq : readRow A R i = true) : readRow A R (predRow i j) = true := by
  have hc := pred_geom i j hj
  by_cases hb : slot i j = 4
  · rw [if_pos hb] at hc; obtain ⟨h1,h2,h3,h4⟩ := hc
    have hh : ¬ i.val < 256 := by omega
    simpa [readRow,h2,h4] using hu (edge i) (by simpa [readRow,hh] using hq) (vertex j 3) h3
  · rw [if_neg hb] at hc; obtain ⟨h1,h2,h3,h4,h5⟩ := hc
    by_cases hs : i.val<256
    · have h' := hr (edge i) (by simpa [readRow,hs] using hq) _ _ _ h2 h3 h4
      simpa [readRow,h1.mpr hs,h5] using h'
    · have h' := ha (edge i) (by simpa [readRow,hs] using hq) _ _ _ h2 h3 h4
      simpa [readRow,mt h1.mp hs,h5] using h'

/-- Replacing a blank by 3 is a shadow step; all other predecessor steps are genuine block shifts. -/
theorem down_of_shift_shadow (A R : Finset Edge) (ha : WithinShifted A) (hr : WithinShifted R) (hu : UpperShadow A R) :
    Down (readRow A R) := by
  intro p hp q hq; induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hle hpos
    have hslot (j : Fin 4) : slot p j ≤ slot q j :=
      of_decide_eq_true ((List.all_eq_true.mp hle) j (List.mem_range.mpr j.isLt))
    by_cases hsame : ∀ j : Fin 4, slot p j = slot q j
    · have he := congrArg encode (funext hsame); change encode (fun j => slot p j) = encode (fun j => slot q j) at he
      rw [encode_slot ⟨p,hp⟩,encode_slot ⟨q,hq⟩] at he; change p = q at he; rwa [he]
    · obtain ⟨j,hj⟩ := Classical.not_forall.mp hsame
      have hlt : slot p j < slot q j := lt_of_le_of_ne (hslot j) hj
      have hqp : 0 < slot q j := by omega
      obtain ⟨hq', hc⟩ := pred_coords ⟨q,hq⟩ j hqp
      apply ih _ hq' (lt_trans hq' hq) _ (read_pred A R ha hr hu ⟨q,hq⟩ j hqp hpos)
      apply List.all_eq_true.mpr; intro k hk
      let k' : Fin 4 := ⟨k,List.mem_range.mp hk⟩
      apply decide_eq_true; change slot p k' ≤ slot (predRow q j) k'; rw [hc k']; split
      next he => rw [he]; change slot p j ≤ slot q j - 1; omega
      next => exact hslot k'

private theorem blocks_eq : ∀ j : Fin 4, edge (512+j.val) = block j := by decide +kernel
private theorem arms_eq : ∀ j : Fin 4, edge (516+j.val) = arm j 0 := by decide +kernel
private theorem extra_eq : edge 520 = arm 3 1 := by decide +kernel

/-- The optional readout and the nine compulsory edges lie in the given family. -/
theorem board_subset (A R : Finset Edge) (hb : ∀ j, block j ∈ R) (ha : ∀ j, arm j 0 ∈ R) (hx : arm 3 1 ∈ R) :
    board (readRow A R) ⊆ A ∪ R := by
  intro e he; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hlim,hh⟩ := Finset.mem_filter.mp hi; replace hlim := Finset.mem_range.mp hlim
  by_cases h1 : i<512
  · have hh' := hh.resolve_left (by omega)
    by_cases h2 : i<256
    · exact Finset.mem_union_right _ (by simpa [readRow,h2] using hh')
    · exact Finset.mem_union_left _ (by simpa [readRow,h2] using hh')
  · apply Finset.mem_union_right
    by_cases h2 : i<516
    · let j : Fin 4 := ⟨i-512, by omega⟩; have he : 512+j.val=i := by dsimp [j]; omega
      exact he ▸ (blocks_eq j ▸ hb j : edge (512+j.val) ∈ R)
    · by_cases h3 : i<520
      · let j : Fin 4 := ⟨i-516, by omega⟩; have he : 516+j.val=i := by dsimp [j]; omega
        exact he ▸ (arms_eq j ▸ ha j : edge (516+j.val) ∈ R)
      · have he : i = 520 := by omega
        simpa [he,extra_eq] using hx

theorem good_of_frame (A R : Finset Edge) (ha : WithinShifted A) (hr : WithinShifted R) (hu : UpperShadow A R)
    (hb : ∀ j, block j ∈ R) (hfirst : ∀ j, arm j 0 ∈ R) (hextra : arm 3 1 ∈ R) (hn : NoFive (A ∪ R)) : Good (readRow A R) :=
  ⟨down_of_shift_shadow A R ha hr hu, fun w hlen hm => hn w hlen (fun e he => board_subset A R hb hfirst hextra (hm e he))⟩

/-- The actual ground-set triples and quartets represented by the two row ranges. -/
def shorts : Finset Edge := (Finset.range 256).image fun i => edge (256+i)
def fulls : Finset Edge := (Finset.range 256).image edge

private def fromEdge (e : Edge) : Nat := encode fun j => if vertex j 0 ∈ e then 0 else if vertex j 1 ∈ e then 1
    else if vertex j 2 ∈ e then 2 else if vertex j 3 ∈ e then 3 else 4
set_option maxHeartbeats 0 in
private theorem fromEdge_edge : ∀ i : Fin 512, fromEdge (edge i) = i := by decide +kernel

theorem edge_inj {i j : Nat} (hi : i < 512) (hj : j < 512) (h : edge i = edge j) : i=j :=
  (fromEdge_edge ⟨i,hi⟩).symm.trans ((congrArg fromEdge h).trans (fromEdge_edge ⟨j,hj⟩))

private theorem card_inter_index (f : Nat → Edge) (F : Finset Edge)
    (hinj : ∀ i < 256, ∀ j < 256, f i = f j → i=j) :
    (((Finset.range 256).image f) ∩ F).card = ((List.range 256).filter fun i => decide (f i ∈ F)).length := by
  have eq : (Finset.range 256).image f ∩ F = ((Finset.range 256).image f).filter (· ∈ F) := by ext; simp
  rw [eq,Finset.filter_image,Finset.card_image_of_injOn]
  · rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,List.toFinset_range]; simp
  · intro i hi j hj; exact hinj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)

theorem a3_read (A R : Finset Edge) : a3 (readRow A R) = (shorts ∩ A).card := by
  rw [shorts,card_inter_index]; · simp [a3,readRow]
  intro i hi j hj h; have eq := edge_inj (i:=256+i) (j:=256+j) (by omega) (by omega) h; omega

theorem h4_read (A R : Finset Edge) : h4 (readRow A R) = (fulls \ R).card := by
  have hh := Finset.card_sdiff_add_card_inter fulls R
  have hinj : ∀ i < 256, ∀ j < 256, edge i=edge j → i=j := fun _ hi _ hj h => edge_inj (by omega) (by omega) h
  have hfull : fulls.card = 256 := by rw [fulls,Finset.card_image_of_injOn,Finset.card_range]; exact fun i hi j hj => hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have hpos : (fulls ∩ R).card = ((List.range 256).filter (readRow A R)).length := by
    rw [fulls,card_inter_index _ _ hinj]; apply congrArg List.length; apply List.filter_congr; intro i hi; simp [readRow,List.mem_range.mp hi]
  rw [hpos,hfull] at hh; unfold h4; omega

end Erdos1020.Rows4

namespace Erdos1020.Rows4
open PB
/-- The number of distinct four-point blocks hit (hole points do not count). -/
def width (e : Edge) : Nat := (Finset.univ.filter fun j : Fin 4 => ¬ Disjoint (block j) e).card

def widthLayer (k : Nat) : Finset Edge := (Finset.univ.powersetCard k).filter fun e : Edge => width e = k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem short_shape : ∀ i : Fin 256, (edge (256+i.val)).card=3 ∧ width (edge (256+i.val))=3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem full_shape : ∀ i : Fin 256, (edge i.val).card=4 ∧ width (edge i.val)=4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem short_width_count : (widthLayer 3).card = 256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem full_width_count : (widthLayer 4).card = 256 := by decide +kernel

theorem shorts_eq : shorts = widthLayer 3 := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he; obtain ⟨h1,h2⟩ := short_shape ⟨i,Finset.mem_range.mp hi⟩
    simpa [widthLayer] using And.intro h1 h2
  · rw [short_width_count,shorts,Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj h; have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
    have := edge_inj (i:=256+i) (j:=256+j) (by omega) (by omega) h; omega

theorem fulls_eq : fulls = widthLayer 4 := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he; obtain ⟨h1,h2⟩ := full_shape ⟨i,Finset.mem_range.mp hi⟩
    simpa [widthLayer] using And.intro h1 h2
  · rw [full_width_count,fulls,Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj; have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj; exact edge_inj (by omega) (by omega)

/-- Ordinary matching-free family statement (in particular, edges in a matching are distinct). -/
def MatchingFree5 (E : Finset Edge) : Prop :=
  ∀ M ⊆ E, M.card = 5 → ¬ (M : Set Edge).PairwiseDisjoint id

private theorem board_edges_nonempty (x : Model) {e : Edge} (he : e ∈ board x) : e.Nonempty := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  have hh : ∀ k : Fin 521, (edge k).Nonempty := by decide +kernel
  exact hh ⟨i,Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩

theorem noFive_board_of_matchingFree {E : Finset Edge} {x : Model} (subset : board x ⊆ E) (h : MatchingFree5 E) : NoFive (board x) := by
  intro w hlen hw hp
  have hn := List.Pairwise.imp_of_mem (S := fun a b : Edge => a ≠ b)
    (fun {a b} ha _ hd hab => by
      subst b; obtain ⟨v,hv⟩ := board_edges_nonempty x (hw a ha); exact Finset.disjoint_left.mp hd hv hv) hp
  apply h w.toFinset (fun e he => subset (hw e (List.mem_toFinset.mp he))) (by rw [List.toFinset_card_of_nodup hn,hlen])
  exact (List.pairwise_iff_coe_toFinset_pairwise hn).mpr hp

end Erdos1020.Rows4

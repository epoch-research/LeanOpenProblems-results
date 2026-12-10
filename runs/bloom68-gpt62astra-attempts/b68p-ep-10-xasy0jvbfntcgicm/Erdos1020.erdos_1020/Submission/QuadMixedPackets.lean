import Submission.QuadMixedWidth

/-! A packet/row decision DAG. Packet branches cover all surviving blocks at one
as-yet uncovered vertex. Matching records impose cuts shared by many leaves.
Neither the branching heuristic nor a choice of a canonical family is trusted. -/
namespace Erdos1020.Blocks.Mixed
open Finset Shift

structure State where
  seen : ℕ
  avail : ℕ
  blocks : List ℕ

def start (d : Book) (w : ℕ) : State :=
  ⟨(d.row w).pts, minus d d.core (d.row w).hit, []⟩

def select (d : Book) (s : State) (i : ℕ) : State :=
  ⟨s.seen ||| (d.row i).pts, minus d s.avail (d.row i).hit, i :: s.blocks⟩

structure Live (d : Book) (B : Family d.m) (W : Finset (Fin d.m)) (t : State) : Prop where
  nodup : (t.blocks.map (cell d)).Nodup
  chosen : ∀ i ∈ t.blocks, i < d.n ∧ cell d i ∈ B
  seenW : ∀ v ∈ W, t.seen.testBit v.val
  seenB : ∀ i ∈ t.blocks, ∀ v ∈ cell d i, t.seen.testBit v.val
  avail : ∀ i < d.n, cell d i ∈ B → cell d i ∉ t.blocks.map (cell d) → has t.avail i

lemma core_of_block {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {s i : ℕ}
    (hl : Layers 4 s L C) (hp : Packets 4 s L C B W) (hi : i < d.n) (hb : cell d i ∈ B) : ¬linkAt d i := by
  have h := hl.coreSize _ (hp.old hb); rw [cell_size g hi] at h; split at h <;> simp_all

lemma start_live {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {s w : ℕ}
    (hl : Layers 4 s L C) (hp : Packets 4 s L C B W) (hw : w < d.n) (eq : cell d w = W) :
    Live d B W (start d w) := by
  refine ⟨by simp [start],by simp [start],?_,by simp [start],?_⟩
  · intro v hv; exact mem_cell.mp (eq ▸ hv : v ∈ cell d w)
  · intro i hi hb _; apply (has_minus g hi).mpr
    refine ⟨by rw [g.core,has_mask]; simp [hi,core_of_block g hl hp hi hb],?_⟩
    simpa [has_hit g hw hi,eq] using hp.avoid _ hb

lemma select_live {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {s i : ℕ}
    (hp : Packets 4 s L C B W) {t : State} (lv : Live d B W t)
    (hi : i < d.n) (hb : cell d i ∈ B) (hf : cell d i ∉ t.blocks.map (cell d)) : Live d B W (select d t i) := by
  refine ⟨by simpa [select,hf] using lv.nodup,?_,?_,?_,?_⟩
  · simpa [select,hi,hb] using lv.chosen
  · intro v hv; simp [select, lv.seenW _ hv]
  · intro k hk v hv
    obtain rfl | hk := List.mem_cons.mp hk
    · simp [select,mem_cell.mp hv]
    · simp [select,lv.seenB _ hk _ hv]
  · intro k hk hB hnew
    simp only [select,List.map_cons,List.mem_cons,not_or] at hnew
    apply (has_minus g hk).mpr
    refine ⟨lv.avail _ hk hB hnew.2,?_⟩
    rw [has_hit g hi hk]; exact fun hn => hn (hp.apart hb hB (Ne.symm hnew.1))

/-- Mask of the keys of an association list. -/
def keys {α : Type} : List (ℕ × α) → ℕ
  | [] => 0
  | (i, _) :: cs => mark i ||| keys cs

lemma mem_keys {α : Type} {cs : List (ℕ × α)} {i : ℕ} (h : has (keys cs) i) : ∃ c, (i,c) ∈ cs := by
  induction cs with
  | nil => simp [keys] at h
  | cons p cs ih =>
    obtain ⟨j,x⟩ := p; simp only [keys,has_or,has_mark] at h
    rcases h with rfl | h
    · exact ⟨x,by simp⟩
    · obtain ⟨c,hc⟩ := ih h; exact ⟨c,List.mem_cons_of_mem _ hc⟩

def earlyOK (d : Book) (w : ℕ) (p : ℕ × ℕ) : Bool :=
  let (i,v) := p
  let a := (d.row i).pts; let b := (d.row w).pts
  i < d.n && linkAt d i && v < d.m && a.testBit v && !b.testBit v && sub (b &&& (2^(v+1)-1)) a

lemma early_present {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {s w i v : ℕ}
    (hp : Packets 4 s L C B W) (eq : cell d w = W) (h : earlyOK d w (i,v)) : i < d.n ∧ Present d L C i := by
  simp only [earlyOK,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hi,hL⟩,hv⟩,ha⟩,hb⟩,hsub⟩ := h
  refine ⟨hi,?_⟩; simp only [Present,if_pos hL]; apply hp.early
  refine ⟨(by simp [cell_size g hi,hL,hp.defectSize]),⟨v,hv⟩,mem_cell.mpr ha,?_,?_⟩
  · rw [← eq,mem_cell]; simp [hb]
  · intro y hy hn; by_contra! hle
    apply hn; apply mem_cell.mpr; apply sub_iff.mp hsub
    rw [← eq,mem_cell] at hy; simp [hy,show y.val < v+1 by change y.val ≤ v at hle; omega]

lemma early_lower {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {s w : ℕ}
    (hp : Packets 4 s L C B W) (eq : cell d w = W) {es : List (ℕ × ℕ)}
    (h : es.all (earlyOK d w)) : Lower d L C (keys es) := by
  induction es with
  | nil => intro j hj; simp [keys] at hj
  | cons p es ih =>
    obtain ⟨a,v⟩ := p; obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hi,hp'⟩ := early_present g hp eq h₁
    simpa only [keys,Nat.lor_comm] using lower_add (ih h₂) hi hp'

lemma select_upper {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {s i : ℕ}
    (hl : Layers 4 s L C) (hp : Packets 4 s L C B W) (hi : i < d.n) (hb : cell d i ∈ B) : Present d L C i := by
  simpa [Present,core_of_block g hl hp hi hb] using hp.old hb

/-- Identify all of `B` when the certificate has selected the specified number of different blocks. -/
lemma blocks_complete {d : Book} {B : Family d.m} {W : Finset (Fin d.m)} {t : State}
    (lv : Live d B W t) (h : B.card = t.blocks.length) : B = (t.blocks.map (cell d)).toFinset := by
  symm; apply eq_of_subset_of_card_le
  · intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact (lv.chosen _ hi).2
  · rw [List.toFinset_card_of_nodup lv.nodup,List.length_map,h]

def leaf (d : Book) (s : ℕ) (t : State) (I : ℕ) : Bool := match s,t.blocks with
  | 2,[a,b] => let p := layers2 d a b; score d 2 I p.1 p.2
  | 3,[a,b,c] => let p := layers3 d a b c; score d 3 I p.2.1 p.2.2
  | _,_ => false

lemma leaf_sound {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {s I : ℕ}
    (hl : Layers 4 s L C) (hp : Packets 4 s L C B W) (up : Upper d L C I)
    {t : State} (lv : Live d B W t) (h : leaf d s t I) : Target s L C B := by
  unfold leaf at h; split at h
  next a b eq =>
    have hd := lv.nodup; rw [eq] at hd
    have hb := lv.chosen; rw [eq] at hb
    have he := blocks_complete lv (hp.size.trans (by simp [eq])); rw [eq] at he
    have spec := @widths2_correct d g B a b (hb a (by simp)).1 (hb b (by simp)).1 hd (by simpa using he)
    exact score_sound g hl up (fun i hi => (spec hi).2) (fun i hi => (spec hi).1) h
  next a b c eq =>
    have hd := lv.nodup; rw [eq] at hd
    have hb := lv.chosen; rw [eq] at hb
    have he := blocks_complete lv (hp.size.trans (by simp [eq])); rw [eq] at he
    have spec := @widths_correct d g B a b c (hb a (by simp)).1 (hb b (by simp)).1 (hb c (by simp)).1 hd (by simpa using he)
    exact score_sound g hl up (fun i hi => (spec hi).2.2) (fun i hi => (spec hi).2.1) h
  next => contradiction

inductive Op where
  | done
  | cut (q next : ℕ)
  | split (i no yes : ℕ)
  | pick (v : ℕ) (cs : List (ℕ × ℕ))
  deriving Inhabited

/-- A cut table may have a default entry, so its checked size is explicit. -/
def run (d : Book) (s nq : ℕ) (qs : ℕ → List ℕ) (pg : ℕ → Op) : ℕ → State → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,t,R,I,node => match pg node with
    | .done => !sub R I || leaf d s t I
    | .cut q next => q < nq && run d s nq qs pg fuel t R (I &&& envelope d R (qs q)) next
    | .split i no yes => i < d.n && run d s nq qs pg fuel t R (I &&& (d.row i).keep) no &&
        run d s nq qs pg fuel t (R ||| mark i) I yes
    | .pick v cs => v < d.m && !t.seen.testBit v && sub (t.avail &&& I &&& d.inc v) (keys cs) &&
        cs.all (fun (e,child) => run d s nq qs pg fuel (select d t e) (R ||| mark e) I child)

lemma run_sound {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {s nq : ℕ}
    (hl : Layers 4 s L C) (hp : Packets 4 s L C B W) {qs : ℕ → List ℕ} (good : ∀ q < nq, legal d s (qs q))
    {pg : ℕ → Op} {k : ℕ} {t : State} {I R node : ℕ} (up : Upper d L C I) (lo : Lower d L C R)
    (lv : Live d B W t) (h : run d s nq qs pg k t R I node) : Target s L C B := by
  induction k generalizing t I R node with
  | zero => contradiction
  | succ k ih =>
    rw [run] at h; split at h
    next => exact leaf_sound g hl hp up lv (by simpa [interval_sub lo up] using h)
    next q next _ =>
      obtain ⟨hq,hh⟩ := Bool.and_eq_true_iff.mp h
      exact ih (fun j hj p => has_and.mpr ⟨up _ hj p,envelope_upper g hl lo (good q (of_decide_eq_true hq)) _ hj p⟩) lo lv hh
    next i no yes _ =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      by_cases pp : Present d L C i
      · exact ih up (lower_add lo h.1.1 pp) lv h.2
      · exact ih (cut_upper g hl up h.1.1 pp) lo lv h.1.2
    next v cs _ =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at h
      obtain ⟨⟨⟨hv,hn⟩,hk⟩,hall⟩ := h
      let x : Fin d.m := ⟨v,hv⟩
      have hnot : x ∉ W := fun hx => by simpa [hn,x] using lv.seenW _ hx
      have hx : x ∈ W ∪ B.biUnion id := hp.cover ▸ mem_univ x
      obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp ((mem_union.mp hx).resolve_left hnot)
      obtain ⟨i,hi,rfl⟩ := cell_surj g (Or.inr (hl.coreSize _ (hp.old hb)))
      have fresh : cell d i ∉ t.blocks.map (cell d) := by
        rintro he; obtain ⟨j,hj,eq⟩ := List.mem_map.mp he
        have hh := lv.seenB _ hj x (eq ▸ hxb); simp [x,hn] at hh
      have avail := lv.avail i hi hb fresh
      have hv' : has (d.inc v) i := by rw [g.inc _ hv,has_mask]; exact ⟨hi,mem_cell.mp hxb⟩
      have pp := select_upper g hl hp hi hb
      obtain ⟨child,hchild⟩ := mem_keys (sub_has hk (has_and.mpr ⟨has_and.mpr ⟨avail,up i hi pp⟩,hv'⟩))
      exact ih up (lower_add lo hi pp) (select_live g hp lv hi hb fresh) (hall _ hchild)

/-- Root check. Only a few earlier links (and a smallest-difference witness for each) are needed. -/
def root (d : Book) (s nq : ℕ) (qs : ℕ → List ℕ) (pg : ℕ → Op) (w : ℕ) (es : List (ℕ × ℕ)) (depth node : ℕ) : Bool :=
  es.all (earlyOK d w) && run d s nq qs pg depth (start d w) (keys es) (d.row w).keep node

lemma from_roots {d : Book} (g : Good d) {s nq : ℕ} {qs : ℕ → List ℕ} (good : ∀ q < nq, legal d s (qs q))
    {pg : ℕ → Op} (checked : ∀ w < d.n, linkAt d w → ∃ es depth node, root d s nq qs pg w es depth node)
    (L C B : Family d.m) (W : Finset (Fin d.m)) (hl : Layers 4 s L C) (hp : Packets 4 s L C B W) : Target s L C B := by
  obtain ⟨w,hw,eq⟩ := cell_surj g (Or.inl hp.defectSize)
  have hsize : (cell d w).card = 3 := eq ▸ hp.defectSize
  rw [cell_size g hw] at hsize; have hwl : linkAt d w := by split at hsize <;> simp_all
  obtain ⟨es,k,node,h⟩ := checked w hw hwl
  obtain ⟨he,hr⟩ := Bool.and_eq_true_iff.mp h
  have hm : ¬Present d L C w := by simpa [Present,hwl,eq] using hp.missing
  exact run_sound g hl hp good (keep_upper g hl hw hm) (early_lower g hp eq he) (start_live g hl hp hw eq) hr

end Erdos1020.Blocks.Mixed

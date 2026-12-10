import Submission.TripleCertWidth

/-! Packet certificate. At a `pick` node a vertex outside the pair and the
already chosen blocks must belong to a new block. A bit inclusion checks that
the list of children covers every candidate at that vertex. Thus neither the
matching nor the packet enumeration has to be trusted. -/
namespace Erdos1020.Triples.Cert
open Finset Shift

/-- Link indices strictly earlier than `w` in the prescribed lexicographic order. -/
def early (d : Book) (w : ℕ) := mask d.n fun i =>
  linkAt d i && ((d.row i).x < (d.row w).x || ((d.row i).x == (d.row w).x && (d.row i).y < (d.row w).y))

structure State where
  seen : ℕ
  avail : ℕ
  req : ℕ
  blocks : List ℕ

def start (d : Book) (w : ℕ) : State :=
  ⟨(d.row w).pts, minus d d.core (d.row w).hit, early d w, []⟩

def select (d : Book) (s : State) (i : ℕ) : State :=
  ⟨s.seen ||| (d.row i).pts, minus d s.avail (d.row i).hit, s.req ||| mark i, i :: s.blocks⟩

structure Live (d : Book) (L C B : Family d.m) (W : Finset (Fin d.m)) (t : State) : Prop where
  lo : Lower d L C t.req
  nodup : (t.blocks.map (cell d)).Nodup
  chosen : ∀ i ∈ t.blocks, i < d.n ∧ cell d i ∈ B
  seenW : ∀ v ∈ W, t.seen.testBit v.val
  seenB : ∀ i ∈ t.blocks, ∀ v ∈ cell d i, t.seen.testBit v.val
  avail : ∀ i < d.n, cell d i ∈ B → cell d i ∉ t.blocks.map (cell d) → has t.avail i

lemma core_of_block {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {s i : ℕ}
    (hl : Layers L C s) (hp : Packets L C B W s) (hi : i < d.n) (hb : cell d i ∈ B) : ¬linkAt d i := by
  have h := hl.triples _ (hp.old hb); rw [cell_size g hi] at h; split at h <;> simp_all

lemma start_live {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {s w : ℕ}
    (hl : Layers L C s) (hp : Packets L C B W s) (hw : w < d.n) (hwl : linkAt d w) (eq : cell d w = W) :
    Live d L C B W (start d w) := by
  refine ⟨?_,by simp [start],by simp [start],?_,by simp [start],?_⟩
  · intro j hj; obtain ⟨i,hi,h,rfl⟩ := mask_bit.mp hj
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨a,b,ha,hb,hab,eq'⟩ := cell_pair g hi h.1
    obtain ⟨u,v,hu,hv,huv,eqw⟩ := cell_pair g hw hwl
    refine ⟨i,hi,rfl,?_⟩
    simp only [Present,if_pos h.1]; apply hp.early
    refine ⟨a,b,u,v,hab,huv,eq',eq.symm.trans eqw,?_⟩
    simpa only [Fin.lt_def,Fin.ext_iff,ha,hb,hu,hv] using h.2
  · intro v hv; exact mem_cell.mp (eq ▸ hv : v ∈ cell d w)
  · intro i hi hb _; apply (has_minus g hi).mpr
    refine ⟨by rw [g.core,has_mask]; simp [hi,core_of_block g hl hp hi hb],?_⟩
    simpa [has_hit g hw hi,eq] using hp.avoid _ hb

lemma select_live {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {s i : ℕ}
    (hl : Layers L C s) (hp : Packets L C B W s) {t : State} (lv : Live d L C B W t)
    (hi : i < d.n) (hb : cell d i ∈ B) (hf : cell d i ∉ t.blocks.map (cell d)) : Live d L C B W (select d t i) := by
  refine ⟨?_,by simpa [select,hf] using lv.nodup,?_,?_,?_,?_⟩
  · intro j hj; simp only [select,Nat.testBit_or,Bool.or_eq_true,mark_bit,decide_eq_true_eq] at hj
    obtain h | rfl := hj
    · exact lv.lo _ h
    · exact ⟨i,hi,rfl,by simpa [Present,core_of_block g hl hp hi hb] using hp.old hb⟩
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

inductive Bundle where
  | stop (t : ℕ)
  | pick (v : ℕ) (options : List (ℕ × Bundle))
  deriving Inhabited

def leaf11 (d : Book) (t : State) (I : ℕ) : Bool := match t.blocks with
  | [a,b,c] => score11 d a b c I
  | _ => false

def inspect (d : Book) (pg : Program) (depth I : ℕ) : ℕ → State → Bundle → Bool
  | 0, _, _ => false
  | _+1, t, .stop node => run d 3 pg (leaf11 d t) t.req depth I node
  | k+1, t, .pick v cs => v < d.m && !t.seen.testBit v && sub (t.avail &&& d.inc v) (keys cs) &&
    cs.all (fun (e,child) => inspect d pg depth I k (select d t e) child)

lemma inspect_sound {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)}
    (hl : Layers L C 3) (hp : Packets L C B W 3) {pg : Program} {depth I k : ℕ} (up : Upper d L C I)
    {t : State} (lv : Live d L C B W t) {tree : Bundle} (h : inspect d pg depth I k t tree) : LocalOK L C B := by
  induction k generalizing t tree with
  | zero => contradiction
  | succ k ih =>
    cases tree with
    | stop node =>
      apply run_sound g hl lv.lo (up := up) (h := h); intro J up' hscore
      dsimp only [leaf11] at hscore
      split at hscore
      next a b c eq =>
        have hd := lv.nodup; rw [eq] at hd
        have hb := lv.chosen; rw [eq] at hb
        have ha' := hb a (by simp); have hb' := hb b (by simp); have hc' := hb c (by simp)
        apply score11_sound g hl up' ha'.1 hb'.1 hc'.1 hd _ hscore
        symm; apply eq_of_subset_of_card_le
        · intro x hx; simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> first | exact ha'.2 | exact hb'.2 | exact hc'.2
        · rw [hp.size]; have hlen := List.toFinset_card_of_nodup hd
          simpa using hlen.ge
      next => contradiction
    | pick v cs =>
      simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at h
      obtain ⟨⟨⟨hv,hn⟩,hk⟩,hall⟩ := h
      let x : Fin d.m := ⟨v,hv⟩
      have hnot : x ∉ W := fun hx => by simpa [hn,x] using lv.seenW _ hx
      have hx : x ∈ W ∪ B.biUnion id := hp.cover ▸ mem_univ x
      obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp ((mem_union.mp hx).resolve_left hnot)
      obtain ⟨i,hi,rfl⟩ := cell_surj g (Or.inr (hl.triples _ (hp.old hb)))
      have fresh : cell d i ∉ t.blocks.map (cell d) := by
        rintro he; obtain ⟨j,hj,eq⟩ := List.mem_map.mp he
        have hh := lv.seenB _ hj x (eq ▸ hxb); simp [x,hn] at hh
      have avail := lv.avail i hi hb fresh
      have hv' : has (d.inc v) i := by rw [g.inc _ hv,has_mask]; exact ⟨hi,mem_cell.mp hxb⟩
      obtain ⟨child,hchild⟩ := mem_keys (sub_has hk (has_and.mpr ⟨avail,hv'⟩))
      exact ih (select_live g hl hp lv hi hb fresh) (hall _ hchild)

/-- Driver for one particular missing pair. -/
def checkW (d : Book) (pg : Program) (depth w : ℕ) (tree : Bundle) : Bool :=
  inspect d pg depth (d.top &&& (d.row w).keep) 4 (start d w) tree

lemma packets_bound {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)}
    (hl : Layers L C 3) (hp : Packets L C B W 3) {pg : Program} {depth : ℕ}
    {cs : List (ℕ × Bundle)} (covered : sub d.link (keys cs))
    (checked : ∀ c ∈ cs, checkW d pg depth c.1 c.2) : LocalOK L C B := by
  obtain ⟨w,hw,eq⟩ := cell_surj g (Or.inl hp.pair)
  have hh := hp.pair; rw [← eq,cell_size g hw] at hh
  have hwl : linkAt d w := by split at hh <;> simp_all
  have hm : ¬Present d L C w := by simpa [Present,hwl,eq] using hp.missing
  have up : Upper d L C d.top := fun i hi _ => by rw [g.top]; exact has_mask.mpr ⟨hi,rfl⟩
  have hw' : has d.link w := by rw [g.link]; exact has_mask.mpr ⟨hw,hwl⟩
  obtain ⟨tr,htr⟩ := mem_keys (sub_has covered hw')
  exact inspect_sound g hl hp (cut_upper g hl up hw hm) (start_live g hl hp hw hwl eq) (checked (w,tr) htr)

end Erdos1020.Triples.Cert

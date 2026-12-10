import Submission.TripleCertBits

/-! Soundness interface for a table of sorted triples. A row ending in `m`
represents a pair in the link; otherwise it represents a core triple. -/
namespace Erdos1020.Triples.Cert
open Finset Shift

structure Row where
  x : ℕ
  y : ℕ
  z : ℕ
  pts : ℕ
  keep : ℕ
  hit : ℕ
  deriving Inhabited

structure Book where
  m : ℕ
  n : ℕ
  top : ℕ
  link : ℕ
  core : ℕ
  row : ℕ → Row
  inc : ℕ → ℕ

def below (r q : Row) : Bool := r.x ≤ q.x && r.y ≤ q.y && r.z ≤ q.z

def coords (m : ℕ) (r : Row) : ℕ := (1 <<< r.x) ||| (1 <<< r.y) |||
  (if r.z = m then 0 else 1 <<< r.z)

def cell (d : Book) (i : ℕ) : Finset (Fin d.m) := univ.filter (fun j => (d.row i).pts.testBit j.val)
@[simp] theorem mem_cell {d : Book} {i : ℕ} {j : Fin d.m} : j ∈ cell d i ↔ (d.row i).pts.testBit j.val := by simp [cell]

def linkAt (d : Book) (i : ℕ) : Bool := (d.row i).z == d.m

/-- Three threshold tables and a packed inverse lookup witness. Checking the
threshold tables column by column avoids a quadratic table of cones. -/
structure Columns where
  gx : ℕ → ℕ
  gy : ℕ → ℕ
  gz : ℕ → ℕ
  inv : ℕ

def rowOK (d : Book) (t : Columns) (i : ℕ) : Bool :=
  let r := d.row i
  decide (r.x < r.y ∧ r.y < r.z ∧ r.z ≤ d.m ∧ r.pts = coords d.m r ∧ r.pts < 2^d.m ∧
    r.keep = d.top ^^^ (t.gx r.x &&& t.gy r.y &&& t.gz r.z) ∧
    r.hit = d.inc r.x ||| d.inc r.y ||| (if r.z = d.m then 0 else d.inc r.z) ∧
    (t.inv >>> (8*r.pts)) % 256 = i)

def colOK (d : Book) (t : Columns) (v : ℕ) : Bool := decide (
  t.gx v = mask d.n (fun j => v ≤ (d.row j).x) ∧
  t.gy v = mask d.n (fun j => v ≤ (d.row j).y) ∧
  t.gz v = mask d.n (fun j => v ≤ (d.row j).z) ∧
  d.inc v = mask d.n (fun j => (d.row j).pts.testBit v))

def bookOK (d : Book) (t : Columns) : Bool := decide (
  d.n < 255 ∧ d.n = d.m.choose 2 + d.m.choose 3 ∧ d.top = mask d.n (fun _ => true) ∧
  d.link = mask d.n (linkAt d) ∧ d.core = mask d.n (fun i => !linkAt d i) ∧
  allN (rowOK d t) d.n ∧ allN (colOK d t) (d.m+1))

structure Good (d : Book) : Prop where
  small : d.n < 255
  size : d.n = d.m.choose 2 + d.m.choose 3
  top : d.top = mask d.n (fun _ => true)
  link : d.link = mask d.n (linkAt d)
  core : d.core = mask d.n (fun i => !linkAt d i)
  xy : ∀ i < d.n, (d.row i).x < (d.row i).y
  yz : ∀ i < d.n, (d.row i).y < (d.row i).z
  zm : ∀ i < d.n, (d.row i).z ≤ d.m
  coord : ∀ i < d.n, (d.row i).pts = coords d.m (d.row i)
  bound : ∀ i < d.n, (d.row i).pts < 2^d.m
  keep : ∀ i < d.n, ∀ j < d.n, has (d.row i).keep j ↔ ¬below (d.row i) (d.row j)
  hit : ∀ i < d.n, ∀ j < d.n, has (d.row i).hit j ↔ (d.row i).pts &&& (d.row j).pts ≠ 0
  inj : ∀ i < d.n, ∀ j < d.n, (d.row i).pts = (d.row j).pts → i = j
  inc : ∀ v < d.m, d.inc v = mask d.n (fun i => (d.row i).pts.testBit v)

private lemma meet_coords (m u : ℕ) (r : Row) : coords m r &&& u ≠ 0 ↔
    u.testBit r.x ∨ u.testBit r.y ∨ r.z ≠ m ∧ u.testBit r.z := by
  by_cases h : r.z = m <;> cases hx : u.testBit r.x <;> cases hy : u.testBit r.y <;>
    cases hz : u.testBit r.z <;> simp_all [coords, Nat.and_or_distrib_right, Nat.or_eq_zero_iff,
      Nat.shiftLeft_eq, Nat.two_pow_and]

lemma good_of_check {d : Book} {t : Columns} (h : bookOK d t) : Good d := by
  obtain ⟨hs,hn,ht,hl,hc,hr,hv⟩ := of_decide_eq_true h
  have rr (i : ℕ) (hi : i < d.n) := of_decide_eq_true (of_allN hr hi : rowOK d t i)
  have cc (v : ℕ) (hv' : v ≤ d.m) := of_decide_eq_true (of_allN hv (Nat.lt_succ_of_le hv') : colOK d t v)
  refine ⟨hs,hn,ht,hl,hc,fun i hi => (rr i hi).1, fun i hi => (rr i hi).2.1,
    fun i hi => (rr i hi).2.2.1, fun i hi => (rr i hi).2.2.2.1, fun i hi => (rr i hi).2.2.2.2.1, ?_,?_,?_,
    fun v hv' => (cc _ hv'.le).2.2.2⟩
  · intro i hi j hj
    obtain ⟨hxy,hyz,hzm,_,_,hk,_,_⟩ := rr i hi
    have ht' : has d.top j := by rw [ht,has_mask]; exact ⟨hj,rfl⟩
    have compl (y : ℕ) : has (d.top ^^^ y) j ↔ ¬has y j := by
      simp [has, show d.top.testBit (8*j) = true from ht']
    rw [hk,compl,has_and,has_and,(cc _ (hxy.trans_le (hyz.trans_le hzm).le).le).1,
      (cc _ (hyz.trans_le hzm).le).2.1,(cc _ hzm).2.2.1]
    simp [below, hj]
  · intro i hi j hj
    obtain ⟨hxy,hyz,hzm,eq,_,_,hh,_⟩ := rr i hi
    have inc (v : ℕ) (hle : v ≤ d.m) : has (d.inc v) j ↔ (d.row j).pts.testBit v := by
      rw [(cc _ hle).2.2.2,has_mask]; simp [hj]
    rw [hh,eq,meet_coords,has_or,has_or,inc _ (hxy.trans (hyz.trans_le hzm)).le,inc _ (hyz.trans_le hzm).le]
    by_cases hz : (d.row i).z = d.m <;> simp [hz,inc _ hzm,or_assoc]
  · intro i hi j hj heq
    have inv (k : ℕ) (hk : k < d.n) : (t.inv >>> (8*(d.row k).pts)) % 256 = k := (rr k hk).2.2.2.2.2.2.2
    rw [← inv i hi, heq, inv j hj]

private lemma singletonBit (a b : ℕ) : (1 <<< a : ℕ).testBit b = decide (a = b) := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

lemma cell_pair {d : Book} (g : Good d) {i : ℕ} (hi : i < d.n) (hl : linkAt d i) :
    ∃ x y : Fin d.m, x.val = (d.row i).x ∧ y.val = (d.row i).y ∧ x < y ∧ cell d i = {x,y} := by
  have h1 := g.xy _ hi; have h2 := g.yz _ hi; have h3 := g.zm _ hi
  have eq : (d.row i).z = d.m := beq_iff_eq.mp hl
  refine ⟨⟨(d.row i).x,h1.trans (h2.trans_le h3)⟩,⟨(d.row i).y,h2.trans_le h3⟩,rfl,rfl,h1,?_⟩
  ext j; rw [mem_cell, g.coord _ hi]; simp only [coords, if_pos eq, Nat.or_zero, Nat.testBit_or, singletonBit, Bool.or_eq_true, decide_eq_true_eq, mem_insert, mem_singleton, Fin.ext_iff]; grind

lemma cell_triple {d : Book} (g : Good d) {i : ℕ} (hi : i < d.n) (hl : ¬linkAt d i) :
    ∃ x y z : Fin d.m, x.val = (d.row i).x ∧ y.val = (d.row i).y ∧ z.val = (d.row i).z ∧
    x < y ∧ y < z ∧ cell d i = {x,y,z} := by
  have h1 := g.xy _ hi; have h2 := g.yz _ hi; have h3 := g.zm _ hi
  have ne : (d.row i).z ≠ d.m := by simpa [linkAt] using hl
  refine ⟨⟨(d.row i).x,h1.trans (h2.trans_le h3)⟩,⟨(d.row i).y,h2.trans_le h3⟩,⟨(d.row i).z,lt_of_le_of_ne h3 ne⟩,rfl,rfl,rfl,h1,h2,?_⟩
  ext j; rw [mem_cell, g.coord _ hi]; simp only [coords, if_neg ne, Nat.testBit_or, singletonBit, Bool.or_eq_true, decide_eq_true_eq, mem_insert, mem_singleton, Fin.ext_iff]; grind

lemma cell_size {d : Book} (g : Good d) {i : ℕ} (hi : i < d.n) :
    (cell d i).card = if linkAt d i then 2 else 3 := by
  by_cases h : linkAt d i
  · obtain ⟨x,y,_,_,lt',eq⟩ := cell_pair g hi h
    simp [h,eq,lt'.ne]
  · obtain ⟨x,y,z,_,_,_,hxy,hyz,eq⟩ := cell_triple g hi h
    simp [h,eq,hxy.ne,hyz.ne,(hxy.trans hyz).ne]

lemma cell_inj {d : Book} (g : Good d) {i j : ℕ} (hi : i < d.n) (hj : j < d.n)
    (he : cell d i = cell d j) : i = j := by
  apply g.inj _ hi _ hj; apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < d.m
  · have h : (⟨k,hk⟩ : Fin d.m) ∈ cell d i ↔ ⟨k,hk⟩ ∈ cell d j := by rw [he]
    simpa using h
  · have hh : 2^d.m ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((g.bound _ hi).trans_le hh),
      Nat.testBit_lt_two_pow ((g.bound _ hj).trans_le hh)]

lemma cell_surj {d : Book} (g : Good d) {e : Finset (Fin d.m)} (h : e.card = 2 ∨ e.card = 3) :
    ∃ i < d.n, cell d i = e := by
  let S := (range d.n).image (cell d)
  have sub' : S ⊆ Trace.layer d.m 2 ∪ Trace.layer d.m 3 := by
    intro e he; obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    simp [cell_size g (mem_range.mp hi)]
  have hc : S.card = d.n := by
    rw [card_image_of_injOn (by intro i hi j hj he; exact cell_inj g (mem_range.mp hi) (mem_range.mp hj) he), card_range]
  have eq := eq_of_subset_of_card_le sub' (by
    rw [hc,g.size]; exact (card_union_le ..).trans (by simp))
  have hh : e ∈ S := by rw [eq]; simpa using h
  simpa [S] using hh

/-- Membership at one index of the augmented triple ideal. -/
def Present (d : Book) (L C : Family d.m) (i : ℕ) : Prop :=
  if linkAt d i then cell d i ∈ L else cell d i ∈ C

def Upper (d : Book) (L C : Family d.m) (I : ℕ) : Prop := ∀ i < d.n, Present d L C i → has I i

def Lower (d : Book) (L C : Family d.m) (R : ℕ) : Prop :=
  ∀ j, R.testBit j → ∃ i < d.n, 8*i = j ∧ Present d L C i

lemma interval_sub {d : Book} {L C : Family d.m} {R I : ℕ}
    (lo : Lower d L C R) (up : Upper d L C I) : sub R I := by
  apply sub_iff.mpr; intro j hj; obtain ⟨i,hi,rfl,hp⟩ := lo j hj; exact up _ hi hp

private lemma lower_one {m : ℕ} {F : Family m} (hs : IsShifted F) {i j : Fin m}
    {e : Finset (Fin m)} (hij : i ≤ j) (hi : i ∉ e) (hj : j ∉ e) (h : insert j e ∈ F) : insert i e ∈ F := by
  obtain lt' | rfl := hij.lt_or_eq
  · simpa [hj] using hs h lt' (mem_insert_self _ _) (by simp [lt'.ne,hi])
  · exact h

private lemma lower_pair {m : ℕ} {F : Family m} (hs : IsShifted F) {a b x y : Fin m}
    (hab : a < b) (hxy : x < y) (h₁ : a ≤ x) (h₂ : b ≤ y) (h : {x,y} ∈ F) : {a,b} ∈ F := by
  have h' : {a,y} ∈ F := lower_one hs h₁ (by simp [(hab.trans_le h₂).ne]) (by simp [hxy.ne]) h
  rw [pair_comm] at h' ⊢
  exact lower_one hs h₂ (by simp [hab.ne']) (by simp [(hab.trans_le h₂).ne']) h'

private lemma lower_triple {m : ℕ} {F : Family m} (hs : IsShifted F) {a b c x y z : Fin m}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z) (h₁ : a ≤ x) (h₂ : b ≤ y) (h₃ : c ≤ z)
    (h : {x,y,z} ∈ F) : {a,b,c} ∈ F := by
  have hay := h₁.trans_lt hxy; have haz := hay.trans hyz; have hbz := hbc.trans_le h₃
  have h' : {a,y,z} ∈ F := lower_one hs h₁ (by simp [hay.ne,haz.ne]) (by simp [hxy.ne,(hxy.trans hyz).ne]) h
  rw [insert_comm] at h'
  have h'' : {b,a,z} ∈ F := lower_one hs h₂ (by simp [hab.ne',hbz.ne]) (by simp [hay.ne',hyz.ne]) h'
  have h0 : insert z {a,b} ∈ F := by simpa only [insert_comm, pair_comm] using h''
  have h1 : insert c {a,b} ∈ F := lower_one hs h₃ (by simp [hbc.ne',(hab.trans hbc).ne']) (by simp [haz.ne',hbz.ne']) h0
  convert h1 using 1; ext; simp; tauto

lemma lower_present {d : Book} (g : Good d) {i j : ℕ} (hi : i < d.n) (hj : j < d.n)
    {L C : Family d.m} {s : ℕ} (hl : Layers L C s) (le : below (d.row i) (d.row j))
    (hp : Present d L C j) : Present d L C i := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq] at le
  by_cases hjl : linkAt d j
  · obtain ⟨x,y,hx,hy,hxy,eq⟩ := cell_pair g hj hjl
    simp [Present,hjl,eq] at hp
    by_cases hil : linkAt d i
    · obtain ⟨a,b,ha,hb,hab,eq'⟩ := cell_pair g hi hil
      simpa [Present,hil,eq'] using lower_pair hl.shiftL hab hxy
        (show a.val ≤ x.val by simpa [ha,hx] using le.1.1)
        (show b.val ≤ y.val by simpa [hb,hy] using le.1.2) hp
    · obtain ⟨a,b,c,ha,hb,hc,hab,hbc,eq'⟩ := cell_triple g hi hil
      have h' := lower_pair hl.shiftL hab hxy
        (show a.val ≤ x.val by simpa [ha,hx] using le.1.1)
        (show b.val ≤ y.val by simpa [hb,hy] using le.1.2) hp
      simp only [Present,if_neg hil]; apply hl.extend _ h' _
      · simp [eq']
      · simp [cell_size g hi,hil]
  · obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,eq⟩ := cell_triple g hj hjl
    have hil : ¬linkAt d i := by
      simp only [linkAt, beq_iff_eq] at hjl ⊢; have := g.zm j hj; omega
    obtain ⟨a,b,c,ha,hb,hc,hab,hbc,eq'⟩ := cell_triple g hi hil
    simp [Present,hjl,eq] at hp; simp [Present,hil,eq']
    exact lower_triple hl.shiftC hab hbc hxy hyz (show a.val ≤ x.val by simpa [ha,hx] using le.1.1)
      (show b.val ≤ y.val by simpa [hb,hy] using le.1.2) (show c.val ≤ z.val by simpa [hc,hz] using le.2) hp

lemma cut_upper {d : Book} (g : Good d) {L C : Family d.m} {s I k : ℕ} (hl : Layers L C s)
    (up : Upper d L C I) (hk : k < d.n) (hn : ¬Present d L C k) : Upper d L C (I &&& (d.row k).keep) := by
  intro j hj hp; apply has_and.mpr; refine ⟨up _ hj hp,?_⟩
  exact (g.keep _ hk _ hj).2 (fun h => hn (lower_present g hk hj hl h hp))

end Erdos1020.Triples.Cert

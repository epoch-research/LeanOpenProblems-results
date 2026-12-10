import Submission.QuadMixedScan
import Submission.QuadMixedCounts

/-! Symbolic packet choices by vertex prices. At a fixed upper envelope the
mixed-width surplus decomposes into a bank and three independent block costs
(inclusion-exclusion). Lower-bound a block's cost by the sum of four vertex
prices. Any block not certified by the prices must pass a two-block scan. -/
namespace Erdos1020.Blocks.Mixed
open Finset

structure Place (d : Book) (w a b c : ℕ) : Prop where
  aw : a < d.n
  bw : b < d.n
  cw : c < d.n
  la : ¬linkAt d a
  lb : ¬linkAt d b
  lc : ¬linkAt d c
  wa : Disjoint (cell d w) (cell d a)
  wb : Disjoint (cell d w) (cell d b)
  wc : Disjoint (cell d w) (cell d c)
  ab : Disjoint (cell d a) (cell d b)
  ac : Disjoint (cell d a) (cell d c)
  bc : Disjoint (cell d b) (cell d c)
  cover : cell d w ∪ cell d a ∪ cell d b ∪ cell d c = univ

lemma Place.rotate {d : Book} {w a b c : ℕ} (p : Place d w a b c) : Place d w b c a :=
  ⟨p.bw,p.cw,p.aw,p.lb,p.lc,p.la,p.wb,p.wc,p.wa,p.bc,p.ab.symm,p.ac.symm,
    (show cell d w ∪ cell d b ∪ cell d c ∪ cell d a = cell d w ∪ cell d a ∪ cell d b ∪ cell d c by ac_rfl).trans p.cover⟩

lemma place_of_legal {d : Book} (g : Good d) (hm : d.m = 15) {w a b c : ℕ} (h : legal d 3 [w,a,b,c]) : Place d w a b c := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hw,lw⟩,_⟩,hh⟩,dis⟩ := h
  obtain ⟨ha,la⟩ := hh a (by simp); obtain ⟨hb,lb⟩ := hh b (by simp); obtain ⟨hc,lc⟩ := hh c (by simp)
  have wa := (cells_disjoint g hw).2 (dis.1 a (by simp)); have wb := (cells_disjoint g hw).2 (dis.1 b (by simp)); have wc := (cells_disjoint g hw).2 (dis.1 c (by simp))
  have ab := (cells_disjoint g ha).2 (dis.2.1 b (by simp)); have ac := (cells_disjoint g ha).2 (dis.2.1 c (by simp)); have bc := (cells_disjoint g hb).2 (dis.2.2.1 c rfl)
  refine ⟨ha,hb,hc,by simp [la],by simp [lb],by simp [lc],wa,wb,wc,ab,ac,bc,?_⟩
  apply eq_univ_of_card; rw [card_union_of_disjoint (by simp [wc,ac,bc]),card_union_of_disjoint (by simp [wb,ab]),card_union_of_disjoint wa]
  simp [cell_size g hw,cell_size g ha,cell_size g hb,cell_size g hc,lw,la,lb,lc,hm]

lemma Place.tail {d : Book} (g : Good d) {w a b c : ℕ} (p : Place d w a b c) (hw : w < d.n) :
    ((2^d.m-1) ^^^ (d.row w).pts) ^^^ (d.row a).pts = (d.row b).pts ||| (d.row c).pts := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < d.m
  · let v : Fin d.m := ⟨j,hj⟩
    have hv : v ∈ cell d w ∪ cell d a ∪ cell d b ∪ cell d c := p.cover ▸ mem_univ v
    have atv {A B : Finset (Fin d.m)} (h : Disjoint A B) : v ∈ A → v ∉ B := fun ha hb => disjoint_left.mp h ha hb
    have h1 := atv p.wa; have h2 := atv p.wb; have h3 := atv p.wc; have h4 := atv p.ab; have h5 := atv p.ac
    simp only [mem_union,mem_cell,v] at hv h1 h2 h3 h4 h5
    cases x : (d.row w).pts.testBit j <;> cases y : (d.row a).pts.testBit j <;> cases z : (d.row b).pts.testBit j <;> cases t : (d.row c).pts.testBit j <;> simp [x,y,z,t,hj] at hv h1 h2 h3 h4 h5 ⊢
  · have bd (i : ℕ) (hi : i < d.n) := Nat.testBit_lt_two_pow ((g.bound _ hi).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hj)))
    simp [hj,bd _ hw,bd _ p.aw,bd _ p.bw,bd _ p.cw]

lemma Place.exact {d : Book} (g : Good d) {F w a b c : ℕ} (p : Place d w a b c) (hF : sub F d.top) :
    Exact ⟨mass F d.top, (Profile d F w a).1 + (Profile d F w b).1 + (Profile d F w c).1,
      (Profile d F w a).2 + (Profile d F w b).2 + (Profile d F w c).2, mass F (within d (d.row w).pts),
      mass F (layers3 d a b c).2.1, mass F (layers3 d a b c).2.2⟩ := by
  have inside' {a b c} (r : Place d w a b c) {i : ℕ} (hi : i < d.n) := inside_iff g hi r.bw r.cw r.cover r.wb r.wc r.ab r.ac
  apply exact_count g hF (fun _ hi => inside' p hi) (fun _ hi => inside' p.rotate hi) (fun _ hi => inside' p.rotate.rotate hi)
  intro i hi; rw [has_within g hi,has_hit g p.aw hi,has_hit g p.bw hi,has_hit g p.cw hi]; simp only [not_not,← mem_cell,disjoint_left]
  have allv (x : Fin d.m) : x ∈ cell d w ∨ x ∈ cell d a ∨ x ∈ cell d b ∨ x ∈ cell d c := by
    have hx := p.cover ▸ mem_univ x; simpa only [mem_union,or_assoc] using (hx : x ∈ cell d w ∪ cell d a ∪ cell d b ∪ cell d c)
  have h1 := disjoint_left.mp p.wa; have h2 := disjoint_left.mp p.wb; have h3 := disjoint_left.mp p.wc
  grind

abbrev Price := ℕ → ℤ

def cellPrice (d : Book) (v : Price) (i : ℕ) := let r := d.row i; v r.x + v r.y + v r.z + (if linkAt d i then 0 else v r.t)
def sumP (p : Price) : ℕ → ℤ
  | 0 => 0
  | k+1 => p k + sumP p k

lemma sumP_eq (p : Price) (m : ℕ) : sumP p m = ∑ i : Fin m, p i := by
  induction m with
  | zero => simp [sumP]
  | succ m ih => simp [sumP, Fin.sum_univ_castSucc,ih,add_comm]

lemma cellPrice_eq {d : Book} (g : Good d) (p : Price) {i : ℕ} (hi : i < d.n) : cellPrice d p i = ∑ v ∈ cell d i,p v := by
  by_cases h : linkAt d i
  · obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,eq⟩ := cell_triple g hi h
    simp [cellPrice,h,eq,← hx,← hy,← hz,hxy.ne,hyz.ne,(hxy.trans hyz).ne,add_assoc]
  · obtain ⟨x,y,z,t,hx,hy,hz,ht,hxy,hyz,hzt,eq⟩ := cell_quad g hi h
    simp [cellPrice,h,eq,← hx,← hy,← hz,← ht,hxy.ne,hyz.ne,hzt.ne,(hxy.trans hyz).ne,(hyz.trans hzt).ne,((hxy.trans hyz).trans hzt).ne,add_assoc]

lemma Place.total {d : Book} (g : Good d) {w a b c : ℕ} (r : Place d w a b c) (hw : w < d.n) (p : Price) :
    sumP p d.m - cellPrice d p w = cellPrice d p a + cellPrice d p b + cellPrice d p c := by
  rw [sumP_eq,cellPrice_eq g p hw,cellPrice_eq g p r.aw,cellPrice_eq g p r.bw,cellPrice_eq g p r.cw,← r.cover,
    sum_union (by simp [r.wc,r.ac,r.bc]),sum_union (by simp [r.wb,r.ab]),sum_union r.wa]; ring

def topCoef (q : ℕ) : ℤ := 50*162-(q:ℤ)*153
def lowCoef (q : ℕ) : ℤ := q*37

/-- Fixed-point prices. The scale affects efficiency, not soundness. -/
def bank (d : Book) (w L G q : ℕ) : ℤ :=
  let X := topCoef q; let Y := lowCoef q; let ww := within d (d.row w).pts
  720720*(1850*((mass G d.top:ℤ)-mass G ww)-X*mass L d.top+(X-3*Y)*mass L ww)
def cost (q : ℕ) (la li ga gi : ℕ) : ℤ :=
  let X := topCoef q; let Y := lowCoef q
  720720*(1850*((gi:ℤ)-ga)+(X-Y)*la-(X-2*Y)*li)

def funded (d : Book) (q : ℕ) (p : Price) (w L G : ℕ) : Bool := 0 ≤ bank d w L G q + (sumP p d.m-cellPrice d p w)
def pays (d : Book) (q : ℕ) (p : Price) (w L G a : ℕ) : Bool :=
  let l := Profile d L w a; let g := Profile d G w a
  cellPrice d p a ≤ cost q l.1 l.2 g.1 g.2

lemma pay_endpoint {d : Book} (g : Good d) {L G w a b c q : ℕ} (r : Place d w a b c) (hw : w < d.n)
    (hL : sub L d.top) (hG : sub G d.top) (hq : q = 27 ∨ q = 28) {p : Price}
    (budget : funded d q p w L G) (ha : pays d q p w L G a) (hb : pays d q p w L G b) (hc : pays d q p w L G c) :
    (50*162-q*153)*mass L (layers3 d a b c).2.2 + (q*37)*mass L (layers3 d a b c).2.1 ≤ 1850*mass G (layers3 d a b c).2.2 := by
  have eL := r.exact g hL; have eG := r.exact g hG
  simp only [Exact] at eL eG
  simp only [pays,funded,decide_eq_true_eq,cost,bank,r.total g hw p,topCoef,lowCoef] at ha hb hc budget
  rcases hq with rfl|rfl <;> norm_num at ha hb hc budget ⊢ <;> omega

def checkPrice (d : Book) (k : ℕ) (inv : ℕ → ℕ) (p u : Price) (w I : ℕ) :=
  let L := d.link &&& I; let G := d.core &&& (d.top ^^^ I); let A := choices d I w; let S := (2^d.m-1) ^^^ (d.row w).pts
  funded d 27 p w L G && funded d 28 u w L G && scan (fun a =>
    (pays d 27 p w L G a && pays d 28 u w L G a) || lastTwo d k inv I A S a) k 0 A

lemma checkPrice_ok {d : Book} (g : Good d) {k : ℕ} (hk : d.n ≤ 2^k) {inv : ℕ → ℕ}
    (hinv : ∀ i < d.n, inv (d.row i).pts = i) {bx : Box} (hw : bx.w < d.n) (hm : d.m = 15) {p u : Price}
    (h : checkPrice d k inv p u bx.w (cap d bx.exclude)) : BoxOK d bx := by
  intro a b c ha hb hc leg hA hB hC
  let I := cap d bx.exclude; let w := bx.w; let A := choices d I w; let L := d.link &&& I; let G := d.core &&& (d.top ^^^ I)
  change line d I a b c
  have r := place_of_legal g hm leg
  have all' {a : ℕ} (ha : a < d.n) (oa : has I a) (la : ¬linkAt d a) (wa : Disjoint (cell d w) (cell d a)) : has A a :=
    mem_options g ha hw oa la ((cells_disjoint g hw).1 wa)
  have oa := all' ha hA r.la r.wa; have ob := all' hb hB r.lb r.wb; have oc := all' hc hC r.lc r.wc
  obtain ⟨⟨f₁,f₂⟩,hs⟩ := show (funded d 27 p w L G ∧ funded d 28 u w L G) ∧ _ from by
    simpa only [checkPrice,Bool.and_eq_true] using h
  have fetch {x : ℕ} (hx : x < d.n) (ox : has A x) := scan_sound hs (hx.trans_le hk) ox
  have rescue {a b c : ℕ} (r : Place d w a b c) (ob : has A b) (oc : has A c)
      (hh : lastTwo d k inv I A ((2^d.m-1) ^^^ (d.row w).pts) a) : line d I a b c :=
    eval_pair g hk hinv hh r.aw r.bw r.cw ((cells_disjoint g r.aw).1 r.ab) ((cells_disjoint g r.aw).1 r.ac)
      ((cells_disjoint g r.bw).1 r.bc) ob oc (nonzero_pts g r.bw r.lb) (r.tail g hw)
  have xa := fetch ha oa; have xb := fetch hb ob; have xc := fetch hc oc
  simp only [Nat.zero_add,Bool.or_eq_true,Bool.and_eq_true] at xa xb xc
  rcases xa with pa|ra; swap; exact rescue r ob oc ra
  rcases xb with pb|rb; swap; rw [line_cycle]; exact rescue r.rotate oc oa rb
  rcases xc with pc|rc; swap; rw [line_cycle,line_cycle]; exact rescue r.rotate.rotate oa ob rc
  have hL : sub L d.top := sub_and_left (link_sub g); have hG : sub G d.top := sub_and_left (core_sub g)
  have e1 := pay_endpoint g r hw hL hG (q:=27) (Or.inl rfl) f₁ pa.1 pb.1 pc.1
  have e2 := pay_endpoint g r hw hL hG (q:=28) (Or.inr rfl) f₂ pa.2 pb.2 pc.2
  have reorder (x y z : ℕ) : x &&& y &&& z = x &&& z &&& y := by ac_rfl
  simp only [line,score,decide_eq_true_eq,Checks,show ¬(3:ℕ)=2 by decide,if_false]
  simpa only [mass,L,G,reorder d.link _ I,reorder d.core _ (d.top ^^^ I)] using And.intro e1 e2

end Erdos1020.Blocks.Mixed

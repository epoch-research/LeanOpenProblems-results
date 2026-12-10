import Submission.QuadMixedForest

/-! Universal packet test in a terminal envelope. Split the catalogue mask in
halves, skipping empty ranges. Anchor two successive blocks on uncovered
vertices; the last block is a lookup on the remaining vertex mask. -/
namespace Erdos1020.Blocks.Mixed
open Finset

def scan (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,j,x => x==0 || f j
  | k+1,j,x => x==0 || let step := 1 <<< k; let bit := 16*step
                       scan f k j (x % (1 <<< bit)) && scan f k (j+step) (x >>> bit)

lemma scan_sound {f : ℕ → Bool} {k j x i : ℕ} (h : scan f k j x) (hi : i < 2^k) (hx : has x i) : f (j+i) := by
  induction k generalizing j x i with
  | zero => have : i = 0 := by simpa using hi
            subst i; simpa [scan, show x ≠ 0 by rintro rfl; exact has_zero hx] using h
  | succ k ih =>
    have nx : x ≠ 0 := by rintro rfl; exact has_zero hx
    simp only [scan,beq_eq_false_iff_ne.mpr nx,Bool.false_or,Bool.and_eq_true,Nat.shiftLeft_eq,one_mul] at h
    by_cases hlow : i < 2^k
    · exact ih h.1 hlow (by simpa [has,Nat.testBit_mod_two_pow,hlow] using hx)
    · have hh : i-2^k < 2^k := by rw [pow_succ] at hi; omega
      have hh' : has (x >>> (16*2^k)) (i-2^k) := by
        simpa only [has,Nat.testBit_shiftRight,show 16*2^k + 16*(i-2^k) = 16*i by omega] using hx
      simpa only [show j+2^k+(i-2^k) = j+i by omega] using ih h.2 hh hh'

def line (d : Book) (I a b c : ℕ) := let p := layers3 d a b c; score d 3 I p.2.1 p.2.2

private lemma flip (d : Book) (I a b c : ℕ) : line d I a b c = line d I b a c := by simp only [line,layers3,minus]; ac_rfl
lemma line_cycle (d : Book) (I a b c : ℕ) : line d I a b c = line d I b c a := by simp only [line,layers3,minus]; ac_rfl

/-- All bit masks in `choices` are on catalogue indices. `free` and the
argument to the inverse table, in contrast, are masks on actual vertices. -/
def choices (d : Book) (I w : ℕ) := I &&& minus d d.core (d.row w).hit

def lastTwo (d : Book) (k : ℕ) (inv : ℕ → ℕ) (I A S a : ℕ) :=
  let free := S ^^^ (d.row a).pts; let av := minus d A (d.row a).hit
  scan (fun b => let c := inv (free ^^^ (d.row b).pts); !has av c || line d I a b c) k 0 (av &&& d.inc free.log2)

def universal (d : Book) (k : ℕ) (inv : ℕ → ℕ) (w I : ℕ) : Bool :=
  (I &&& d.link == 0) ||
  let S := (2^d.m-1) ^^^ (d.row w).pts; let A := choices d I w
  scan (lastTwo d k inv I A S) k 0 (A &&& d.inc S.log2)

private lemma choose_anchor {d : Book} (g : Good d) {a b : ℕ} (ha : a < d.n) (hb : b < d.n)
    {v : ℕ} (hv : v < d.m) (h : ((d.row a).pts ||| (d.row b).pts).testBit v) :
    has (d.inc v) a ∨ has (d.inc v) b := by rw [g.inc _ hv]; simpa [ha,hb] using h

lemma nonzero_pts {d : Book} (g : Good d) {a : ℕ} (ha : a < d.n) (hh : ¬linkAt d a) : (d.row a).pts ≠ 0 := by
  intro hz; have hc := cell_size g ha; rw [if_neg hh] at hc
  have hem : cell d a = ∅ := by ext; simp [hz]
  rw [hem] at hc; contradiction

lemma mem_options {d : Book} (g : Good d) {I w i : ℕ} (hi : i < d.n) (hw : w < d.n)
    (h : has I i) (hc : ¬linkAt d i) (dis : (d.row w).pts &&& (d.row i).pts = 0) : has (choices d I w) i := by
  rw [choices,has_and,has_minus g hi,g.core,has_mask,g.hit _ hw _ hi]; simp [h,hi,hc,dis]

lemma eval_pair {d : Book} (g : Good d) {k : ℕ} (hk : d.n ≤ 2^k) {inv : ℕ → ℕ}
    (hinv : ∀ i < d.n, inv (d.row i).pts = i) {I A S a b c : ℕ} (h : lastTwo d k inv I A S a)
    (ha : a < d.n) (hb : b < d.n) (hc : c < d.n) (ab : (d.row a).pts &&& (d.row b).pts = 0)
    (ac : (d.row a).pts &&& (d.row c).pts = 0) (bc : (d.row b).pts &&& (d.row c).pts = 0)
    (vb : has A b) (vc : has A c) (nz : (d.row b).pts ≠ 0)
    (hs : S ^^^ (d.row a).pts = (d.row b).pts ||| (d.row c).pts) : line d I a b c := by
  let F := (d.row b).pts ||| (d.row c).pts
  have ne : F ≠ 0 := by simp [F,Nat.or_eq_zero_iff,nz]
  have bit := Nat.testBit_log2 ne
  have bd : F < 2^d.m := Nat.or_lt_two_pow (g.bound _ hb) (g.bound _ hc)
  have hv : F.log2 < d.m := (Nat.log2_lt ne).mpr bd
  have ob : has (minus d A (d.row a).hit) b := (has_minus g hb).2 ⟨vb,by simp [g.hit _ ha _ hb,ab]⟩
  have oc : has (minus d A (d.row a).hit) c := (has_minus g hc).2 ⟨vc,by simp [g.hit _ ha _ hc,ac]⟩
  have xor : (d.row b).pts ^^^ (d.row c).pts = F := by
    apply Nat.eq_of_testBit_eq; intro j; have dj := congrArg (fun t : ℕ => t.testBit j) bc
    simp only [Nat.testBit_and,Nat.zero_testBit] at dj
    cases p : (d.row b).pts.testBit j <;> cases q : (d.row c).pts.testBit j <;> simp [F,p,q] at dj ⊢
  unfold lastTwo at h; rw [hs] at h
  rcases choose_anchor g hb hc hv bit with hbit | hbit
  · have ht := scan_sound h (hb.trans_le hk) (has_and.mpr ⟨ob,hbit⟩)
    have hh : F ^^^ (d.row b).pts = (d.row c).pts := by rw [← xor]; simp [Nat.xor_comm (d.row b).pts]
    simpa [← show F = (d.row b).pts ||| (d.row c).pts from rfl,hh,hinv c hc,oc] using ht
  · have ht := scan_sound h (hc.trans_le hk) (has_and.mpr ⟨oc,hbit⟩)
    have hh : F ^^^ (d.row c).pts = (d.row b).pts := by rw [← xor]; simp
    have h' : line d I a c b := by simpa [← show F = (d.row b).pts ||| (d.row c).pts from rfl,hh,hinv b hb,ob] using ht
    rw [line_cycle,flip,← line_cycle]; exact h'

lemma universal_ok {d : Book} (g : Good d) {k : ℕ} (hk : d.n ≤ 2^k) {inv : ℕ → ℕ}
    (hinv : ∀ i < d.n, inv (d.row i).pts = i) {p : Box} (hw : p.w < d.n) (hm : d.m = 15)
    (h : universal d k inv p.w (cap d p.exclude)) : BoxOK d p := by
  intro a b c ha hb hc leg hA hB hC
  let I := cap d p.exclude
  change line d I a b c
  have hL := Bool.or_eq_true_iff.mp h
  rcases hL with no | h
  · have hz : d.link &&& I = 0 := by rw [Nat.land_comm]; exact beq_iff_eq.mp no
    have nul (X : ℕ) : d.link &&& X &&& I = 0 := by rw [show d.link &&& X &&& I = (d.link &&& I) &&& X by ac_rfl, hz, Nat.zero_and]
    simp [line,score,Checks,nul]
  · simp only [legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,Bool.not_eq_true'] at leg
    obtain ⟨⟨⟨⟨_,lw⟩,_⟩,cores⟩,dis⟩ := leg
    have cla : ¬linkAt d a := by grind
    have clb : ¬linkAt d b := by grind
    have clc : ¬linkAt d c := by grind
    have wab : (d.row p.w).pts &&& (d.row a).pts = 0 := by grind
    have wbb : (d.row p.w).pts &&& (d.row b).pts = 0 := by grind
    have wcb : (d.row p.w).pts &&& (d.row c).pts = 0 := by grind
    have ab : (d.row a).pts &&& (d.row b).pts = 0 := by grind
    have ac : (d.row a).pts &&& (d.row c).pts = 0 := by grind
    have bc : (d.row b).pts &&& (d.row c).pts = 0 := by grind
    have oa := mem_options g ha hw hA cla wab; have ob := mem_options g hb hw hB clb wbb; have oc := mem_options g hc hw hC clc wcb
    let S := (2^d.m-1) ^^^ (d.row p.w).pts
    have eq : S = (d.row a).pts ||| (d.row b).pts ||| (d.row c).pts := by
      have d1 := (cells_disjoint g hw).2 wab; have d2 := (cells_disjoint g hw).2 wbb; have d3 := (cells_disjoint g hw).2 wcb
      have d4 := (cells_disjoint g ha).2 ab; have d5 := (cells_disjoint g ha).2 ac; have d6 := (cells_disjoint g hb).2 bc
      have cov : cell d p.w ∪ cell d a ∪ cell d b ∪ cell d c = univ := by
        apply eq_univ_of_card; rw [card_union_of_disjoint (by simp [d3,d5,d6]),card_union_of_disjoint (by simp [d2,d4]),card_union_of_disjoint d1]
        simp [cell_size g hw,cell_size g ha,cell_size g hb,cell_size g hc,cla,clb,clc,hm,lw]
      apply Nat.eq_of_testBit_eq; intro j; by_cases hj : j < d.m
      · have allp : (⟨j,hj⟩ : Fin d.m) ∈ cell d p.w ∪ cell d a ∪ cell d b ∪ cell d c := cov ▸ mem_univ _
        simp only [mem_union,mem_cell] at allp; have xs := congrArg (fun t : ℕ => t.testBit j) wab
        have ys := congrArg (fun t : ℕ => t.testBit j) wbb; have zs := congrArg (fun t : ℕ => t.testBit j) wcb
        simp only [Nat.testBit_and,Nat.zero_testBit] at xs ys zs
        simp only [S,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hj,Nat.testBit_or]
        cases p0 : (d.row p.w).pts.testBit j <;> cases p1 : (d.row a).pts.testBit j <;> cases p2 : (d.row b).pts.testBit j <;> cases p3 : (d.row c).pts.testBit j <;> simp [p0,p1,p2,p3] at xs ys zs allp ⊢
      · have bd (i : ℕ) (hi : i < d.n) := Nat.testBit_lt_two_pow ((g.bound _ hi).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hj)))
        simp [S,hj,bd _ hw,bd _ ha,bd _ hb,bd _ hc]
    have first (x y z : ℕ) (hx : x < d.n) (hy : y < d.n) (hz : z < d.n) (ox : has (choices d I p.w) x)
        (oy : has (choices d I p.w) y) (oz : has (choices d I p.w) z) (ny : (d.row y).pts ≠ 0)
        (xy : (d.row x).pts &&& (d.row y).pts = 0) (xz : (d.row x).pts &&& (d.row z).pts = 0)
        (yz : (d.row y).pts &&& (d.row z).pts = 0) (e : S = (d.row x).pts ||| (d.row y).pts ||| (d.row z).pts)
        (v : has (d.inc S.log2) x) : line d I x y z := by
      have ht := scan_sound h (hx.trans_le hk) (has_and.mpr ⟨ox,v⟩)
      simp only [Nat.zero_add] at ht
      apply eval_pair g hk hinv ht hx hy hz xy xz yz oy oz ny
      change S ^^^ (d.row x).pts = _
      rw [e]; apply Nat.eq_of_testBit_eq; intro j
      have q := congrArg (fun t : ℕ => t.testBit j) xy; have r := congrArg (fun t : ℕ => t.testBit j) xz
      simp only [Nat.testBit_and,Nat.zero_testBit] at q r
      cases p : (d.row x).pts.testBit j <;> cases t : (d.row y).pts.testBit j <;> cases u : (d.row z).pts.testBit j <;> simp [p,t,u] at q r ⊢
    have nz : S ≠ 0 := by rw [eq]; simp [Nat.or_eq_zero_iff,nonzero_pts g ha cla]
    have top := Nat.testBit_log2 nz
    have bd : S < 2^d.m := by rw [eq]; exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (g.bound _ ha) (g.bound _ hb)) (g.bound _ hc)
    have hv := (Nat.log2_lt nz).mpr bd
    have top' : ((d.row a).pts ||| (d.row b).pts ||| (d.row c).pts).testBit S.log2 := by nth_rw 1 [← eq]; exact top
    have hv' : has (d.inc S.log2) a ∨ has (d.inc S.log2) b ∨ has (d.inc S.log2) c := by
      rw [g.inc _ hv]; suffices (d.row a).pts.testBit S.log2 ∨ (d.row b).pts.testBit S.log2 ∨ (d.row c).pts.testBit S.log2 by simpa [ha,hb,hc]
      simpa only [Nat.testBit_or,Bool.or_eq_true,or_assoc] using top'
    rcases hv' with va | vb | vc
    · exact first a b c ha hb hc oa ob oc (nonzero_pts g hb clb) ab ac bc eq va
    · rw [line_cycle]; exact first b c a hb hc ha ob oc oa (nonzero_pts g hc clc) bc (Nat.land_comm .. ▸ ab) (Nat.land_comm .. ▸ ac) (by rw [eq]; ac_rfl) vb
    · rw [line_cycle,line_cycle]; exact first c a b hc ha hb oc oa ob (nonzero_pts g ha cla) (Nat.land_comm .. ▸ ac) (Nat.land_comm .. ▸ bc) ab (by rw [eq]; ac_rfl) vc

end Erdos1020.Blocks.Mixed

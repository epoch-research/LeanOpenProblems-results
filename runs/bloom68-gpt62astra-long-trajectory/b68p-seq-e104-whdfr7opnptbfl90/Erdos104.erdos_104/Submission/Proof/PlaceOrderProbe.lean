import Submission.Proof.PlaceOrderBasic
/-! # Two physical reference pins, at most two branches
The small-root lemma uses Vieta, not an unformalized completion argument. -/
namespace PlaceOrder
noncomputable section
open scoped Classical
open Finset Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {D : Gauge K Γ} {a b d e u s : ℤ} {f g k m p q o : Point K}

theorem graph_bar {x : K} (nz : x-p.1 ≠ 0) : Bar (x,graph p x) p := by simp [Bar,graph,nz]

theorem graph_shift (h : Bar f p) (hp : D.At a (f.1-p.1)) {x : K}
    (dx : D.At d (x-f.1)) (lt : a<d) : D.At (d-(a+a)) (graph p x-f.2) := by
  have ax := hp.changeLeft (dx.deep lt)
  exact ax.secant hp dx (graph_bar ax.nz) h

def Y (D : Gauge K Γ) (o p : Point K) := D.tag (graph p o.1-o.2)
def X (D : Gauge K Γ) (o q : Point K) := D.tag (back q o.2-o.1)

/-- Transfer at the tested site, independent of the construction of the probe. -/
theorem transfer (hp : Bar f p) (hq : Bar f q) (ap : D.At a (f.1-p.1)) (bq : D.At b (f.1-q.1))
    (dx : D.At u (f.1-o.1)) (dy : D.At s (f.2-o.2))
    (au : a<u) (bs : -b<s) (ys : s<u-2*a) (xu : u<s+2*b) : Y D o p=s ∧ X D o q=u := by
  have h := graph_shift hp ap dx.flip au
  have j := graph_shift hq.swap (bq.opp hq) dy.flip bs
  exact ⟨(dy.changeLeft (h.deep (by omega))).tag,(dx.changeLeft (j.deep (by omega))).tag⟩

private theorem equation (hp : Bar o p) (hq : Bar o q) :
    (p.2-q.2)*(o.1-p.1)*(o.1-q.1) = q.1-p.1 := by
  unfold Bar at hp hq; linear_combination (o.1-p.1)*hq - (o.1-q.1)*hp

/-- The two branches are global for the pair, not two per middle or box. -/
theorem probe_menu (p q : Point K) (ne : p.2 ≠ q.2) : ∃ R : Finset (Point K), R.card ≤ 2 ∧
    ∀ o, o ∈ R ↔ Bar o p ∧ Bar o q := by
  let P : K[X] := C (p.2-q.2)*Polynomial.X^2+C (-(p.2-q.2)*(p.1+q.1))*Polynomial.X+C ((p.2-q.2)*p.1*q.1-(q.1-p.1))
  have deg : P.natDegree=2 := natDegree_quadratic (sub_ne_zero.mpr ne)
  have nz : P ≠ 0 := fun he => by simp [he] at deg
  let R := P.roots.toFinset.image (fun x => (x,graph p x))
  refine ⟨R.filter (fun o => Bar o p ∧ Bar o q), (card_filter_le ..).trans ((card_image_le).trans
    ((Multiset.toFinset_card_le _).trans (P.card_roots'.trans_eq deg))),fun o => ⟨fun h => (mem_filter.mp h).2,?_⟩⟩
  rintro ⟨hp,hq⟩; refine mem_filter.mpr ⟨mem_image.mpr ⟨o.1,Multiset.mem_toFinset.mpr ((mem_roots nz).mpr ?_),Prod.ext rfl hp.read⟩,hp,hq⟩
  dsimp only [IsRoot,P]; simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]; linear_combination equation hp hq

def probeList (p q : Point K) : Finset (Point K) := if e : p.2≠q.2 then (probe_menu p q e).choose else ∅
theorem probeList_card (p q : Point K) : (probeList p q).card≤2 := by unfold probeList; split <;> rename_i e; exact (probe_menu p q e).choose_spec.1; simp
theorem probeList_mem {p q o : Point K} (ne : p.2≠q.2) (a : Bar o p) (b : Bar o q) : o∈probeList p q := by
  rw [probeList,dif_pos ne]; exact ((probe_menu p q ne).choose_spec.2 o).mpr ⟨a,b⟩

theorem mem_probeList_iff {o p q : Point K} : o∈probeList p q ↔ p.2≠q.2 ∧ Bar o p ∧ Bar o q := by
  by_cases e : p.2=q.2
  · simp [probeList,e]
  · simpa only [probeList,dif_pos e,and_iff_right e] using (probe_menu p q e).choose_spec.2 o

/-- In a split monic quadratic, one translated root has valuation at most
`|constant|/|linear|`. This also works in residue characteristic two. -/
theorem small_root [IsAlgClosed K] {A B : K} {t : ℤ} (hA : D.At a A) (hB : D.Near (a+t) B) :
    ∃ r : K, r^2+A*r+B=0 ∧ D.Near t r := by
  let P : K[X] := C 1 * Polynomial.X^2 + C A * Polynomial.X + C B
  have deg : P.natDegree=2 := natDegree_quadratic one_ne_zero
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root P (by rw [degree_eq_natDegree (fun e => by simp [e] at deg),deg]; decide)
  have er : r^2+A*r+B=0 := by simpa [IsRoot,P] using hr
  let z := -A-r
  have ez : z^2+A*z+B=0 := by dsimp [z]; linear_combination er
  have prod : r*z=B := by dsimp [z]; linear_combination -er
  have sum : r+z= -A := by dsimp [z]; ring
  have h := D.v.map_add r z; rw [sum,Valuation.map_neg,hA] at h
  have bound {x y : K} (hxy : x*y=B) (hy : D.ρ^a ≤ D.v y) : D.Near t x := by
    apply le_of_mul_le_mul_right (a:=D.ρ^a) _ (zpow_pos D.pos _)
    calc D.v x*D.ρ^a ≤ D.v x*D.v y := mul_le_mul_of_nonneg_left hy zero_le
         _ ≤ D.ρ^(a+t) := by rw [← map_mul,hxy]; exact hB
         _ = _ := by rw [zpow_add₀ D.pos.ne',mul_comm]
  rcases le_max_iff.mp h with h|h
  · exact ⟨z,ez,bound ((mul_comm ..).trans prod) h⟩
  · exact ⟨r,er,bound prod h⟩

/-- Lipschitz shift in a pole-free denominator ball, including zero difference
and off-lattice differences in an extension. -/
theorem graph_near {x y : K} (ap : D.At a (y-p.1)) (xy : D.Near d (x-y)) (ad : a<d) :
    D.Near (d-(a+a)) (graph p x-graph p y) := by
  have ax := ap.changeLeft (xy.deep ad)
  have eq := (graph_bar ax.nz).secant (graph_bar ap.nz)
  change D.v (graph p x-graph p y) ≤ _; dsimp only at eq; rw [eq,map_div₀,Valuation.map_neg,(ax.mul ap),zpow_sub₀ D.pos.ne']
  exact div_le_div_of_nonneg_right xy (zpow_nonneg D.pos.le _)

/-- **Tied-case client API.** Supply only a residual bound at the high site,
not an equal-order middle secant or any packet/leading-term hypotheses.
In particular the order of `k.x-p.x` is evaluated at `k`, not at an earlier
site on `p`. The residual may vanish. Returns a TRUE intersection and bounds
on both original coordinates; there is no assumption of Henselianity on the
base. Use `prolong` once on its algebraic closure. -/
theorem residual_probe [IsAlgClosed K] (hq : Bar k q) (ak : D.At a (k.1-p.1)) (bq : D.At b (k.1-q.1))
    (ab : a<b) (be : -b<e) (err : D.Near e (graph p k.1-k.2)) :
    p.2 ≠ q.2 ∧ ∃ o : Point K, Bar o p ∧ Bar o q ∧ D.Near (e+2*b) (o.1-k.1) ∧ D.Near e (o.2-k.2) := by
  have wg := (bq.opp hq).changeLeft (err.deep be)
  have wp : D.At (-a) (p.2-graph p k.1) := by simpa [graph] using ak.inv.neg
  have w := wg.changeLeft (wp.deep (by omega : -b < -a))
  let A := (k.1-p.1)+(k.1-q.1)
  let B := (k.1-p.1)*(k.1-q.1) - (q.1-p.1)/(p.2-q.2)
  have ba : B = (k.1-p.1)*(k.1-q.1)*(graph p k.1-k.2)/(p.2-q.2) := by
    dsimp [graph,B]; field_simp [ak.nz,w.nz]; unfold Bar at hq; linear_combination (k.1-p.1)*hq
  have vb : D.Near (a+(e+2*b)) B := by
    change D.v B ≤ _; rw [ba,map_div₀,map_mul,ak.mul bq,w,show a+(e+2*b)=(a+b)+e-(-b) by ring,zpow_sub₀ D.pos.ne',zpow_add₀ D.pos.ne' (a+b) e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left err (zpow_nonneg D.pos.le _)) (zpow_nonneg D.pos.le _)
  obtain ⟨r,hr,small⟩ := small_root (ak.add_small (bq.deep ab) : D.At a A) vb
  let x := k.1+r
  have near : D.Near (e+2*b) (x-k.1) := by simpa [x] using small
  have xp := ak.changeLeft (near.deep (by omega : a<e+2*b))
  refine ⟨sub_ne_zero.mp w.nz,(x,graph p x),graph_bar xp.nz,?_,near,?_⟩
  · have eq : (x-p.1)*(x-q.1)=(q.1-p.1)/(p.2-q.2) := by dsimp [x,A,B] at *; linear_combination hr
    have eq' := (eq_div_iff w.nz).mp eq
    change (x-q.1)*(p.2+(x-p.1)⁻¹-q.2)=1; field_simp [xp.nz]; linear_combination eq'
  · have gy := graph_near ak near (by omega : a<e+2*b)
    have ht := D.v.map_add (graph p x-graph p k.1) (graph p k.1-k.2); rw [sub_add_sub_cancel] at ht
    exact ht.trans (max_le (gy.deep (by omega : e<e+2*b-(a+a))).le err)

/-- Intersection near the crossed corner `(k.x,g.y)`. Both comparison sites
are real nominations, but the returned common root need not be a nomination. -/
theorem near_probe [IsAlgClosed K] (hp : Bar g p) (hq : Bar k q)
    (ap : D.At a (g.1-p.1)) (bq : D.At b (k.1-q.1)) (dx : D.At d (k.1-g.1)) (dy : D.At e (g.2-k.2))
    (ab : a<b) (ad : a<d) (be : -b<e) (ed : e<d-2*a) (de : d<e+2*b) :
    ∃ o : Point K, Bar o p ∧ Bar o q ∧ D.Near (e+2*b) (o.1-k.1) ∧ D.At (d-2*a) (o.2-g.2) := by
  have ak := ap.changeLeft (dx.deep ad)
  have err := dy.changeLeft ((graph_shift hp ap dx ad).deep (by omega : e<d-(a+a)))
  obtain ⟨_,o,op,oq,near,_⟩ := residual_probe hq ak bq ab be err.le
  refine ⟨o,op,oq,near,?_⟩; rw [← op.read]; simpa only [two_mul] using graph_shift hp ap (dx.changeLeft (near.deep de)) ad

/-- Equal-bin apex experiment. No distinctness of child residues is needed. -/
theorem equal_probe_tags [IsAlgClosed K] {l h : Point K} {c A B a' b' : ℤ}
    (hl : Bar f l) (hh : Bar f h) (fl : D.At a' (f.1-l.1)) (fh : D.At b' (f.1-h.1))
    (fm : Bar f m) (gm : Bar g m) (km : Bar k m)
    (fc : D.At c (f.1-m.1)) (gc : D.At c (g.1-m.1)) (kc : D.At c (k.1-m.1))
    (gp : Bar g p) (kq : Bar k q) (ag : D.At a (g.1-p.1)) (bk : D.At b (k.1-q.1))
    (fg : D.At A (f.1-g.1)) (fk : D.At A (f.1-k.1)) (kg : D.At B (k.1-g.1))
    (ac : a<c) (cb : c<b) (lc : a'<c) (ch : c<b') (ca : c≤A) (ab : A≤B) :
    ∃ o, Bar o p ∧ Bar o q ∧ X D o h=A ∧ Y D o l=A-2*c := by
  have gy := kc.secant gc kg km gm
  obtain ⟨o,hp,hq,ox,oy⟩ := near_probe gp kq ag bk kg gy.flip (by omega) (by omega) (by omega) (by omega) (by omega)
  have dx := fk.changeRight (ox.deep (by omega : A<B-(c+c)+2*b))
  have dy := (fc.secant gc fg fm gm).changeRight (oy.deep (by omega : A-(c+c)<B-2*a))
  obtain ⟨ey,ex⟩ := transfer hl hh fl fh dx dy (by omega) (by omega) (by omega) (by omega)
  exact ⟨o,hp,hq,ex,by omega⟩

theorem equal_probe [IsAlgClosed K] {l h : Point K} {c A B a' b' : ℤ}
    (hl : Bar f l) (hh : Bar f h) (fl : D.At a' (f.1-l.1)) (fh : D.At b' (f.1-h.1))
    (fm : Bar f m) (gm : Bar g m) (km : Bar k m)
    (fc : D.At c (f.1-m.1)) (gc : D.At c (g.1-m.1)) (kc : D.At c (k.1-m.1))
    (gp : Bar g p) (kq : Bar k q) (ag : D.At a (g.1-p.1)) (bk : D.At b (k.1-q.1))
    (fg : D.At A (f.1-g.1)) (fk : D.At A (f.1-k.1)) (kg : D.At B (k.1-g.1))
    (ac : a<c) (cb : c<b) (lc : a'<c) (ch : c<b') (ca : c≤A) (ab : A≤B) :
    ∃ o, Bar o p ∧ Bar o q ∧ X D o h = Y D o l + 2*c := by
  obtain ⟨o,op,oq,ex,ey⟩ := equal_probe_tags hl hh fl fh fm gm km fc gc kc gp kq ag bk fg fk kg ac cb lc ch ca ab
  exact ⟨o,op,oq,by omega⟩

/-- Straddling experiment. Each extreme label separately recovers the middle order. -/
theorem straddle_probe [IsAlgClosed K] {l h : Point K} {c r t a' b' : ℤ}
    (hl : Bar f l) (hh : Bar f h) (fl : D.At a' (f.1-l.1)) (fh : D.At b' (f.1-h.1))
    (fm : Bar f m) (gm : Bar g m) (km : Bar k m)
    (fc : D.At c (f.1-m.1)) (gr : D.At r (g.1-m.1)) (kt : D.At t (k.1-m.1))
    (gp : Bar g p) (kq : Bar k q) (ag : D.At a (g.1-p.1)) (bk : D.At b (k.1-q.1))
    (ar : a<r) (rc : r<c) (ct : c<t) (tb : t<b) (lc : a'<c) (ch : c<b') :
    ∃ o, Bar o p ∧ Bar o q ∧ X D o h = c ∧ Y D o l = -c := by
  have dx := gr.changeRight (kt.deep (by omega : r<t))
  have dy := (kt.opp km).changeRight ((gr.opp gm).deep (by omega : -t < -r))
  obtain ⟨o,hp,hq,ox,oy⟩ := near_probe gp kq ag bk dx.flip dy.flip (by omega) ar (by omega) (by omega) (by omega)
  have u := (fc.changeRight (kt.deep ct)).changeRight (ox.deep (by omega : c < -t+2*b))
  have s := ((fc.opp fm).changeRight ((gr.opp gm).deep (by omega : -c < -r))).changeRight (oy.deep (by omega : -c<r-2*a))
  exact ⟨o,hp,hq,(transfer hl hh fl fh u s lc (by omega) (by omega) (by omega)).2,
    (transfer hl hh fl fh u s lc (by omega) (by omega) (by omega)).1⟩
end
end PlaceOrder

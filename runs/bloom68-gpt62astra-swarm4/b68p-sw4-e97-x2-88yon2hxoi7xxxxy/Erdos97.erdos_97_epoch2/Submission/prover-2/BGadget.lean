import Submission.BProd
/-! Local vacancy-register catalogue. All rectangle checks use kernel rational arithmetic. -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option linter.style.longLine false
noncomputable section
namespace Back97
structure Box where
  c : ℚ
  r : ℚ
structure Val where
  v : ℝ
  b : Box
  ok : |v - (b.c : ℝ)| ≤ (b.r : ℝ)
namespace Box
def pt (q : ℚ) : Box := ⟨q,0⟩
def add (a b : Box) : Box := ⟨a.c+b.c,a.r+b.r⟩
def sub (a b : Box) : Box := ⟨a.c-b.c,a.r+b.r⟩
def mul (a b : Box) : Box := ⟨a.c*b.c,|a.c| * b.r + a.r * |b.c| + a.r * b.r⟩
instance : Add Box := ⟨add⟩
instance : Mul Box := ⟨mul⟩
instance : Sub Box := ⟨sub⟩
end Box
namespace Val
def lit (q : ℚ) : Val := ⟨q,.pt q,by simp [Box.pt]⟩
def add (a b : Val) : Val := ⟨a.v+b.v, .add a.b b.b, by
  simp only [Box.add, Rat.cast_add]
  rw [show a.v+b.v-(a.b.c+b.b.c : ℝ) = (a.v-a.b.c)+(b.v-b.b.c) by ring]
  exact (abs_add_le _ _).trans (add_le_add a.ok b.ok)⟩
def sub (a b : Val) : Val := ⟨a.v-b.v, .sub a.b b.b, by
  simp only [Box.sub, Rat.cast_sub, Rat.cast_add]
  rw [show a.v-b.v-(a.b.c-b.b.c : ℝ) = (a.v-a.b.c)-(b.v-b.b.c) by ring]
  exact (abs_sub _ _).trans (add_le_add a.ok b.ok)⟩
def mul (a b : Val) : Val := ⟨a.v*b.v, .mul a.b b.b, by
  simp only [Box.mul, Rat.cast_mul, Rat.cast_add, Rat.cast_abs]
  rw [show a.v*b.v-a.b.c*b.b.c = (a.b.c:ℝ)*(b.v-b.b.c)+(a.v-a.b.c)*b.b.c+(a.v-a.b.c)*(b.v-b.b.c) by ring]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    simp only [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left b.ok (abs_nonneg _)) (mul_le_mul_of_nonneg_right a.ok (abs_nonneg _))
  · rw [abs_mul];exact mul_le_mul a.ok b.ok (abs_nonneg _) ((abs_nonneg _).trans a.ok)⟩
instance : Add Val := ⟨add⟩
instance : Mul Val := ⟨mul⟩
instance : Sub Val := ⟨sub⟩
theorem lb (v : Val) (q : ℚ) (h : q < v.b.c-v.b.r) : (q : ℝ)<v.v := by
  have := (abs_le.mp v.ok).1; have h' : (q:ℝ)<(v.b.c:ℝ)-v.b.r := by exact_mod_cast h
  linarith
theorem ub (v : Val) (q : ℚ) (h : v.b.c+v.b.r < q) : v.v < (q:ℝ) := by
  have := (abs_le.mp v.ok).2; have h' : (v.b.c:ℝ)+v.b.r<(q:ℝ) := by exact_mod_cast h
  linarith
theorem bpos (v : Val) (h : 0 < v.b.c-v.b.r) : 0 ≤ v.v := by simpa using (lb v 0 h).le
theorem bneg (v : Val) (h : v.b.c+v.b.r < 0) : v.v ≤ 0 := by simpa using (ub v 0 h).le
end Val

def Box.holds (b : Box) (v : ℝ) : Prop := |v - (b.c:ℝ)| ≤ b.r
private theorem rt (b : Box) (hr : (0:ℚ) ≤ b.r) (P : ℝ → ℝ) (hc : Continuous P)
    (st : (P ((b.c-b.r : ℚ):ℝ) ≤ 0 ∧ 0 ≤ P ((b.c+b.r:ℚ):ℝ)) ∨
          (P ((b.c+b.r : ℚ):ℝ) ≤ 0 ∧ 0 ≤ P ((b.c-b.r:ℚ):ℝ))) :
    ∃ x, b.holds x ∧ P x=0 := by
  have hab : ((b.c-b.r : ℚ):ℝ) ≤ ((b.c+b.r:ℚ):ℝ) := by exact_mod_cast (show b.c-b.r ≤ b.c+b.r by linarith)
  have h : (0 : ℝ) ∈ P '' Set.Icc ((b.c-b.r : ℚ):ℝ) ((b.c+b.r:ℚ):ℝ) := by
    rcases st with st|st
    · exact intermediate_value_Icc hab hc.continuousOn st
    · exact intermediate_value_Icc' hab hc.continuousOn st
  obtain ⟨x,hx,h0⟩ := h
  refine ⟨x,?_,h0⟩
  obtain ⟨hl,hu⟩ := hx
  push_cast at hl hu
  apply abs_le.mpr; constructor <;> linarith

def bs : Box := ⟨1/200000000,1/200000000⟩
def bf : Box := ⟨-2375/10000,1/100000000⟩
def bt : Box := ⟨-95/100000000,1/1000000000000⟩
def bv : Box := ⟨-5501005/10000000,1/100000000⟩
def bu : Box := ⟨-3183335/10000000,1/100000⟩
def byu : Box := ⟨655462/1000000,2/100000⟩
section Polys
variable {A : Type} [Add A] [Sub A] [Mul A]
def energy (s x y : A) := y*y+s*x*x
def nativeP (q : ℚ → A) (s x y : A) := q 20*x+q 19*energy s x y
def badP (q : ℚ → A) (s t v : A) :=
  q 180*(t-v)+q (991/1000)*q (991/1000)-q 100 + s*((q 9*t+v)*(q 9*t+v)-q 100*v*v)
def circP (q : ℚ → A) (s x y : A) := q 180*x+q 81*energy s x y
def uyP (q : ℚ → A) (s K v x : A) :=
  (q (19/81)*K-q 20*v-(q 1+s*v*v)-(q (200/9)+q 18*s*v)*x)*q (1/18)
def bothP (q : ℚ → A) (s K v x : A) := circP q s x (uyP q s K v x)-K
end Polys
abbrev rr (q : ℚ) : ℝ := q

def LS (s x y : ℝ) := 2*x+y^2+s*x^2
def LB (s x y X Y : ℝ) := 20*(9*x+X)+(9*y+Y)^2+s*(9*x+X)^2
structure Packet (s : ℝ) where
  f : ℝ
  t : ℝ
  v : ℝ
  u : ℝ
  y : ℝ
  bfok : bf.holds f
  btok : bt.holds t
  bvok : bv.holds v
  buok : bu.holds u
  byok : byu.holds y
  fnat : LB s f (1/2) 0 0 = 100*LS s f (1/2)
  tnat : LB s t (-1/1000) 0 0 = 100*LS s t (-1/1000)
  tbad : LB s t (-1/1000) v 1 = 100*LS s v 1
  uins : LB s u y 0 0 = LB s f (1/2) 0 0
  unat : LB s u y v 1 = 100*LS s u y

private theorem packet_nonempty (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/10^8) : Nonempty (Packet s) := by
  have hsB : bs.holds s := by unfold Box.holds bs; norm_num; exact abs_le.mpr ⟨by linarith,by linarith⟩
  let S : Val := ⟨s,bs,hsB⟩
  let q := Val.lit
  obtain ⟨f,hf,F0⟩ := rt bf (by norm_num [bf]) (fun x => nativeP rr s x (rr (1/2)))
    (by unfold nativeP energy rr; fun_prop) (Or.inl ⟨
      Val.bneg (nativeP q S (q (bf.c-bf.r)) (q (1/2))) (by change (nativeP Box.pt bs (Box.pt (bf.c-bf.r)) (Box.pt (1/2))).c+(nativeP Box.pt bs (Box.pt (bf.c-bf.r)) (Box.pt (1/2))).r < 0; decide +kernel),
      Val.bpos (nativeP q S (q (bf.c+bf.r)) (q (1/2))) (by change 0 < (nativeP Box.pt bs (Box.pt (bf.c+bf.r)) (Box.pt (1/2))).c-(nativeP Box.pt bs (Box.pt (bf.c+bf.r)) (Box.pt (1/2))).r; decide +kernel)⟩)
  obtain ⟨t,ht,T0⟩ := rt bt (by norm_num [bt]) (fun x => nativeP rr s x (rr (-1/1000)))
    (by unfold nativeP energy rr; fun_prop) (Or.inl ⟨
      Val.bneg (nativeP q S (q (bt.c-bt.r)) (q (-1/1000))) (by change (nativeP Box.pt bs (Box.pt (bt.c-bt.r)) (Box.pt (-1/1000))).c+(nativeP Box.pt bs (Box.pt (bt.c-bt.r)) (Box.pt (-1/1000))).r < 0; decide +kernel),
      Val.bpos (nativeP q S (q (bt.c+bt.r)) (q (-1/1000))) (by change 0 < (nativeP Box.pt bs (Box.pt (bt.c+bt.r)) (Box.pt (-1/1000))).c-(nativeP Box.pt bs (Box.pt (bt.c+bt.r)) (Box.pt (-1/1000))).r; decide +kernel)⟩)
  let TF : Val := ⟨t,bt,ht⟩;let FF : Val := ⟨f,bf,hf⟩
  obtain ⟨v,hv,V0⟩ := rt bv (by norm_num [bv]) (fun x => badP rr s t x)
    (by unfold badP rr; fun_prop) (Or.inr ⟨
      Val.bneg (badP q S TF (q (bv.c+bv.r))) (by change (badP Box.pt bs bt (Box.pt (bv.c+bv.r))).c+(badP Box.pt bs bt (Box.pt (bv.c+bv.r))).r < 0; decide +kernel),
      Val.bpos (badP q S TF (q (bv.c-bv.r))) (by change 0 < (badP Box.pt bs bt (Box.pt (bv.c-bv.r))).c-(badP Box.pt bs bt (Box.pt (bv.c-bv.r))).r; decide +kernel)⟩)
  let VV : Val := ⟨v,bv,hv⟩
  let K := circP rr s f (rr (1/2));let KK := circP q S FF (q (1/2))
  obtain ⟨u,hu,U0⟩ := rt bu (by norm_num [bu]) (fun x => bothP rr s K v x)
    (by unfold bothP circP uyP energy rr; fun_prop) (Or.inl ⟨
      Val.bneg (bothP q S KK VV (q (bu.c-bu.r))) (by change (bothP Box.pt bs (circP Box.pt bs bf (Box.pt (1/2))) bv (Box.pt (bu.c-bu.r))).c+(bothP Box.pt bs (circP Box.pt bs bf (Box.pt (1/2))) bv (Box.pt (bu.c-bu.r))).r < 0; decide +kernel),
      Val.bpos (bothP q S KK VV (q (bu.c+bu.r))) (by change 0 < (bothP Box.pt bs (circP Box.pt bs bf (Box.pt (1/2))) bv (Box.pt (bu.c+bu.r))).c-(bothP Box.pt bs (circP Box.pt bs bf (Box.pt (1/2))) bv (Box.pt (bu.c+bu.r))).r; decide +kernel)⟩)
  let y := uyP rr s K v u;let YY := uyP q S KK VV (⟨u,bu,hu⟩ : Val)
  have hby : byu.holds y := by
    apply abs_le.mpr
    have hl : (↑(byu.c-byu.r) : ℝ) < y := Val.lb YY _ (by change byu.c-byu.r < (uyP Box.pt bs (circP Box.pt bs bf (Box.pt (1/2))) bv bu).c-(uyP Box.pt bs (circP Box.pt bs bf (Box.pt (1/2))) bv bu).r; decide +kernel)
    have hh : y < (↑(byu.c+byu.r) : ℝ) := Val.ub YY _ (by change (uyP Box.pt bs (circP Box.pt bs bf (Box.pt (1/2))) bv bu).c+(uyP Box.pt bs (circP Box.pt bs bf (Box.pt (1/2))) bv bu).r < byu.c+byu.r; decide +kernel)
    push_cast at hl hh
    constructor <;> linarith
  refine ⟨⟨f,t,v,u,y,hf,ht,hv,hu,hby,?_,?_,?_,?_,?_⟩⟩
  · unfold LB LS; simp [nativeP,energy,rr] at F0; linarith
  · unfold LB LS; simp [nativeP,energy,rr] at T0; linarith
  · unfold LB LS; norm_num [badP,rr] at V0; linarith
  · unfold LB; change circP rr s u y - K = 0 at U0
    dsimp [circP,K,energy,rr] at U0; norm_num at U0; linarith
  · unfold LB LS; change circP rr s u y - K = 0 at U0
    have HY : (18:ℝ)*y = (19/81)*K - 20*v - (1+s*v*v) - (200/9+18*s*v)*u := by
      dsimp [y,uyP,rr]; norm_num; ring
    norm_num [circP,energy,rr,K] at U0 HY; linarith only [U0,HY]

def Packet.X {s : ℝ} (p : Packet s) : Fin 9 → ℝ := ![0,p.v,p.v,p.f,p.f,p.u,p.u,p.t,p.t]
def Packet.Y {s : ℝ} (p : Packet s) : Fin 9 → ℝ := ![0,1,-1,1/2,-1/2,p.y,-p.y,-1/1000,1/1000]
def pt (e x y : ℝ) : ℂ := ⟨1+e^2*x,e*y⟩
def eps (i : Fin 7) : ℝ := regScale i.val
lemma eps_bounds (i : Fin 7) : 0 < eps i ∧ eps i ≤ 1/10000 := regScale_bounds _
lemma eps_sq_bound (i : Fin 7) : eps i^2 ≤ 1/10^8 := by
  calc eps i^2 ≤ (1/10000 : ℝ)^2 := pow_le_pow_left₀ (eps_bounds i).1.le (eps_bounds i).2 _
       _ = _ := by norm_num
def pack (i : Fin 7) : Packet (eps i^2) := Classical.choice (packet_nonempty _ (sq_nonneg _) (eps_sq_bound _))
def gadget (i : Fin 7) (j : Fin 9) : ℂ := pt (eps i) ((pack i).X j) ((pack i).Y j)
end Back97


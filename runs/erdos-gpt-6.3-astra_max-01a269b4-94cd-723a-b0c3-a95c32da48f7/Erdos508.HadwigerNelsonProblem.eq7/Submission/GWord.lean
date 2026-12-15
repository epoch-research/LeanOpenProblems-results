import Submission.GDefs

/-! # Angular words with two locks and one free symbol -/
namespace Erdos508.Geom
open Filter Topology Real Set

/-- Limiting letter and limiting adjacent pair on the generic set. -/
def WLim (G : Set ℝ) (f : ℝ → Fin 3) (x : ℝ) (a : Fin 3) :=
  ∃ᶠ t in 𝓝 x, t ∈ G ∧ f t = a

def WPair (G : Set ℝ) (f : ℝ → Fin 3) (x : ℝ) (a b : Fin 3) :=
  ∃ᶠ t in 𝓝 x, t ∈ G ∧ f t = a ∧ f (t+1) = b

def WSwap (G : Set ℝ) (f : ℝ → Fin 3) (x : ℝ) (a : Fin 3) :=
  WPair G f x a 0 ∧ WPair G f x 0 a

/-- `0` is free and `1,2` are the two locks. Presence may include extra letters. -/
structure WordRules (G : Set ℝ) (f : ℝ → Fin 3) (P : ℝ → Fin 3 → Prop) : Prop where
  dense : Dense G
  step : ∀ t, t ∈ G ↔ t+1 ∈ G
  closed : ∀ a, IsClosed {x | P x a}
  present : ∀ t ∈ G, P t (f t)
  adj : ∀ t ∈ G, f t ≠ f (t+1)
  exclude : ∀ x a, (∀ᶠ t in 𝓝 x, t ∈ G → f t = a) → ¬ P (x+1) a ∧ ¬ P (x-1) a
  swap : ∀ x a b, a ≠ 0 → b ≠ 0 → a ≠ b → WSwap G f x a → P x b ∧ P (x+1) b
  dichotomy : (∀ x, ¬ (WLim G f x 1 ∧ WLim G f x 2)) ∨ (∀ t ∈ G, f t = 0 ∨ f (t+1) = 0)
  signs : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → ∀ s t x y, s ∈ G → t ∈ G →
    f s = a → f t = a → P x b → P y b → 0 ≤ sn s x * sn s y * sn t x * sn t y

namespace WordRules
variable {G : Set ℝ} {f : ℝ → Fin 3} {P : ℝ → Fin 3 → Prop}
  (h : WordRules G f P) {x s t : ℝ} {a b : Fin 3}

private lemma pos {x y : ℝ} (u : y < x) (v : x < y+3) : 0 < sn x y := by
  unfold sn
  apply Real.sin_pos_of_pos_of_lt_pi (by have := sub_pos.mpr u; positivity)
  nlinarith [Real.pi_pos]

private lemma neg {x y : ℝ} (u : x < y) (v : y < x+3) : sn x y < 0 := by
  rw [sn, ← neg_sub y x, neg_mul, Real.sin_neg]
  exact neg_neg_of_pos (pos u v)

private lemma pin {p : ℝ → Prop} (H : ∃ᶠ s in 𝓝 x, p s) (g : ℝ → Fin 3) :
    ∃ c, ∃ᶠ s in 𝓝 x, g s = c ∧ p s :=
  frequently_exists.mp (H.mono fun s hs => ⟨g s,rfl,hs⟩)

private lemma shift {p : ℝ → Prop} (H : ∃ᶠ s in 𝓝 x, p (s+1)) : ∃ᶠ s in 𝓝 (x+1), p s :=
  (show Continuous (fun s : ℝ => s+1) by fun_prop).tendsto x |>.frequently H

include h
private lemma next (hs : s ∈ G) : s+1 ∈ G := (h.step _).mp hs

omit h in
private lemma left (H : WPair G f x a b) : WLim G f x a :=
  H.mono fun _ q => ⟨q.1,q.2.1⟩

private lemma right (H : WPair G f x a b) : WLim G f (x+1) b := by
  apply shift
  exact H.mono fun _ q => ⟨h.next q.1,q.2.2⟩

omit h in
private lemma apart (d : ∀ x, ¬ (WLim G f x 1 ∧ WLim G f x 2))
    (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) (A : WLim G f x a) (B : WLim G f x b) : False := by
  rcases (show (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d x ⟨A,B⟩
  · exact d x ⟨B,A⟩

-- Two nonempty parts of a dense sample set have touching closures.
private lemma flip (p : ℝ → Prop) (u : ∃ t ∈ G, p t) (v : ∃ t ∈ G, ¬ p t) :
    ∃ x, (∃ᶠ t in 𝓝 x, t ∈ G ∧ p t) ∧ (∃ᶠ t in 𝓝 x, t ∈ G ∧ ¬ p t) := by
  let A := {t | t ∈ G ∧ p t}
  let B := {t | t ∈ G ∧ ¬ p t}
  have cov : (univ : Set ℝ) ⊆ closure A ∪ closure B := by
    rw [← closure_union]
    exact fun x _ => closure_mono (show G ⊆ A ∪ B by intro t ht; simp [A,B,ht]; exact em _) (h.dense x)
  obtain ⟨t,ht,pt⟩ := u
  obtain ⟨r,hr,pr⟩ := v
  obtain ⟨z,_,m,n⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _ isClosed_closure
    isClosed_closure cov ⟨t,trivial,subset_closure ⟨ht,pt⟩⟩ ⟨r,trivial,subset_closure ⟨hr,pr⟩⟩
  exact ⟨z,mem_closure_iff_frequently.mp m,mem_closure_iff_frequently.mp n⟩

private lemma firstCase (d : ∀ x, ¬ (WLim G f x 1 ∧ WLim G f x 2)) :
    ∃ x a, a ≠ 0 ∧ WSwap G f x a := by
  let p := fun s => f s = 1 ∨ f (s+1) = 2
  obtain ⟨t,gt⟩ := h.dense.nonempty
  have gt' := h.next gt
  have gt'' := h.next gt'
  have both : (p t ∨ p (t+1) ∨ p (t+1+1)) ∧ (¬p t ∨ ¬p (t+1) ∨ ¬p (t+1+1)) := by
    have := h.adj t gt
    have := h.adj _ gt'
    have := h.adj _ gt''
    unfold p; omega
  obtain ⟨x,u,v⟩ := h.flip p
    (by rcases both.1 with e|e|e; exact ⟨_,gt,e⟩; exact ⟨_,gt',e⟩; exact ⟨_,gt'',e⟩)
    (by rcases both.2 with e|e|e; exact ⟨_,gt,e⟩; exact ⟨_,gt',e⟩; exact ⟨_,gt'',e⟩)
  obtain ⟨a,u⟩ := pin u f
  obtain ⟨b,u⟩ := pin u (fun s => f (s+1))
  obtain ⟨c,v⟩ := pin v f
  obtain ⟨e,v⟩ := pin v (fun s => f (s+1))
  have U : WPair G f x a b := u.mono fun _ q => ⟨q.2.2.1,q.2.1,q.1⟩
  have V : WPair G f x c e := v.mono fun _ q => ⟨q.2.2.1,q.2.1,q.1⟩
  have l : ¬(a≠0 ∧ c≠0 ∧ a≠c) := fun z => apart d z.1 z.2.1 z.2.2 (left U) (left V)
  have r : ¬(b≠0 ∧ e≠0 ∧ b≠e) := fun z => apart d z.1 z.2.1 z.2.2 (h.right U) (h.right V)
  obtain ⟨s,sb,sa,gs,ps⟩ := u.exists
  obtain ⟨w,we,wc,gw,pw⟩ := v.exists
  have := h.adj _ gs
  have := h.adj _ gw
  unfold p at ps pw
  obtain ⟨rfl,rfl⟩ : a=e ∧ b=c := by omega
  rcases (show (a=0 ∧ b≠0) ∨ (a≠0 ∧ b=0) by omega) with ⟨rfl,n⟩|⟨n,rfl⟩
  · exact ⟨_,_,n,V,U⟩
  · exact ⟨_,_,n,U,V⟩

-- Five consecutive sites suffice to see the two possible interlacings.
private lemma interlace (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) (gs : s ∈ G) (gt : t ∈ G)
    (l : t < s+1) (r : s < t+1)
    (u : f s = a) (v : f (s+1+1) = a) (w : f (s+1+1+1+1) = a)
    (p : f (t+1) = b) (q : f (t+1+1+1) = b) (n : f t = 0) : False := by
  have H := h.signs a b ha hb ne
  have X : P (t+1) b := p ▸ h.present _ (h.next gt)
  have Y : P (t+1+1+1) b := q ▸ h.present _ (h.next (h.next (h.next gt)))
  have A : sn (s+1+1) (t+1) > 0 := pos (by linarith) (by linarith)
  have B : sn (s+1+1) (t+1+1+1) < 0 := neg (by linarith) (by linarith)
  have S := h.next (h.next gs)
  rcases lt_or_gt_of_ne (show s ≠ t from fun e => ha (u.symm.trans (e.symm ▸ n))) with k|k
  · have C : sn (s+1+1+1+1) (t+1) > 0 := pos (by linarith) (by linarith)
    have D : sn (s+1+1+1+1) (t+1+1+1) > 0 := pos (by linarith) (by linarith)
    exact (H _ _ _ _ S (h.next (h.next S)) v w X Y).not_gt
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg A B) C) D)
  · have C : sn s (t+1) < 0 := neg (by linarith) (by linarith)
    have D : sn s (t+1+1+1) < 0 := neg (by linarith) (by linarith)
    exact (H _ _ _ _ gs S u v X Y).not_gt
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos_of_neg_of_neg C D) A) B)

private lemma secondCase (d : ∀ t ∈ G, f t = 0 ∨ f (t+1) = 0) :
    ∃ x a, a ≠ 0 ∧ WSwap G f x a := by
  by_contra no
  have diff {a b : Fin 3} {x : ℝ} (n : a ≠ 0) (u : WPair G f x a 0) (v : WPair G f x 0 b) :
      a ≠ b := fun e => no ⟨_,_,n,u,e.symm ▸ v⟩
  obtain ⟨t,gt⟩ := h.dense.nonempty
  have alt (s : ℝ) (hs : s ∈ G) : f s ≠ 0 ↔ f (s+1) = 0 := by
    have := h.adj s hs
    have := d s hs
    omega
  obtain ⟨x,A,B⟩ := h.flip (fun s => f s ≠ 0)
    (by by_cases n : f t = 0
        · exact ⟨_,h.next gt,fun q => h.adj _ gt (n.trans q.symm)⟩
        · exact ⟨_,gt,n⟩)
    (by rcases d _ gt with n|n; exact ⟨_,gt,not_not.mpr n⟩; exact ⟨_,h.next gt,not_not.mpr n⟩)
  obtain ⟨a,A⟩ := pin A f
  obtain ⟨c,A⟩ := pin A (fun s => f (s+1+1))
  obtain ⟨e,A⟩ := pin A (fun s => f (s+1+1+1+1))
  obtain ⟨b,B⟩ := pin B (fun s => f (s+1))
  obtain ⟨k,B⟩ := pin B (fun s => f (s+1+1+1))
  have U : ∃ᶠ s in 𝓝 x, s ∈ G ∧ f s = a ∧ f (s+1) = 0 ∧ f (s+1+1) = c ∧
      f (s+1+1+1) = 0 ∧ f (s+1+1+1+1) = e := by
    apply A.mono
    rintro s ⟨he,hc,ha,gs,ns⟩
    have := alt s gs
    have := alt _ (h.next gs)
    have := alt _ (h.next (h.next gs))
    exact ⟨gs,ha,by omega,hc,by omega,he⟩
  have V : ∃ᶠ s in 𝓝 x, s ∈ G ∧ f s = 0 ∧ f (s+1) = b ∧ f (s+1+1) = 0 ∧
      f (s+1+1+1) = k ∧ f (s+1+1+1+1) = 0 := by
    apply B.mono
    rintro s ⟨hk,hb,gs,ns⟩
    have := alt s gs
    have := alt _ (h.next gs)
    have := alt _ (h.next (h.next gs))
    have := alt _ (h.next (h.next (h.next gs)))
    exact ⟨gs,by omega,hb,by omega,hk,by omega⟩
  have near : ∀ᶠ s in 𝓝 x, x-1/2 < s ∧ s < x+1/2 :=
    (lt_mem_nhds (by linarith : x-1/2 < x) : ∀ᶠ s in 𝓝 x, x-1/2 < s).and
      (gt_mem_nhds (by linarith : x < x+1/2))
  obtain ⟨s,⟨gs,sa,s1,sc,s3,se⟩,sl,sr⟩ := (U.and_eventually near).exists
  obtain ⟨r,⟨gr,r0,rb,r2,rk,r4⟩,rl,rr⟩ := (V.and_eventually near).exists
  have na : a ≠ 0 := fun q => h.adj _ gs (sa.trans (q.trans s1.symm))
  have nb : b ≠ 0 := fun q => h.adj _ gr (r0.trans (rb.trans q).symm)
  have nc : c ≠ 0 := fun q => h.adj _ (h.next gs) (s1.trans (sc.trans q).symm)
  have nk : k ≠ 0 := fun q => h.adj _ (h.next (h.next gr)) (r2.trans (rk.trans q).symm)
  have ne : e ≠ 0 := fun q => h.adj _ (h.next (h.next (h.next gs))) (s3.trans (se.trans q).symm)
  have ab := diff (x:=x) (b:=b) na (U.mono fun _ z => ⟨z.1,z.2.1,z.2.2.1⟩)
    (V.mono fun _ z => ⟨z.1,z.2.1,z.2.2.1⟩)
  have bc : b ≠ c := by
    apply diff (x:=x+1) nb
    · apply shift; exact V.mono fun _ z => ⟨h.next z.1,z.2.2.1,z.2.2.2.1⟩
    · apply shift; exact U.mono fun _ z => ⟨h.next z.1,z.2.2.1,z.2.2.2.1⟩
  have ck : c ≠ k := by
    apply diff (x:=x+1+1) nc
    · apply shift; apply shift; exact U.mono fun _ z => ⟨h.next (h.next z.1),z.2.2.2.1,z.2.2.2.2.1⟩
    · apply shift; apply shift; exact V.mono fun _ z => ⟨h.next (h.next z.1),z.2.2.2.1,z.2.2.2.2.1⟩
  have ke : k ≠ e := by
    apply diff (x:=x+1+1+1) nk
    · apply shift; apply shift; apply shift
      exact V.mono fun _ z => ⟨h.next (h.next (h.next z.1)),z.2.2.2.2⟩
    · apply shift; apply shift; apply shift
      exact U.mono fun _ z => ⟨h.next (h.next (h.next z.1)),z.2.2.2.2⟩
  obtain ⟨rfl,rfl,rfl⟩ : a=c ∧ b=k ∧ a=e := by omega
  exact h.interlace na nb ab gs gr (by linarith) (by linarith) sa sc se rb rk r0

-- Passing one row of the sign inequality to a limit does not require the
-- limiting letter to be locally constant.
private lemma row {y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) (gs : s ∈ G)
    (fs : f s = a) (T : WLim G f t a) (X : P x b) (Y : P y b) :
    0 ≤ sn s x * sn s y * (sn t x * sn t y) := by
  have c : Continuous (fun r => sn s x * sn s y * (sn r x * sn r y)) := by unfold sn; fun_prop
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (c.tendsto t)
  exact T.mono fun r q => by simpa only [mul_assoc] using h.signs a b ha hb ne _ _ _ _ gs q.1 fs q.2 X Y

private lemma three (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) (H : WSwap G f x a) :
    P x b ∧ P (x+1) b ∧ P (x+1+1) b := by
  obtain ⟨u,v⟩ := h.swap _ _ _ ha hb ne H
  refine ⟨u,v,?_⟩
  by_contra w
  have Z : ∀ᶠ s in 𝓝 (x+1+1), ¬ P s b := (h.closed b).isOpen_compl.mem_nhds w
  have Y : ∀ᶠ s in 𝓝 x, ¬ P (s+1+1) b :=
    (show Continuous (fun s : ℝ => s+1+1) by fun_prop).continuousAt.eventually Z
  have U : WPair G f (x+1) 0 a := by
    apply shift
    apply (H.1.and_eventually Y).mono
    rintro s ⟨⟨g,_,e⟩,q⟩
    have gs := h.next g
    have := h.adj _ gs
    have : f (s+1+1) ≠ b := fun k => q (k ▸ h.present _ (h.next gs))
    exact ⟨gs,e,by omega⟩
  -- Unless the second word supplies another swap it gives consecutive locks.
  have V : WPair G f (x+1) a 0 := by
    apply shift
    apply (H.2.and_eventually Y).mono
    rintro s ⟨⟨g,_,e⟩,q⟩
    have gs := h.next g
    have := h.adj _ gs
    have : f (s+1+1) ≠ b := fun k => q (k ▸ h.present _ (h.next gs))
    exact ⟨gs,e,by omega⟩
  exact w (h.swap _ _ _ ha hb ne ⟨V,U⟩).2

omit h in
private lemma near (x : ℝ) : ∀ᶠ s in 𝓝 x, x-1 < s ∧ s < x+1 :=
  (lt_mem_nhds (by linarith : x-1 < x) : ∀ᶠ s in 𝓝 x, x-1 < s).and
    (gt_mem_nhds (by linarith : x < x+1))

private lemma bound (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) (H : WSwap G f x a)
    (gs : s ∈ G) (fs : f s = a) : sn s x * sn s (x+1) ≤ 0 := by
  obtain ⟨X,Y,Z⟩ := h.three ha hb ne H
  have A := left H.1
  have B := h.right H.2
  -- There must be a genuine sample strictly between the two endpoints,
  -- even if one or both of the endpoints are generic.
  have mid : ∃ r ∈ G, f r = a ∧ x < r ∧ r < x+1 := by
    by_contra m
    obtain ⟨r,⟨gr,fr⟩,rl,rr⟩ := (A.and_eventually (near x)).exists
    obtain ⟨t,⟨gt,ft⟩,tl,tr⟩ := (B.and_eventually (near (x+1))).exists
    have ex : r = x := by
      rcases lt_trichotomy r x with k|k|k
      · have n : sn r x < 0 := neg k (by linarith)
        have p : sn r (x+1+1) < 0 := neg (by linarith) (by linarith)
        have q : 0 < sn (x+1) x := pos (by linarith) (by linarith)
        have w : sn (x+1) (x+1+1) < 0 := neg (by linarith) (by linarith)
        exact ((h.row ha hb ne gr fr B X Z).not_gt
          (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n p) (mul_neg_of_pos_of_neg q w))).elim
      · exact k
      · exact (m ⟨r,gr,fr,k,rr⟩).elim
    have ey : t = x+1 := by
      rcases lt_trichotomy t (x+1) with k|k|k
      · exact (m ⟨t,gt,ft,by linarith,k⟩).elim
      · exact k
      · have n : 0 < sn t (x+1) := pos k (by linarith)
        have p : sn t (x+1+1) < 0 := neg tr (by linarith)
        have q : sn x (x+1) < 0 := neg (by linarith) (by linarith)
        have w : sn x (x+1+1) < 0 := neg (by linarith) (by linarith)
        exact ((h.row ha hb ne gt ft A Y Z).not_gt
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg n p) (mul_pos_of_neg_of_neg q w))).elim
    subst r t
    exact h.adj _ gr (fr.trans ft.symm)
  obtain ⟨r,gr,fr,rl,rr⟩ := mid
  have n : 0 < sn r x := pos rl (by linarith)
  have p : sn r (x+1) < 0 := neg rr (by linarith)
  have q := h.signs a b ha hb ne _ _ _ _ gs gr fs fr X Y
  rw [mul_assoc _ (sn r x)] at q
  exact le_of_not_gt fun e => q.not_gt (mul_neg_of_pos_of_neg e (mul_neg_of_pos_of_neg n p))

omit h in
private lemma offL (H : sn s x * sn s (x+1) ≤ 0) (l : x-2 < s) (r : s < x) : False :=
  H.not_gt (mul_pos_of_neg_of_neg (neg r (by linarith)) (neg (by linarith) (by linarith)))

omit h in
private lemma offR (H : sn s x * sn s (x+1) ≤ 0) (l : x+1 < s) (r : s < x+3) : False :=
  H.not_gt (mul_pos (pos (by linarith) r) (pos l (by linarith)))

omit h in
private lemma slide (H : sn s x * sn s (x+1) ≤ 0) : sn (s+3) x * sn (s+3) (x+1) ≤ 0 := by
  have e (y : ℝ) : sn (s+3) y = -sn s y := by
    unfold sn
    rw [show (s+3-y)*(π/3) = (s-y)*(π/3)+π by ring,Real.sin_add_pi]
  rwa [e,e,neg_mul_neg]

private lemma noDouble (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) (H : WSwap G f x a)
    (K : WSwap G f (x+1+1) b) : False := by
  -- On (x+1,x+2) and its antipodal interval both locks are forbidden.
  have force : ∀ᶠ s in 𝓝 x, s ∈ G → s < x → f s = b ∧ f (s+1) ≠ 0 := by
    filter_upwards [near x] with s q gs less
    have g := h.next gs
    have w : s-1 ∈ G := (h.step _).mpr (by simpa using gs)
    have m : f (s+1+1) ≠ a := fun e => offR (h.bound ha hb ne H (h.next g) e)
      (by linarith) (by linarith)
    have n : f (s+1+1) ≠ b := fun e => offL (h.bound hb ha ne.symm K (h.next g) e)
      (by linarith) (by linarith)
    have u : f (s-1) ≠ a := fun e => offR (slide (h.bound ha hb ne H w e))
      (by linarith) (by linarith)
    have v : f (s-1) ≠ b := fun e => offL (slide (h.bound hb ha ne.symm K w e))
      (by linarith) (by linarith)
    have r : f s ≠ a := fun e => offL (h.bound ha hb ne H gs e) (by linarith) less
    have := h.adj _ g
    have ww := h.adj _ w
    rw [sub_add_cancel] at ww
    omega
  have freq : ∃ᶠ s in 𝓝 x, s ∈ G ∧ s < x := by
    intro no
    obtain ⟨δ,d,q⟩ := Metric.eventually_nhds_iff.mp no
    obtain ⟨s,gs,l,r⟩ := h.dense.exists_between (show x-δ < x by linarith)
    exact q (show dist s x < δ by rw [Real.dist_eq,abs_lt]; constructor <;> linarith) ⟨gs,r⟩
  rcases h.dichotomy with d|d
  · exact apart d ha hb ne (left H.1)
      ((freq.and_eventually force).mono fun _ q => ⟨q.1.1,(q.2 q.1.1 q.1.2).1⟩)
  · obtain ⟨s,⟨gs,l⟩,p⟩ := (freq.and_eventually force).exists
    exact hb ((p gs l).1.symm.trans ((d _ gs).resolve_right (p gs l).2))

private lemma extend (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) (H : WSwap G f x a) :
    WPair G f (x+1) a 0 := by
  have A := h.right H.2
  rcases h.dichotomy with d|d
  · have no : ¬ WLim G f (x+1) b := apart d ha hb ne A
    have Z : ∃ᶠ s in 𝓝 (x+1+1), s ∈ G ∧ f s ≠ b := by
      by_contra notZ
      apply (h.exclude (x+1+1) b ?_).2
      · simpa using (h.swap _ _ _ ha hb ne H).2
      · filter_upwards [not_frequently.mp notZ] with s q gs
        exact by_contra fun e => q ⟨gs,e⟩
    have Y : ∃ᶠ s in 𝓝 (x+1), s ∈ G ∧ f (s+1) ≠ b := by
      have c := (show Continuous (fun s : ℝ => s-1) by fun_prop).tendsto (x+1+1)
      simp only [add_sub_cancel_right] at c
      apply c.frequently
      apply Z.mono
      intro s q
      simp only [sub_add_cancel]
      exact ⟨(h.step _).mpr (by simpa using q.1),q.2⟩
    apply ((Y.and_eventually (not_frequently.mp no)).and_eventually (near _)).mono
    rintro s ⟨⟨⟨gs,n⟩,p⟩,l,r⟩
    have u : f (s+1) ≠ a := fun e => offR (h.bound ha hb ne H (h.next gs) e)
      (by linarith) (by linarith)
    have := h.adj _ gs
    have : f s ≠ b := fun e => p ⟨gs,e⟩
    exact ⟨gs,by omega,by omega⟩
  · exact A.mono fun s q => ⟨q.1,q.2,(d s q.1).resolve_left (q.2 ▸ ha)⟩

-- A swap could only avoid generating a second one if a specified word
-- occurred exactly at the switching time and nowhere nearby.
private lemma endpoint (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) (H : WSwap G f x a) :
    x+1 ∈ G ∧ f (x+1) = a := by
  by_contra bad
  apply h.noDouble ha hb ne H
  have V : WPair G f (x+1+1) 0 b := by
    apply shift
    apply ((h.extend ha hb ne H).and_eventually (near _)).mono
    rintro s ⟨⟨gs,fs,e⟩,l,r⟩
    have lt : s < x+1 := by
      rcases lt_trichotomy s (x+1) with k|k|k
      · exact k
      · exact (bad (k ▸ (show s ∈ G ∧ f s = a from ⟨gs,fs⟩))).elim
      · exact (offR (h.bound ha hb ne H gs fs) k (by linarith)).elim
    have u : f (s+1+1) ≠ a := fun q => offR (h.bound ha hb ne H (h.next (h.next gs)) q)
      (by linarith) (by linarith)
    have := h.adj _ (h.next gs)
    exact ⟨h.next gs,e,by omega⟩
  refine ⟨?_,V⟩
  have n : ∀ᶠ s in 𝓝 (x+1+1), s ∈ G → f s = b → f (s+1) = 0 := by
    rcases h.dichotomy with d|d
    · have no : ¬ WLim G f (x+1+1+1) a := apart d hb ha ne.symm (h.right V)
      have u := (show Continuous (fun s : ℝ => s+1) by fun_prop).continuousAt
        (x:=x+1+1) |>.eventually (not_frequently.mp no)
      filter_upwards [u] with s ns gs e
      have na : f (s+1) ≠ a := fun q => ns ⟨h.next gs,q⟩
      have := h.adj _ gs
      omega
    · exact Eventually.of_forall fun s gs e => (d _ gs).resolve_left (e ▸ hb)
  apply shift; apply shift
  have N := (show Continuous (fun s : ℝ => s+1+1) by fun_prop).continuousAt
    (x:=x) |>.eventually n
  apply ((H.1.and_eventually (near _)).and_eventually N).mono
  rintro s ⟨⟨⟨g,_,e⟩,l,r⟩,p⟩
  have gs := h.next (h.next g)
  have u : f (s+1+1) ≠ a := fun q => offR (h.bound ha hb ne H gs q) (by linarith) (by linarith)
  have := h.adj _ (h.next g)
  have z : f (s+1+1) = b := by omega
  exact ⟨gs,z,p gs z⟩

private lemma back (gs : s ∈ G) : s-1 ∈ G := (h.step _).mpr (by simpa using gs)

private lemma reversePair (H : WPair G f x a b) :
    WPair {t | -t ∈ G} (fun t => f (-t)) (-(x+1)) b a := by
  apply (show Continuous (fun s : ℝ => -(s+1)) by fun_prop).tendsto x |>.frequently
  apply H.mono
  rintro s ⟨g,m,n⟩
  simp only [mem_ofPred_eq,neg_neg,show -(-(s+1)+1) = s by ring]
  exact ⟨h.next g,n,m⟩

private lemma reverse : WordRules {t | -t ∈ G} (fun t => f (-t)) (fun t => P (-t)) := by
  have e (t : ℝ) : -(t+1) = -t-1 := by ring
  have j (t : ℝ) : -(t-1) = -t+1 := by ring
  have r (s : ℝ) (gs : -s ∈ G) : -(s+1) ∈ G := e s ▸ h.back gs
  have l (s : ℝ) (gs : -s ∈ G) : f (-s) ≠ f (-(s+1)) := by
    have q := h.adj _ (r s gs)
    rw [e,sub_add_cancel] at q
    rw [e]; exact q.symm
  refine ⟨?_,?_,fun a => (h.closed a).preimage continuous_neg,fun t g => h.present _ g,l,?_,?_,?_,?_⟩
  · intro x
    apply mem_closure_iff_frequently.mpr
    have c := continuous_neg.tendsto (-x)
    rw [neg_neg] at c
    apply c.frequently
    exact (mem_closure_iff_frequently.mp (h.dense (-x))).mono fun s gs => by simpa
  · intro t
    exact ⟨r t, fun g => by simpa only [mem_ofPred_eq,e,sub_add_cancel] using h.next (s:=-(t+1)) g⟩
  · intro t a w
    have c := continuous_neg.tendsto (-t)
    rw [neg_neg] at c
    have q := h.exclude (-t) a (by simpa only [mem_ofPred_eq,neg_neg] using c.eventually w)
    rw [e,j]; exact q.symm
  · intro t a b na nb n W
    have pair {i k : Fin 3} (w : WPair {s | -s ∈ G} (fun s => f (-s)) t i k) :
        WPair G f (-(t+1)) k i := by
      apply (show Continuous (fun s : ℝ => -(s+1)) by fun_prop).tendsto t |>.frequently
      apply w.mono
      rintro s ⟨g,m,n⟩
      exact ⟨r s g,n,by rwa [e,sub_add_cancel]⟩
    have q := h.swap _ _ _ na nb n ⟨pair W.2,pair W.1⟩
    rw [e,sub_add_cancel] at q
    rw [e]; exact q.symm
  · rcases h.dichotomy with d|d
    · left; intro t w
      have rev {a : Fin 3} (v : WLim {s | -s ∈ G} (fun s => f (-s)) t a) : WLim G f (-t) a :=
        (continuous_neg.tendsto t).frequently v
      exact d _ ⟨rev w.1,rev w.2⟩
    · right; intro t g
      have q := d _ (r t g)
      rw [e,sub_add_cancel] at q
      rw [e]; exact q.symm
  · intro a b na nb n s t x y gs gt fs ft u v
    have w := h.signs _ _ na nb n (-s) (-t) (-x) (-y) gs gt fs ft u v
    have q (i j : ℝ) : sn (-i) (-j) = -sn i j := by
      rw [sn,sn,show -i - -j = -(i-j) by ring,neg_mul,Real.sin_neg]
    simpa only [q,neg_mul_neg,mul_neg,neg_mul,neg_neg] using w

end WordRules

/-- There is no angular word satisfying the two-lock sign and switch rules. -/
theorem wordImpossible {G : Set ℝ} {f : ℝ → Fin 3} {P : ℝ → Fin 3 → Prop}
    (h : WordRules G f P) : False := by
  obtain ⟨x,a,ha,H⟩ := h.dichotomy.elim h.firstCase h.secondCase
  obtain ⟨b,hb,n⟩ : ∃ b : Fin 3, b ≠ 0 ∧ a ≠ b := by
    by_cases p : a = 1
    · exact ⟨2,by decide,by omega⟩
    · exact ⟨1,by decide,p⟩
  obtain ⟨g,m⟩ := h.endpoint ha hb n H
  have q := h.reverse.endpoint ha hb n (x:=-(x+1)) ⟨h.reversePair H.2,h.reversePair H.1⟩
  simp only [mem_ofPred_eq,show -(-(x+1)+1) = x by ring] at q
  exact h.adj _ q.1 (q.2.trans m.symm)

end Erdos508.Geom

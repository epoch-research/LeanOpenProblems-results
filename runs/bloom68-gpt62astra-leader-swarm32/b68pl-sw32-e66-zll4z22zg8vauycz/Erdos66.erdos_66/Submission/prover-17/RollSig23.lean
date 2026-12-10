import Submission.NearFrame23
import Submission.PacketData23
import Submission.RollCore

/-! # Lifting common-window packet profiles to actual natural-number edge matrices -/
namespace Erdos66.Roll
open Finset NearFrame
open scoped Classical
variable (M : Model)

/-- Everything local to one endpoint outside a tested subwindow. -/
def Model.shellCheck23 (J : Finset ℕ) (t a : ℕ) (i : Key) : Prop :=
  M.N t ≤ a ∧ a < M.N (t+1) ∧ i.t=t ∧ i.lo=a%M.L t ∧ i.hi=a/M.U t ∧
  i.tags.length=t-M.left t ∧ ∀ c ∈ M.wall t, c∉J →
    M.cellOK23 c (M.label t a) (M.ktag23 t i c) (M.dig23 c a)

def Model.coreCheck23 (J : Finset ℕ) (t a ia : ℕ) (i : Key) : Prop :=
  ∀ c ∈ J, M.cellOK23 c ia (M.ktag23 t i c) (M.dig23 c a)

theorem Model.keyRaw_cover23 (t a : ℕ) (i : Key) (J : Finset ℕ) (hJ : J ⊆ M.wall t) :
    (M.N t ≤ a ∧ a < M.N (t+1) ∧ M.raw t a ∧ M.key t a=i) ↔
    M.shellCheck23 J t a i ∧ M.coreCheck23 J t a (M.label t a) i := by
  rw [M.raw_key_iff23]
  dsimp only [shellCheck23,coreCheck23]
  grind

private lemma lift_mod {x y R L : ℕ} (h : x % R = y % R) (d : L∣R) : x%L=y%L := by
  rw [←Nat.mod_mod_of_dvd x d, h,Nat.mod_mod_of_dvd y d]
private lemma lift_div {x y H V : ℕ} (h : x / H = y / H) (d : H∣V) : x/V=y/V := by
  obtain ⟨k,rfl⟩ := d
  simp only [←Nat.div_div_eq_div_mul,h]
private lemma lift_le {x y H V : ℕ} (hH : 0<H) (h : x / H = y / H) (d : H∣V) : V≤x ↔ V≤y := by
  obtain ⟨k,rfl⟩ := d
  simp only [Nat.mul_comm H, ←Nat.le_div_iff_mul_le hH, h]
private lemma low_dig {R a b c : ℕ} (d : M.U (c+1) ∣ R) (h : a%R=b%R) : M.dig23 c a = M.dig23 c b := by
  have H := lift_mod h d
  simpa only [M.U_succ,Nat.mod_mul_right_div_self, Model.dig23,Model.block] using congrArg (· / M.U c) H
private lemma hi_dig {H a b c : ℕ} (d : H ∣ M.U c) (h : a/H=b/H) : M.dig23 c a = M.dig23 c b :=
  congrArg (· % M.rad c) (lift_div h d)

/-- Holding an outer frame fixed makes all epoch and noncommon digit tests constant. -/
theorem Model.shellCheck23_congr {R H a b t : ℕ} (i : Key) (J : Finset ℕ)
    (hH : 0<H) (hlo : a%R=b%R) (hhi : a/H=b/H)
    (hr : M.L t ∣ R) (hk : M.k t∣R) (hU : H ∣ M.U t)
    (sep : ∀ c ∈ M.wall t, c ∉ J → M.U (c+1) ∣ R ∨ H ∣ M.U c) :
    M.shellCheck23 J t a i ↔ M.shellCheck23 J t b i := by
  have hN := lift_le hH hhi (hU.trans (M.U_dvd_N t))
  have hN' := lift_le hH hhi ((hU.trans (M.U_dvd_U (Nat.le_succ t))).trans (M.U_dvd_N _))
  change M.N (t+1) ≤ a ↔ M.N (t+1) ≤ b at hN'
  have hiff : a<M.N (t+1) ↔ b<M.N (t+1) := by omega
  dsimp only [shellCheck23,label]
  rw [hN,hiff,lift_mod hlo hr,lift_div hhi hU,lift_mod hlo hk]
  repeat' apply and_congr_right; intro
  exact forall_congr' (fun c ↦ forall_congr' (fun hc ↦ forall_congr' (fun hnc ↦ by
    rcases sep c hc hnc with h|h
    · rw [low_dig M h hlo]
    · rw [hi_dig M h hhi])))

/-- Inside the common window the actual digit depends only on `mid R C a`. -/
private theorem mid_dig {c R C a b : ℕ} (hR : 0<R) (low : R∣M.U c)
    (hi : M.U (c+1) ∣ R*C) (h : mid R C a = mid R C b) : M.dig23 c a = M.dig23 c b := by
  obtain ⟨r,hr⟩ := low
  rw [M.U_succ, hr,mul_assoc] at hi
  obtain ⟨s, hs⟩ := hi
  have hd : r*M.rad c ∣ C := ⟨s,by rw [mul_assoc] at hs; exact Nat.eq_of_mul_eq_mul_left hR hs⟩
  have H := lift_mod h hd
  simpa only [Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← hr, Model.dig23,Model.block]
    using congrArg (· / r) H

/-- Build the middle predicate for a pair of key indices. Its input coordinates are in
`[0,C)` with place value `R`. -/
def Model.centerCheck23 (J : Finset ℕ) (R t s ia ib : ℕ) (i j : Key) (x y : ℕ) : Prop :=
  ∀ c ∈ J, M.cellOK23 c ia (M.ktag23 t i c) (M.dig23 c (R*x)) ∧
           M.cellOK23 c ib (M.ktag23 s j c) (M.dig23 c (R*y))

/-- Label-only condition for bad packets, for comparison on target profiles. -/
def Model.badIJ23 (n t s ia ib : ℕ) : Prop :=
  ∃ c ∈ M.wall t ∩ M.wall s, ∃ d e : Fin 2,
    M.collision c ia ib (complement (M.p c) (M.x c n) d) (complement (M.p c) (M.y c n) e)

theorem Model.bad_iffIJ23 (n t s a b : ℕ) :
    M.bad n t s a b ↔ M.badIJ23 n t s (M.label t a) (M.label s b) := Iff.rfl

/-- General label-level exclusions, including either orientation of the collision test.
Excluding loops is symmetric, independently of the order of labels. -/
def Model.checkPair23 (t s : ℕ) (i j : Key) (F : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  (M.N t ≤ a ∧ a < M.N (t+1) ∧ M.raw t a ∧ M.key t a=i) ∧
  (M.N s ≤ b ∧ b < M.N (s+1) ∧ M.raw s b ∧ M.key s b=j) ∧
  ¬M.diag t s a b ∧ F (M.label t a) (M.label s b)

theorem Model.edges_eq_frame23 {R C t s : ℕ} (hR : R=M.L s) (hRC : R*C=M.U t)
    (n : ℕ) (i j : Key) (F : ℕ → ℕ → Prop) :
    M.edges t s (M.pairs n t s (fun a b ↦ ¬M.diag t s a b ∧ F (M.label t a) (M.label s b))) i j =
    (framePairs R C n i.hi j.lo (M.checkPair23 t s i j F)).card := by
  classical
  apply congrArg Finset.card
  ext e
  simp only [Model.pairs,framePairs,mem_filter]
  have hhi (hk : M.key t e.1=i) : top R C e.1=i.hi := by
    rw [top_eq_quot,hRC]; exact congrArg Key.hi hk
  have hlo (hk : M.key s e.2=j) : e.2%R=j.lo := by rw [hR]; exact congrArg Key.lo hk
  dsimp only [Model.checkPair23]
  tauto

private theorem diag_slot23 {R H t s a b a' b' : ℕ} (hR : M.L t∣R) (hH : H∣M.U t)
    (al : a%R=a'%R) (ah : a/H=a'/H) (bl : b%R=b'%R) (bh : b/H=b'/H) :
    M.diag t s a b ↔ M.diag t s a' b' := by
  simp [Model.diag,Model.loop,lift_mod al hR,lift_mod bl hR,lift_div ah hH,lift_div bh hH]

/-- Apply an arbitrary (label-only) filter after disjointly factoring off all outer-slot
predicates. The layout parameters are kept general, so reversal of the bad-label test is fine. -/
theorem Model.checkPair23_assemble {R C t s : ℕ} (i j : Key) (F : ℕ → ℕ → Prop)
    (hR : 0<R) (hC : 0<C) (J : Finset ℕ) (hJ : J ⊆ M.wall t) (hJ' : J ⊆ M.wall s)
    (lA : M.L t∣R) (lB : M.L s∣R) (kA : M.k t∣R) (kB : M.k s∣R)
    (uA : R*C∣M.U t) (uB : R*C∣M.U s)
    (com : ∀ c∈J, R∣M.U c ∧ M.U (c+1)∣R*C)
    (onlyA : ∀ c∈M.wall t, c∉J → M.U (c+1)∣R ∨ R*C∣M.U c)
    (onlyB : ∀ c∈M.wall s, c∉J → M.U (c+1)∣R ∨ R*C∣M.U c)
    {al bl x y : ℕ} (hal : al<R) (hbl : bl<R) (hx : x<C) (hy : y<C) (ah bh : ℕ) :
    let A := assemble R C al x ah; let A₀ := assemble R C al 0 ah
    let B := assemble R C bl y bh; let B₀ := assemble R C bl 0 bh
    M.checkPair23 t s i j F A B ↔
      (M.shellCheck23 J t A₀ i ∧ M.shellCheck23 J s B₀ j ∧ ¬M.diag t s A₀ B₀ ∧ F (al%M.k t) (bl%M.k s)) ∧
        M.centerCheck23 J R t s (al%M.k t) (bl%M.k s) i j x y := by
  intro A A₀ B B₀
  obtain ⟨al',hx',ah'⟩ := digits_assemble hal hx ah
  obtain ⟨bl',hy',bh'⟩ := digits_assemble hbl hy bh
  obtain ⟨al₀,_,ah₀⟩ := digits_assemble hal hC ah
  obtain ⟨bl₀,_,bh₀⟩ := digits_assemble hbl hC bh
  simp only [top_eq_quot] at ah' bh' ah₀ bh₀
  have Al : A%R=A₀%R := al'.trans al₀.symm
  have Ah : A/(R*C)=A₀/(R*C) := ah'.trans ah₀.symm
  have Bl : B%R=B₀%R := bl'.trans bl₀.symm
  have Bh : B/(R*C)=B₀/(R*C) := bh'.trans bh₀.symm
  have hH := Nat.mul_pos hR hC
  have ha := M.shellCheck23_congr i J hH Al Ah lA kA uA onlyA
  have hb := M.shellCheck23_congr j J hH Bl Bh lB kB uB onlyB
  have ldA : M.label t A = al%M.k t := by
    change A%M.k t=al%M.k t; rw [←Nat.mod_mod_of_dvd A kA]; exact congrArg (·%M.k t) al'
  have ldB : M.label s B = bl%M.k s := by
    change B%M.k s=bl%M.k s; rw [←Nat.mod_mod_of_dvd B kB]; exact congrArg (·%M.k s) bl'
  have hmA : mid R C A = mid R C (R*x) := by simpa [mid,Nat.mul_div_right _ hR,Nat.mod_eq_of_lt hx] using hx'
  have hmB : mid R C B = mid R C (R*y) := by simpa [mid,Nat.mul_div_right _ hR,Nat.mod_eq_of_lt hy] using hy'
  have digA : ∀ d∈J, M.dig23 d A = M.dig23 d (R*x) := fun d hd ↦ mid_dig M hR (com d hd).1 (com d hd).2 hmA
  have digB : ∀ d∈J, M.dig23 d B = M.dig23 d (R*y) := fun d hd ↦ mid_dig M hR (com d hd).1 (com d hd).2 hmB
  simp only [checkPair23,M.keyRaw_cover23 t A i J hJ,M.keyRaw_cover23 s B j J hJ',ldA,ldB,ha,hb,
    diag_slot23 M lA uA Al Ah Bl Bh,coreCheck23,centerCheck23]
  grind

def Model.cap23 (t s : ℕ) := M.U t / M.L s

def Model.ia23 (q kt r : ℕ) := (r%q)%kt
def Model.ib23 (q ks n r : ℕ) := (complement q (n%q) (r%q))%ks

/-- The middle-dependent statistic. The earlier label is `ia`, the later is `ib`. -/
noncomputable def Model.innerStat23 (n t s ia ib : ℕ) (i j : Key) (cin cout : ℕ) : ℕ :=
    (middlePairs (M.cap23 t s) (mid (M.L s) (M.cap23 t s) n) cin cout
        (M.centerCheck23 (M.shared23 t s) (M.L s) t s ia ib i j)).card

private theorem middle_factor {C x cin cout : ℕ} {A : Prop} {P Q : ℕ → ℕ → Prop}
    (h : ∀ a<C,∀ b<C,P a b ↔ A ∧ Q a b) :
    (middlePairs C x cin cout P).card = if A then (middlePairs C x cin cout Q).card else 0 := by
  classical
  split_ifs with hA
  · apply congrArg Finset.card
    ext ⟨a,b⟩; simp only [middlePairs,mem_filter,mem_univ,true_and]; rw [h a a.isLt b b.isLt]; simp [hA]
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ he
    exact hA ((h a a.isLt b b.isLt).mp (mem_filter.mp he).2.2).1

private theorem comp_add_of_dvd23 {R q n al bl : ℕ} (hq : q∣R) (hpos : 0<q)
    (h : al+bl=n%R+R*into bl (n%R)) : complement q (n%q) (al%q) = bl%q := by
  have ha := Nat.mod_lt al hpos
  have hb := Nat.mod_lt bl hpos
  have H := congrArg (·%q) h
  have heq : (al%q+bl%q)%q=n%q := by
    rw [←Nat.add_mod,H,Nat.add_mod, Nat.mod_eq_zero_of_dvd (hq.trans (dvd_mul_right ..)), Nat.add_zero,
      Nat.mod_mod,Nat.mod_mod_of_dvd _ hq]
  unfold complement
  by_cases hz : al%q+bl%q<q
  · rw [Nat.mod_eq_of_lt hz] at heq
    rw [show n%q+q-al%q = bl%q+q by omega]; simp
  · rw [Nat.mod_eq_sub_mod (by omega : q≤al%q+bl%q), Nat.mod_eq_of_lt (by omega)] at heq
    rw [show n%q+q-al%q=bl%q by omega]; simp

theorem Model.range23_info {t s : ℕ} (hs : t ≤ s) (hl : M.left t≤M.left s) (hmid : M.left s≤t) :
    let R:=M.L s; let C:=M.cap23 t s; let J:=M.shared23 t s
    0<C ∧ R*C=M.U t ∧ M.L t ∣ R ∧ J⊆M.wall t ∧ J⊆M.wall s ∧
    (∀ c∈J, R∣M.U c ∧ M.U (c+1)∣R*C) ∧
    (∀ c∈M.wall t,c∉J → M.U (c+1)∣R ∨ R*C∣M.U c) ∧
    (∀ c∈M.wall s,c∉J → M.U (c+1)∣R ∨ R*C∣M.U c) := by
  dsimp only
  have hd : M.L s∣M.U t := M.U_dvd_U hmid
  have mC : M.L s*M.cap23 t s=M.U t := Nat.mul_div_cancel' hd
  have posC : 0 < M.cap23 t s := by by_contra! h; have := M.U_pos t; rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at mC; omega
  refine ⟨posC,mC,M.U_dvd_U hl,?_,?_,?_,?_,?_⟩
  · exact fun c hc ↦ mem_Ico.mpr ⟨hl.trans (mem_Ico.mp hc).1,(mem_Ico.mp hc).2⟩
  · exact fun c hc ↦ mem_Ico.mpr ⟨(mem_Ico.mp hc).1,Nat.lt_of_lt_of_le (mem_Ico.mp hc).2 hs⟩
  · intro c hc; rw [mC]; exact ⟨M.U_dvd_U (mem_Ico.mp hc).1,M.U_dvd_U (mem_Ico.mp hc).2⟩
  · intro c hc hn; simp only [wall,shared23,mem_Ico] at hc hn
    exact Or.inl (M.U_dvd_U (by omega : c+1 ≤ M.left s))
  · intro c hc hn; simp only [wall,shared23,mem_Ico] at hc hn
    rw [mC]; exact Or.inr (M.U_dvd_U (by omega))

/-- The outer factor in a given carry branch after the edge weight is split. -/
def Model.outerStat23 (n t s : ℕ) (i j : Key) (cout : ℕ) (F : ℕ → ℕ → Prop) : Prop :=
  let R:=M.L s; let C:=M.cap23 t s; let al:=lower R j.lo (n%R); let bh:=n/M.U t-i.hi-cout
  let A:=assemble R C al 0 i.hi; let B:=assemble R C j.lo 0 bh
  i.hi+cout ≤ n/M.U t ∧
    M.shellCheck23 (M.shared23 t s) t A i ∧ M.shellCheck23 (M.shared23 t s) s B j ∧
    ¬M.diag t s A B ∧ F (al%M.k t) (j.lo%M.k s)

/-- Exact actual model edge matrix in terms of middle packets and two coarse indices. -/
theorem Model.edges_formula23 {t s : ℕ} (hst : t ≤ s) (hl : M.left t≤M.left s)
    (hmid : M.left s≤t) (kA : M.k t∣M.L s) (kB : M.k s∣M.L s)
    (n : ℕ) (F : ℕ → ℕ → Prop) (i j : Key) :
    M.edges t s (M.pairs n t s fun a b ↦ ¬M.diag t s a b ∧ F (M.label t a) (M.label s b)) i j =
    if j.lo < M.L s then ∑ c : Fin 2,
      if M.outerStat23 n t s i j c.val F then
        M.innerStat23 n t s ((lower (M.L s) j.lo (n%M.L s)) % M.k t) (j.lo%M.k s) i j
          (into j.lo (n%M.L s)) c.val else 0
    else 0 := by
  classical
  obtain ⟨hc,hRC,lA,hJ,hJ',com,onlyA,onlyB⟩ := M.range23_info hst hl hmid
  have uA : M.L s*M.cap23 t s ∣ M.U t := hRC.symm ▸ dvd_rfl
  have uB := uA.trans (M.U_dvd_U hst)
  rw [M.edges_eq_frame23 rfl hRC]
  split_ifs with hb
  · rw [card_framePairs (M.L_pos _) hc _ _ _ hb]
    apply sum_congr rfl
    intro c _
    simp only [top_eq_quot,hRC,outerStat23,innerStat23]
    by_cases ht : i.hi+c.val ≤ n/M.U t
    · simp only [ht,ite_true,true_and]
      have H := middle_factor (x := mid (M.L s) (M.cap23 t s) n) (cin := into j.lo (n % M.L s)) (cout := c.val) (fun x hx y hy ↦
        M.checkPair23_assemble i j F (M.L_pos s) hc (M.shared23 t s) hJ hJ' lA dvd_rfl kA kB
          uA uB com onlyA onlyB (lower_lt hb (Nat.mod_lt n (M.L_pos s))) hb hx hy i.hi (n/M.U t-i.hi-c.val))
      split_ifs with hh <;> simpa [hh] using H
    · simp [ht]
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hb ((mem_filter.mp he).2.2.1 ▸ Nat.mod_lt e.2 (M.L_pos s))

/-- The whole ordered edge matrix for an arbitrary target/label exclusion rule.
In particular, `F ia ib := ¬ M.badIJ23 n t s ia ib` gives the exact good matrix,
and one can instead test the swapped bad condition for the reversed ordered slice. -/
noncomputable def Model.edgeTable23 (n t s : ℕ) (F : ℕ → ℕ → Prop) : Key → Key → ℕ :=
  M.edges t s (M.pairs n t s fun a b ↦ ¬M.diag t s a b ∧ F (M.label t a) (M.label s b))

theorem Model.edges_eq_of_profile23 {t s q n n' : ℕ} (hst : t ≤ s) (hl : M.left t≤M.left s)
    (hmid : M.left s≤t) (hq : 0<q) (kA : M.k t∣q) (kB : M.k s∣q) (qR : q∣M.L s)
    (F F' : ℕ → ℕ → Prop) (hlo : n%M.L s=n'%M.L s) (hhi : n/M.U t=n'/M.U t)
    (hF : ∀ r<q, F (r%M.k t) (complement q (n%q) r %M.k s) ↔
                     F' (r%M.k t) (complement q (n%q) r %M.k s))
    (hsig : ∀ r<q, ∀ i j din, din<2 → ∀ dout, dout<2 →
      let ia:=r%M.k t; let ib:=complement q (n%q) r %M.k s
      M.innerStat23 n t s ia ib i j din dout=M.innerStat23 n' t s ia ib i j din dout) :
    M.edgeTable23 n t s F = M.edgeTable23 n' t s F' := by
  funext i j
  simp only [edgeTable23,M.edges_formula23 hst hl hmid (kA.trans qR) (kB.trans qR)]
  split_ifs with hb
  · apply sum_congr rfl; intro d _
    let al := lower (M.L s) j.lo (n%M.L s)
    let r := al %q
    have hr : r<q := Nat.mod_lt _ hq
    have hi₁ : r%M.k t=al%M.k t := Nat.mod_mod_of_dvd _ kA
    have hi₂ : complement q (n%q) r %M.k s=j.lo%M.k s := by
      rw [show complement q (n%q) r=j.lo%q from comp_add_of_dvd23 qR hq (lower_add hb)]
      exact Nat.mod_mod_of_dvd _ kB
    have hff := hF r hr
    rw [hi₁,hi₂] at hff
    have hh := hsig r hr i j (into j.lo (n%M.L s)) (by have := into_le_one j.lo (n%M.L s); omega) d.val d.isLt
    dsimp only at hh
    rw [hi₁,hi₂] at hh
    have he : M.outerStat23 n t s i j d.val F ↔ M.outerStat23 n' t s i j d.val F' := by
      dsimp only [outerStat23]
      rw [←hlo,←hhi]
      exact and_congr_right (fun _ ↦ and_congr_right (fun _ ↦ and_congr_right (fun _ ↦ and_congr_right (fun _ ↦ hff))))
    by_cases H : M.outerStat23 n t s i j d.val F
    · rw [if_pos H, if_pos (he.mp H), ←hlo]; exact hh
    · rw [if_neg H, if_neg (he.not.mp H)]
  · rfl

/-- The actual ordered, nonloop, nonbad `Model` graph. -/
noncomputable def Model.goodGraph23 (n t s : ℕ) :=
  M.edges t s (M.pairs n t s fun a b ↦ ¬M.diag t s a b ∧ ¬M.bad n t s a b)

theorem Model.goodGraph23_forward (n t s : ℕ) :
    M.goodGraph23 n t s = M.edgeTable23 n t s (fun ia ib ↦ ¬M.badIJ23 n t s ia ib) := rfl

/-- For reversed stages transpose the matrix, but do *not* swap which endpoint hue is
tested for a collision. -/
theorem Model.goodGraph23_swap (n s t : ℕ) (i j : Key) :
    M.goodGraph23 n s t j i = M.edgeTable23 n t s (fun ia ib ↦ ¬M.badIJ23 n s t ib ia) i j := by
  classical
  unfold goodGraph23 edgeTable23 edges
  have ds (a b : ℕ) : M.diag s t b a ↔ M.diag t s a b := by
    by_cases h : s=t
    · subst s; simp [diag,loop,eq_comm]
    · simp [diag,h,Ne.symm h]
  have anti (a b : ℕ) : (a,b) ∈ antidiagonal n ↔ (b,a) ∈ antidiagonal n := by simp [Nat.add_comm]
  apply card_bij (fun e _ ↦ e.swap)
  · rintro ⟨a,b⟩ he
    simp only [pairs,mem_filter, Prod.swap_prod_mk, bad_iffIJ23] at he ⊢
    rw [←anti a b, ←ds]; tauto
  · intro e he f hf hef; exact Prod.swap_injective hef
  · rintro ⟨a,b⟩ he
    refine ⟨(b,a),?_,rfl⟩
    simp only [pairs,mem_filter,bad_iffIJ23] at he ⊢
    rw [←anti a b, ds]; tauto

end Erdos66.Roll

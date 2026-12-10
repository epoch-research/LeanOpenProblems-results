import Submission.Trace
import Submission.RLRoute

/-! Self-contained finishing block for the two-short-poles routing argument. Only
`Submission.Trace` and the route certificate definitions are needed. -/
open Finset SimpleGraph Erdos571.PathCount
open scoped Classical
namespace Erdos571.ShortPolePortable
variable {E U V : Type*} {G : SimpleGraph V} {k l : ℕ}

/-- A rich pair can be joined by a path avoiding any specified small set of internal vertices. -/
def Rich (G : SimpleGraph V) (B k : ℕ) (x y : V) : Prop :=
  ∀ s : Finset V, s.card ≤ B → ∃ p : Trace G k,
    Function.Injective p.atPos ∧ first p = x ∧ last p = y ∧
    ∀ i : Fin (k+1), 0 < i.val → i.val < k → p i ∉ s

lemma Rich.symm {B} {x y : V} (h : Rich G B k x y) : Rich G B k y x := by
  intro s hs
  obtain ⟨p,hp,hx,hy,ha⟩ := h s hs
  refine ⟨rev p, ?_, by rw [first_rev, hy], ?_, ?_⟩
  · intro i j he
    have := congrArg Fin.val (hp he)
    simp at this; apply Fin.ext; omega
  · simpa [last,first,Fin.last] using hx
  · intro i hi hk
    exact ha ⟨k-i.val, by omega⟩ (by change 0 < k-i.val; omega) (by change k-i.val < k; omega)
noncomputable def verts (p : Trace G k) : Finset V := univ.image p.atPos
lemma mem_verts {p : Trace G k} {x : V} : x ∈ verts p ↔ ∃ i, p i=x := by simp [verts]
lemma at_mem_verts (p : Trace G k) (i) : p i ∈ verts p := mem_verts.mpr ⟨i,rfl⟩
lemma card_verts (p : Trace G k) : #(verts p) ≤ k+1 := by simpa [verts] using card_image_le (f:=p.atPos) (s:=univ)

def cat (p : Trace G k) (q : Trace G l) (e : last p = first q) : Trace G (k+l) where
  atPos i := if hi : i.val ≤ k then p ⟨i.val,by omega⟩ else q ⟨i.val-k,by omega⟩
  step i := by
    by_cases hi : i.val < k
    · simp only [Fin.val_castSucc,Fin.val_succ,dif_pos hi.le,dif_pos (show i.val+1 ≤ k by omega)]
      exact p.step ⟨i.val,hi⟩
    · by_cases heq : i.val=k
      · simp only [Fin.val_castSucc,Fin.val_succ,heq,le_refl,dif_pos, Nat.not_add_one_le_self,dif_neg,
          Nat.add_sub_cancel_left]; change G.Adj (last p) _; rw [e]; exact q.step ⟨0,by omega⟩
      · have ha : k < i.val := by omega
        simp only [Fin.val_castSucc,Fin.val_succ,dif_neg ha.not_ge,dif_neg (show ¬i.val+1 ≤ k by omega)]
        convert q.step ⟨i.val-k,by omega⟩ using 2 <;> congr 1 <;> omega

lemma cat_left (p : Trace G k) (q : Trace G l) (e) (i : Fin (k+l+1)) (hi : i.val ≤ k) :
    cat p q e i = p ⟨i.val,by omega⟩ := dif_pos hi
lemma cat_right (p : Trace G k) (q : Trace G l) (e) (i : Fin (k+l+1)) (hi : k < i.val) :
    cat p q e i = q ⟨i.val-k,by omega⟩ := dif_neg hi.not_ge

@[simp] lemma first_cat (p : Trace G k) (q : Trace G l) (e) : first (cat p q e) = first p := by simp [first,cat]
@[simp] lemma last_cat (p : Trace G k) (q : Trace G l) (e) : last (cat p q e) = last q := by
  by_cases hl : l=0
  · subst l; rw [last,cat_left _ _ _ _ (by simp)]; exact e
  · rw [last,cat_right _ _ _ _ (by simp;omega)]; simp [last,Fin.last]

lemma cat_injective (p : Trace G k) (q : Trace G l) (e) (hp : Function.Injective p.atPos)
    (hq : Function.Injective q.atPos) (hd : ∀ i j, p i=q j → j.val=0) :
    Function.Injective (cat p q e).atPos := by
  intro i j h
  by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k
  · rw [cat_left _ _ _ _ hi, cat_left _ _ _ _ hj] at h
    have := congrArg Fin.val (hp h); exact Fin.ext this
  · rw [cat_left _ _ _ _ hi, cat_right _ _ _ _ (by omega)] at h
    have := hd _ _ h; dsimp at this; omega
  · rw [cat_left _ _ _ _ hj, cat_right _ _ _ _ (by omega)] at h
    have := hd _ _ h.symm; dsimp at this; omega
  · rw [cat_right _ _ _ _ (by omega : k < i.val), cat_right _ _ _ _ (by omega : k < j.val)] at h
    have := congrArg Fin.val (hq h); dsimp at this; apply Fin.ext; omega

/-- Internal vertices avoid the set `s`. -/
def Avoid (s : Finset V) (p : Trace G k) := ∀ i : Fin (k+1), 0 < i.val → i.val < k → p i ∉ s

lemma cat_avoid (p : Trace G k) (q : Trace G l) (e) {s : Finset V} (hp : Avoid s p)
    (hq : Avoid s q) (hm : last p ∉ s) : Avoid s (cat p q e) := by
  intro i hi hik
  rcases lt_trichotomy i.val k with h|h|h
  · rw [cat_left _ _ _ _ h.le]; exact hp _ hi h
  · rw [cat_left _ _ _ _ h.le]; simpa [h,last,Fin.last] using hm
  · rw [cat_right _ _ _ _ h]; apply hq _ (by change 0 < i.val-k;omega) (by change i.val-k < l;omega)

lemma seg_inj {p : Trace G k} (hp : Function.Injective p.atPos) (a b : ℕ) (h : a+b ≤ k) :
    Function.Injective (seg p a b h).atPos := by
  intro i j hij; have := congrArg Fin.val (hp hij); dsimp at this; apply Fin.ext; omega

/-- Replace each consecutive edge of an injective walk by a rich path of length `j`.
The new path does not hit any vertex of `s` internally. -/
lemma lift_segments {H : SimpleGraph V} (j : ℕ) {B : ℕ} (p : Trace H k) (hinj : Function.Injective p.atPos)
    (hr : ∀ i : Fin k, Rich G B j (p i.castSucc) (p i.succ)) (s : Finset V) (hp : Avoid s p)
    (hB : s.card+k*j+2*k+3 ≤ B) :
    ∃ q : Trace G (k*j), Function.Injective q.atPos ∧ first q=first p ∧ last q=last p ∧ Avoid s q := by
  classical
  induction k generalizing s with
  | zero =>
    refine ⟨⟨fun _ => first p,fun i => Fin.elim0 (i.cast (zero_mul j))⟩, ?_, rfl, rfl, ?_⟩
    · intro i j _; apply Fin.ext; omega
    · intro i _ hi; omega
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      have h := hr (0 : Fin 1) s (by omega)
      obtain ⟨q,hq,h1,h2,h3⟩ := h
      let P (l : ℕ) := ∃ q : Trace G l, Function.Injective q.atPos ∧ first q = first p ∧ last q = last p ∧ Avoid s q
      change P ((0+1)*j)
      rw [show (0+1)*j = j by simp]
      exact ⟨q,hq,h1,h2,h3⟩
    let p₀ := seg p 0 n (by omega)
    have he (i : Fin (n+1)) : p₀ i = p i.castSucc := by simp [p₀];rfl
    have h₀ : ∀ i : Fin n, Rich G B j (p₀ i.castSucc) (p₀ i.succ) := by
      intro i; simpa only [he,Fin.castSucc_succ] using hr i.castSucc
    let z := last p
    let s' := insert z s
    have hav : Avoid s' p₀ := by
      intro i hi hn'
      rw [he,mem_insert,not_or]
      exact ⟨hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega), hp i.castSucc hi (by simp;omega)⟩
    have hsize := card_insert_le z s
    obtain ⟨q,hq,hfirst,hlast,havq⟩ := ih p₀ (seg_inj hinj ..) h₀ s' hav (by dsimp [s'];nlinarith)
    have hpair := hr (Fin.last n)
    have hm : p (Fin.last n).castSucc = last q := (he _).symm.trans hlast.symm
    have hpair' : Rich G B j (last q) z := by simpa only [hm,Fin.succ_last] using hpair
    obtain ⟨r,hrinj,hrfirst,hrlast,hravoid⟩ := hpair' (s ∪ verts q) (by
      have := card_union_le s (verts q); have := card_verts q; nlinarith)
    have hzn : z ∉ verts q := by
      intro hz; obtain ⟨i,hi⟩ := mem_verts.mp hz
      rcases eq_or_ne i 0 with rfl|hi₀
      · have h₀ : first q = z := hi
        rw [hfirst, first, he] at h₀
        exact hinj.ne (by intro h; have := congrArg Fin.val h;simp at this) (h₀ : _ = p (Fin.last _))
      rcases eq_or_ne i (Fin.last (n*j)) with rfl|hi₁
      · have h₁ : last q = z := hi
        rw [hlast, last, he] at h₁
        exact hinj.ne (by intro h; have := congrArg Fin.val h; simp at this) (h₁ : _ = p (Fin.last _))
      · have hi' := havq i (by have ha : i.val ≠ 0 := fun h => hi₀ (Fin.ext h);omega)
            (by have ha : i.val ≠ n*j := fun h => hi₁ (Fin.ext h); omega)
        exact hi' (by change q i ∈ insert z s; rw [hi]; exact mem_insert_self z s)
    have hdis (i m) (him : q i=r m) : m.val=0 := by
      by_contra h
      rcases eq_or_ne m (Fin.last j) with rfl|h'
      · exact hzn (mem_verts.mpr ⟨i, him.trans hrlast⟩)
      · have hlt : m.val < j := by have ha : m.val ≠ j := fun h => h' (Fin.ext h);omega
        exact hravoid m (by omega) hlt (mem_union_right _ (him ▸ at_mem_verts q i))
    rw [Nat.succ_mul]
    refine ⟨cat q r hrfirst.symm, cat_injective _ _ _ hq hrinj hdis, ?_, by simpa using hrlast, ?_⟩
    · simpa [first_cat, first, he] using hfirst
    · apply cat_avoid
      · exact fun i hi htop hqs => havq i hi htop (mem_insert_of_mem hqs)
      · exact fun i hi htop hrs => hravoid i hi htop (mem_union_left _ hrs)
      · rw [hlast, last, he]; apply hp (Fin.last n).castSucc (by simp;omega) (by simp)
/-- Make a simple rich-pair walk of a prescribed length in a large rectangle. -/
lemma alternating_walk (X Y S : Finset V) {B j m : ℕ} (hm : 0 < m) (hdis : Disjoint X Y)
    (hX : S.card+m+3 ≤ X.card) (hY : S.card+m+3 ≤ Y.card)
    (hR : ∀ x ∈ X, ∀ y ∈ Y, Rich G B j x y) {x y : V}
    (hx : x∈ if m%2=0 then Y else X) (hy : y∈Y) (hxy : x≠y) :
    ∃ p : Trace (⊤ : SimpleGraph V) m, Function.Injective p.atPos ∧
      first p=x ∧ last p=y ∧ Avoid S p ∧ ∀ i : Fin m, Rich G B j (p i.castSucc) (p i.succ) := by
  classical
  let Z := insert x (insert y S)
  have hZ : #Z ≤ S.card+2 := by
    dsimp [Z]; have := card_insert_le x (insert y S); have := card_insert_le y S; omega
  have large (A : Finset V) (hA : S.card+m+3 ≤ A.card) : Fintype.card (Fin (m+1)) ≤ (A\Z).card := by
    have h := card_le_card_sdiff_add_card (s := A) (t := Z); simp; omega
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset (large X hX)
  obtain ⟨g,hg⟩ := Function.Embedding.exists_of_card_le_finset (large Y hY)
  let v (i : Fin (m+1)) := if i.val=0 then x else if i.val=m then y else
    if i.val%2=m%2 then g i else f i
  have vfirst : v 0=x := by simp [v]
  have vlast : v (Fin.last m)=y := by simp [v,hm.ne']
  have hfg {i k} : f i ≠ g k := fun h =>
    Finset.disjoint_left.mp hdis (mem_sdiff.mp (hf (Set.mem_range_self i))).1
      (h ▸ (mem_sdiff.mp (hg (Set.mem_range_self k))).1)
  have hgo (i : Fin (m+1)) : g i ∉ Z := (mem_sdiff.mp (hg (Set.mem_range_self _))).2
  have hfo (i : Fin (m+1)) : f i ∉ Z := (mem_sdiff.mp (hf (Set.mem_range_self _))).2
  have hxZ : x∈Z := by simp [Z]
  have hyZ : y∈Z := by simp [Z]
  have vinj : Function.Injective v := by
    intro i k hv
    dsimp only [v] at hv
    split_ifs at hv with h₁ h₂ h₃ h₄ h₅ h₆ <;> first
    | exact f.injective hv
    | exact g.injective hv
    | exact False.elim (hfg hv)
    | exact False.elim (hfg hv.symm)
    | solve | apply Fin.ext; omega
    | solve | exfalso; grind
  have htype (i : Fin (m+1)) : v i ∈ if i.val%2=m%2 then Y else X := by
    by_cases hi : i.val=0
    · simp only [v,if_pos hi,hi,Nat.zero_mod]; simpa only [eq_comm] using hx
    by_cases hi' : i.val=m
    · simpa only [v,if_neg hi,if_pos hi',hi',if_true] using hy
    by_cases hh : i.val%2=m%2
    · simpa only [v,if_neg hi,if_neg hi',if_pos hh] using (mem_sdiff.mp (hg (Set.mem_range_self i))).1
    · simpa only [v,if_neg hi,if_neg hi',if_neg hh] using (mem_sdiff.mp (hf (Set.mem_range_self i))).1
  let P : Trace (⊤ : SimpleGraph V) m := ⟨v,fun i => (top_adj _ _).mpr (vinj.ne (by
    intro h; have := congrArg Fin.val h; simp at this))⟩
  refine ⟨P,vinj,vfirst,vlast,?_,?_⟩
  · intro i hi hi'
    change v i ∉ S
    have hnot : v i ∉ Z := by simp only [v,if_neg hi.ne',if_neg hi'.ne]; split_ifs <;> first | apply hgo | apply hfo
    exact fun hv => hnot (mem_insert_of_mem (mem_insert_of_mem hv))
  · intro i
    have h1 := htype i.castSucc; have h2 := htype i.succ
    simp only [Fin.val_castSucc,Fin.val_succ] at h1 h2
    by_cases h : i.val%2=m%2
    · simp only [h,if_pos] at h1
      simp only [if_neg (show (i.val+1)%2 ≠ m%2 by omega)] at h2
      exact (hR _ h2 _ h1).symm
    · simp only [if_neg h] at h1
      simp only [if_pos (show (i.val+1)%2=m%2 by omega)] at h2
      exact hR _ h1 _ h2
/-- Stronger than internal avoidance: all vertices of the continuation other
than its prescribed starting vertex avoid the blocker (including the tip). -/
def FreeTail (S : Finset V) {h : ℕ} (t : Trace G h) := ∀ i : Fin (h+1), 0 < i.val → t i ∉ S
/-- Three disjoint pools: ordinary terminals `X,Y` forming an `R`-rectangle,
and branching terminals `Z`. Starting at *any* branching terminal one can
choose a fresh continuation ending at an `R`-neighbor of **all** of `X`. -/
structure FanSystem (G : SimpleGraph V) (R : V → V → Prop) (h W M : ℕ) where
  X : Finset V
  Y : Finset V
  Z : Finset V
  sizeX : #X=M
  sizeY : #Y=M
  sizeZ : #Z=M
  xy : Disjoint X Y
  xz : Disjoint X Z
  yz : Disjoint Y Z
  pairs : ∀ x ∈ X, ∀ y ∈ Y, R x y
  fan : ∀ z ∈ Z, ∀ S : Finset V, #S ≤ W → ∃ t : Starts G h z,
    Function.Injective t.val.atPos ∧ (∀ x ∈ X, R x (last t.val)) ∧ FreeTail S t.val
/-- Join a prefix to the *reverse* of a continuation whose whole vertex set
was protected when the prefix was routed. Handles a zero-length continuation. -/
private lemma join_private_tail [DecidableEq V] {h e : ℕ} {x z : V} (hxz : x ≠ z) (s : Finset V)
    (t : Starts G h z) (ht : Function.Injective t.val.atPos) (hf : FreeTail (insert x s) t.val)
    (p : Trace G e) (hi : Function.Injective p.atPos) (hx : first p = x) (hy : last p = last t.val)
    (ha : Avoid (s ∪ verts t.val) p) :
    ∃ w : Trace G (e+h), Function.Injective w.atPos ∧ first w=x ∧ last w=z ∧ Avoid s w := by
  classical
  have hav : Avoid s p := fun i hi' he' hmem => ha i hi' he' (mem_union_left _ hmem)
  rcases eq_or_ne h 0 with rfl|hn
  · exact ⟨p,hi,hx,hy.trans t.prop,hav⟩
  have hrev : Function.Injective (rev t.val).atPos := by
    intro i j hh; have := congrArg Fin.val (ht hh); simp at this; apply Fin.ext; omega
  have hm : last p = first (rev t.val) := hy.trans (first_rev _).symm
  have he : last (rev t.val) = z := by simpa [last,first,Fin.last] using t.prop
  have hnot : first p ∉ verts t.val := by
    intro hin; obtain ⟨i,hi'⟩ := mem_verts.mp hin
    rcases eq_or_ne i 0 with rfl|h₀
    · exact hxz ((hi'.trans hx).symm.trans t.prop)
    · have hip : i.val ≠ 0 := fun hh => h₀ (Fin.ext hh)
      exact hf i (by omega) ((hi'.trans hx) ▸ mem_insert_self x s)
  have sep (i b) (heq : p i = rev t.val b) : b.val=0 := by
    have hin : p i ∈ verts t.val := heq ▸ at_mem_verts _ _
    rcases eq_or_ne i 0 with rfl|h₀
    · exact False.elim (hnot hin)
    rcases eq_or_ne i (Fin.last e) with rfl|h₁
    · exact congrArg Fin.val (hrev (heq.symm.trans hm))
    · have hi₀ : i.val ≠ 0 := fun hh => h₀ (Fin.ext hh)
      have hi₁ : i.val ≠ e := fun hh => h₁ (Fin.ext hh)
      exact False.elim (ha i (by omega) (by omega) (mem_union_right _ hin))
  have hrav : Avoid s (rev t.val) := by
    intro i _ hit hmem
    exact hf ⟨h-i.val,by omega⟩ (by change 0 < h-i.val; omega) (mem_insert_of_mem hmem)
  refine ⟨cat p (rev t.val) hm,cat_injective _ _ _ hi hrev sep,(first_cat ..).trans hx,(last_cat ..).trans he,?_⟩
  apply cat_avoid _ _ _ hav hrav
  intro hh; exact hf (Fin.last h) (by simp; omega) (mem_insert_of_mem (show last t.val ∈ s by rwa [←hy]))

/-- Construct a whole rectangle of rich pairs at length `m*j+h` on a fixed
rich fan system. Each input section and each private tail may be chosen after
the forbidden set is specified. -/
theorem route_system_at {j B h W M m L : ℕ} (F : FanSystem G (Rich G B j) h W M)
    (hm : 0 < m) (hW : L+M+1 ≤ W) (hM : L+h+m+4 ≤ M) (hB : L+h+m*j+2*m+4 ≤ B) :
    ∀ x ∈ (if m%2=0 then F.Y else F.X), ∀ z ∈ F.Z, Rich G L (m*j+h) x z := by
  classical
  let A := if m%2=0 then F.Y else F.X
  have hd : Disjoint A F.Z := by dsimp [A]; split_ifs <;> first | exact F.xz | exact F.yz
  intro x hx z hz s hs
  change x∈A at hx
  have hxz : x ≠ z := fun e => disjoint_left.mp hd hx (e ▸ hz)
  let S := insert x (s∪F.X)
  have hSc : #S ≤ W := by have := card_insert_le x (s∪F.X); have := card_union_le s F.X; have := F.sizeX; dsimp [S]; omega
  obtain ⟨t,hti,htR,htf⟩ := F.fan z hz S hSc
  let y := last t.val
  have hy0 : h=0 → y=z := by
    intro hh; have he : Fin.last h=0 := Fin.ext (by simp [hh])
    simpa only [y,last,he] using (show first t.val=z from t.prop)
  have hyX : y ∉ F.X := by
    rcases eq_or_ne h 0 with h0|hn
    · rw [hy0 h0]; exact fun hin => disjoint_left.mp F.xz hin hz
    · exact fun hin => htf (Fin.last h) (by simp; omega) (mem_insert_of_mem (mem_union_right _ hin))
  have hxy : x≠y := by
    rcases eq_or_ne h 0 with h0|hn
    · rwa [hy0 h0]
    · exact fun e => htf (Fin.last h) (by simp; omega) (by change y ∈ insert x (s∪F.X); exact mem_insert.mpr (.inl e.symm))
  let Y := insert y F.Y
  have hYd : Disjoint F.X Y := disjoint_insert_right.mpr ⟨hyX,F.xy⟩
  have hR (a) (ha : a ∈ F.X) (b) (hb : b ∈ Y) : Rich G B j a b := by
    obtain rfl|hb := mem_insert.mp hb
    · exact htR a ha
    · exact F.pairs a ha b hb
  let Z := s ∪ verts t.val
  have hZ : #Z ≤ L+h+1 := by have := card_union_le s (verts t.val); have := card_verts t.val; dsimp [Z]; omega
  have hx' : x ∈ if m%2=0 then Y else F.X := by
    by_cases hh : m%2=0
    · simp only [if_pos hh]; exact mem_insert_of_mem (by simpa [A,hh] using hx : x∈F.Y)
    · simpa [A,hh] using hx
  have hXbig : #Z+m+3 ≤ F.X.card := by rw [F.sizeX]; omega
  have hYbig : #Z+m+3 ≤ #Y := by
    apply le_trans _ (card_le_card (subset_insert y F.Y)); rw [F.sizeY]; omega
  obtain ⟨w,hw,h1,h2,hwA,hwR⟩ := alternating_walk F.X Y Z hm hYd hXbig hYbig hR hx' (mem_insert_self ..) hxy
  obtain ⟨p,hi,hx',hy',hav⟩ := lift_segments j w hw hwR Z hwA (by omega)
  apply join_private_tail hxz s t hti _ p hi (hx'.trans h1) (hy'.trans h2) hav
  intro i hip hin
  apply htf i hip
  exact (mem_insert.mp hin).elim (fun e => mem_insert.mpr (.inl e)) (fun hh => mem_insert_of_mem (mem_union_left _ hh))
/-- Interior position `i+1` on a `k`-edge trace. -/
def inside (k : ℕ) (i : Fin (k-1)) : Fin (k+1) := ⟨i.val+1,by omega⟩

noncomputable def interiorVerts {k : ℕ} (p : Trace G k) : Finset V :=
  open Classical in univ.image fun i => p (inside k i)

lemma inside_mem {k : ℕ} (p : Trace G k) (i : Fin (k-1)) : p (inside k i) ∈ interiorVerts p := by
  classical exact mem_image_of_mem _ (mem_univ i)

lemma card_interiorVerts {k : ℕ} (p : Trace G k) : #(interiorVerts p) ≤ k-1 := by
  classical simpa only [interiorVerts,card_univ,Fintype.card_fin] using
    card_image_le (s := (univ : Finset (Fin (k-1)))) (f := fun i => p (inside k i))

lemma Avoid.disjoint_interior {S : Finset V} {k : ℕ} {p : Trace G k} (ha : Avoid S p) :
    Disjoint (interiorVerts p) S := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact ha (inside k i) (by simp [inside]) (by change i.val+1 < k; omega)

/-- Route all rich requests, protecting `S`. Each path is simple, each
interior misses `S`, and the interiors are pairwise disjoint. `S` may contain
all endpoints, and a terminal may occur in many requests. -/
theorem route_requests [Fintype E] (S : Finset V) (a b : E → V) (len : E → ℕ) {B : ℕ}
    (rich : ∀ e, Rich G B (len e) (a e) (b e)) (budget : #S + ∑ e, (len e-1) ≤ B) :
    ∃ p : (e : E) → Trace G (len e),
      (∀ e, Function.Injective (p e).atPos ∧ first (p e)=a e ∧ last (p e)=b e ∧ Disjoint (interiorVerts (p e)) S) ∧
      Pairwise (fun e d => Disjoint (interiorVerts (p e)) (interiorVerts (p d))) := by
  classical
  let CleanReq (e : E) (p : Trace G (len e)) := Function.Injective p.atPos ∧
    first p=a e ∧ last p=b e ∧ Disjoint (interiorVerts p) S
  have run (I : Finset E) : ∃ p : (e : E) → Trace G (len e), (∀ e ∈ I, CleanReq e (p e)) ∧
      ∀ e ∈ I, ∀ d ∈ I, e≠d → Disjoint (interiorVerts (p e)) (interiorVerts (p d)) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun e => (rich e ∅ (by simp)).choose, by simp, by simp⟩
    | insert i I hi ih =>
      obtain ⟨p,hp,hpair⟩ := ih
      let old := I.biUnion fun e => interiorVerts (p e)
      have hold : #old ≤ ∑ e, (len e-1) := card_biUnion_le.trans <|
        (sum_le_sum (fun e _ => card_interiorVerts (p e))).trans (sum_le_univ_sum_of_nonneg (by intros; omega))
      obtain ⟨w,hw,hwa,hwb,hav⟩ := rich i (S∪old) ((card_union_le ..).trans (by omega))
      obtain ⟨hs,hdis⟩ := disjoint_union_right.mp (Avoid.disjoint_interior hav)
      have hwi : CleanReq i w := ⟨hw,hwa,hwb,hs⟩
      have hd d (hdI : d∈I) : Disjoint (interiorVerts w) (interiorVerts (p d)) :=
        hdis.mono_right (subset_biUnion_of_mem (fun e => interiorVerts (p e)) hdI)
      refine ⟨Function.update p i w, ?_, ?_⟩
      · intro e he; obtain rfl|he := mem_insert.mp he
        · simpa only [Function.update_self] using hwi
        · have hne : e≠i := fun hh => hi (hh ▸ he)
          simpa only [Function.update_of_ne hne] using hp e he
      · intro e he d hd' hne
        obtain rfl|he := mem_insert.mp he
        · have hdI := (mem_insert.mp hd').resolve_left hne.symm
          simpa only [Function.update_self,Function.update_of_ne hne.symm] using hd d hdI
        · have hei : e≠i := fun hh => hi (hh ▸ he)
          obtain rfl|hd' := mem_insert.mp hd'
          · simpa only [Function.update_self,Function.update_of_ne hei] using (hd e ((mem_insert.mp he).resolve_left hne)).symm
          · have hdi : d≠i := fun hh => hi (hh ▸ hd')
            simpa only [Function.update_of_ne hei,Function.update_of_ne hdi] using hpair e he d hd' hne
  obtain ⟨p,hp,hd⟩ := run univ
  exact ⟨p,fun e => hp e (mem_univ _),fun e d hne => hd e (mem_univ _) d (mem_univ _) hne⟩

/-- The prescribed terminals lie in neighborhoods of two distinct poles outside
both pools, and each cross pair has a route of the desired length avoiding blockers. -/
def PoleRectangle (G : SimpleGraph V) (B k n : ℕ) : Prop :=
  ∃ (p q : V) (X Y : Finset V), p≠q ∧ p∉X ∧ p∉Y ∧ q∉X ∧ q∉Y ∧
    n ≤ #X ∧ n ≤ #Y ∧ Disjoint X Y ∧
    (∀ x∈X, G.Adj p x) ∧ (∀ y∈Y, G.Adj q y) ∧
    ∀ x∈X, ∀ y∈Y, Rich G B k x y

/-- Produce the rectangle with the *specified*, rather than existentially
relocated, two short poles. The first-pool parity test is on `m`, not on `j`. -/
theorem poleRectangle_of_fans {j B h W M m b : ℕ} (F : FanSystem G (Rich G B j) h W M)
    (hm : 0 < m) (hW : b+M+1≤W) (hM : b+h+m+4≤M) (hB : b+h+m*j+2*m+4≤B)
    (p q : V) (hpq : p≠q)
    (hp : p∉(if m%2=0 then F.Y else F.X)) (hq : q∉(if m%2=0 then F.Y else F.X))
    (hpZ : p∉F.Z) (hqZ : q∉F.Z)
    (hpa : ∀ x∈(if m%2=0 then F.Y else F.X), G.Adj p x)
    (hqa : ∀ z∈F.Z, G.Adj q z) : PoleRectangle G b (m*j+h) M := by
  let A := if m%2=0 then F.Y else F.X
  have hA : #A=M := by dsimp [A]; split_ifs <;> first | exact F.sizeX | exact F.sizeY
  have hd : Disjoint A F.Z := by dsimp [A]; split_ifs <;> first | exact F.xz | exact F.yz
  exact ⟨p,q,A,F.Z,hpq,hp,hpZ,hq,hqZ,hA.ge,F.sizeZ.ge,hd,hpa,hqa,route_system_at F hm hW hM hB⟩

/-- One application of the short-pole tail extraction contract. It may return
`a` itself as the new pole, but cannot hit any of the specified blockers. -/
def PoleTailSupply (G : SimpleGraph V) (A R : Finset V) (h W M : ℕ) : Prop :=
  ∀ a ∈ A, ∀ P : Finset V, #P ≤ 2*M+2 → a ∉ P →
    ∃ y ∉ P, ∃ Z : Finset V, #Z=M ∧ Disjoint Z P ∧
      (∀ z∈Z, G.Adj y z) ∧ ∀ z∈Z, ∀ S : Finset V, #S ≤ W →
        ∃ t : Starts G h z, Function.Injective t.val.atPos ∧ last t.val∈R ∧ FreeTail S t.val

/-- Use two spare sources. A zero-tail extraction first supplies the right
helper pool and a potential first pole. The second extraction supplies the
actual tails. Only the final choice of first pole depends on parity. -/
theorem poleRectangle_of_supply {j B h W M m b : ℕ} (p : V) (A R : Finset V)
    (hA : M+2 ≤ #A) (hbase : ∀ a∈A, G.Adj p a)
    (hrich : ∀ a∈A, ∀ r∈R, Rich G B j a r)
    (zeroSupply : PoleTailSupply G A R 0 W M) (tailSupply : PoleTailSupply G A R h W M)
    (hm : 0 < m) (hW : b+M+1≤W) (hM : b+h+m+4≤M) (hB : b+h+m*j+2*m+4≤B) :
    PoleRectangle G b (m*j+h) M := by
  classical
  obtain ⟨X,hXA,hX⟩ := exists_subset_card_eq (s:=A) (n:=M) (by omega)
  have hrest : 2 ≤ #(A \ X) := by rw [card_sdiff_of_subset hXA,hX]; omega
  obtain ⟨a₀,ha₀⟩ := card_pos.mp (by omega : 0 < #(A \ X))
  have hnext : ((A \ X).erase a₀).Nonempty := by
    apply card_pos.mp; rw [card_erase_of_mem ha₀]; omega
  obtain ⟨a₁,ha₁⟩ := hnext
  have h₀A := (mem_sdiff.mp ha₀).1
  have h₀X := (mem_sdiff.mp ha₀).2
  have h₁A := (mem_sdiff.mp (mem_erase.mp ha₁).2).1
  have h₁X := (mem_sdiff.mp (mem_erase.mp ha₁).2).2
  have h₁₀ := (mem_erase.mp ha₁).1
  have hpX : p∉X := fun h => (hbase p (hXA h)).ne rfl
  let P := insert p (insert a₁ X)
  have hP : #P≤2*M+2 := by have := card_insert_le p (insert a₁ X); have := card_insert_le a₁ X; dsimp [P]; omega
  have h₀ : a₀∉P := by simpa [P,h₁₀.symm,(hbase a₀ h₀A).ne.symm] using h₀X
  obtain ⟨p₁,hp₁,Y,hY,hyP,hYa,hYt⟩ := zeroSupply a₀ h₀A P hP h₀
  have hYP {z} (hz : z∈Y) : z∉P := Finset.disjoint_left.mp hyP hz
  have hYR {z} (hz : z∈Y) : z∈R := by
    obtain ⟨t,_,ht,_⟩ := hYt z hz ∅ (by simp)
    have he : last t.val = z := (show last t.val = first t.val from rfl).trans t.prop
    rwa [←he]
  have hXY : Disjoint X Y := Finset.disjoint_left.mpr (fun z hx hy => hYP hy (mem_insert_of_mem (mem_insert_of_mem hx)))
  have hpY : p∉Y := fun h => hYP h (mem_insert_self ..)
  have h₁Y : a₁∉Y := fun h => hYP h (mem_insert_of_mem (mem_insert_self ..))
  have hp₁X : p₁∉X := fun hx => hp₁ (mem_insert_of_mem (mem_insert_of_mem hx))
  have hp₁Y : p₁∉Y := fun hy => (hYa _ hy).ne rfl
  have hp₁a : p₁≠a₁ := fun hh => hp₁ (hh ▸ mem_insert_of_mem (mem_insert_self ..))
  let Q := insert p (insert p₁ (X ∪ Y))
  have hQ : #Q≤2*M+2 := by
    have := card_insert_le p (insert p₁ (X∪Y)); have := card_insert_le p₁ (X∪Y); have := card_union_le X Y
    dsimp [Q]; omega
  have h₁ : a₁∉Q := by simp [Q,(hbase a₁ h₁A).ne.symm,hp₁a.symm,h₁X,h₁Y]
  obtain ⟨q,hq,Z,hZ,hzQ,hZa,hZt⟩ := tailSupply a₁ h₁A Q hQ h₁
  have hZQ {z} (hz : z∈Z) : z∉Q := Finset.disjoint_left.mp hzQ hz
  have hXZ : Disjoint X Z := Finset.disjoint_left.mpr (fun z hx hz => hZQ hz (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hx))))
  have hYZ : Disjoint Y Z := Finset.disjoint_left.mpr (fun z hy hz => hZQ hz (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hy))))
  let F : FanSystem G (Rich G B j) h W M := {
    X := X, Y := Y, Z := Z, sizeX := hX, sizeY := hY, sizeZ := hZ, xy := hXY, xz := hXZ, yz := hYZ,
    pairs := fun x hx y hy => hrich x (hXA hx) y (hYR hy), fan := by
      intro z hz s hs; obtain ⟨t,hti,htr,htf⟩ := hZt z hz s hs
      exact ⟨t,hti,fun x hx => hrich x (hXA hx) _ htr,htf⟩ }
  have hqX : q∉X := fun hh => hq (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hh)))
  have hqY : q∉Y := fun hh => hq (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hh)))
  have hqZ : q∉Z := fun hz => (hZa _ hz).ne rfl
  by_cases he : m%2=0
  · apply poleRectangle_of_fans F hm hW hM hB p₁ q (fun hh => hq (hh ▸ mem_insert_of_mem (mem_insert_self ..)))
    · simpa [he,F] using hp₁Y
    · simpa [he,F] using hqY
    · exact fun hz => hZQ hz (mem_insert_of_mem (mem_insert_self ..))
    · exact hqZ
    · simpa [he,F] using hYa
    · exact hZa
  · apply poleRectangle_of_fans F hm hW hM hB p q (fun hh => hq (hh ▸ mem_insert_self ..))
    · simpa [he,F] using hpX
    · simpa [he,F] using hqX
    · exact fun hz => hZQ hz (mem_insert_self ..)
    · exact hqZ
    · simpa [he,F] using (fun a ha => hbase a (hXA ha))
    · exact hZa

/-- From assigned rich branches and poles to the shared typed certificate. -/
theorem rlRoute_of_rich_branches [Fintype U] (H : SimpleGraph U) (side : U → Bool)
    (f : U ↪ V) (p : Bool ↪ V) (hfp : ∀ u b, f u ≠ p b)
    (hsp : ∀ u, G.Adj (p (side u)) (f u)) {B k : ℕ}
    (hr : ∀ u v, H.Adj u v → Rich G B k (f u) (f v))
    (hb : Nat.card U + 2 + Nat.card H.edgeSet * (k-1) ≤ B) : Nonempty (RLRoute H side k G) := by
  classical
  let S := univ.map f ∪ univ.map p
  have hF (u) : f u∈S := mem_union_left _ (mem_map.mpr ⟨u,mem_univ _,rfl⟩)
  have hP (u) : p u∈S := mem_union_right _ (mem_map.mpr ⟨u,mem_univ _,rfl⟩)
  have hbudget : #S + ∑ _e : H.edgeSet, (k-1) ≤ B := by
    have hh := card_union_le (univ.map f) (univ.map p)
    simp only [card_map,card_univ,Fintype.card_bool] at hh
    simpa [S] using
      ((Nat.add_le_add_right hh (Fintype.card H.edgeSet*(k-1))).trans (by simpa only [Nat.card_eq_fintype_card] using hb))
  have hc (e : H.edgeSet) : H.Adj (rlLeft H side e) (rlRight H side e) := by
    have he : s(e.val.out.1,e.val.out.2) = e.val := e.val.out_eq
    have hadj : H.Adj e.val.out.1 e.val.out.2 := H.mem_edgeSet.mp (show s(e.val.out.1,e.val.out.2) ∈ H.edgeSet by rw [he]; exact e.prop)
    unfold rlLeft rlRight; split_ifs <;> first | exact hadj | exact hadj.symm
  obtain ⟨w,hw,hd⟩ := route_requests S (fun e : H.edgeSet => f (rlLeft H side e))
    (fun e => f (rlRight H side e)) (fun _ => k) (fun e => hr _ _ (hc e)) hbudget
  let g (a : H.edgeSet × Fin (k-1)) := w a.1 (inside k a.2)
  have hinj : Function.Injective g := by
    rintro ⟨e,i⟩ ⟨d,j⟩ eq
    change w e (inside k i)=w d (inside k j) at eq
    have hed : e=d := by
      by_contra hne
      exact disjoint_left.mp (hd hne) (inside_mem (w e) i) (eq ▸ inside_mem (w d) j)
    subst d
    have hi := congrArg Fin.val ((hw e).1 eq)
    rw [show i=j from Fin.ext (by simpa [inside] using hi)]
  refine ⟨⟨f,p,⟨g,hinj⟩,hfp,?_,?_,hsp,(fun e => (w e).atPos),(fun e => (hw e).2.1),
    (fun e => (hw e).2.2.1),(by intro e i; rfl),(fun e => (w e).step)⟩⟩
  · rintro u ⟨e,i⟩ he; change f u = w e (inside k i) at he
    exact Finset.disjoint_left.mp (hw e).2.2.2 (inside_mem (w e) i) (he ▸ hF u)
  · rintro u ⟨e,i⟩ he; change p u = w e (inside k i) at he
    exact Finset.disjoint_left.mp (hw e).2.2.2 (inside_mem (w e) i) (he ▸ hP u)

/-- The two shore assignments may be supplied in either order provided they
form a proper coloring. The interiors of all paths avoid both poles. -/
theorem rlRoute_of_poleRectangle [Fintype U] (H : SimpleGraph U) (side : U → Bool)
    (hside : ∀ u v, H.Adj u v → side u≠side v) {B k n : ℕ}
    (hn : Fintype.card U ≤ n) (hmass : Nat.card U + 2 + Nat.card H.edgeSet*(k-1) ≤ B)
    (rect : PoleRectangle G B k n) : Nonempty (RLRoute H side k G) := by
  classical
  obtain ⟨p,q,X,Y,hpq,hpX,hpY,hqX,hqY,hX,hY,hd,hpa,hqa,hr⟩ := rect
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset (hn.trans hX)
  obtain ⟨g,hg⟩ := Function.Embedding.exists_of_card_le_finset (hn.trans hY)
  have hf' (u : U) : f u∈X := hf (Set.mem_range_self u)
  have hg' (u : U) : g u∈Y := hg (Set.mem_range_self u)
  have hfg (u v : U) : f u ≠ g v := fun e => disjoint_left.mp hd (hf' u) (e ▸ hg' v)
  let w (u : U) := if side u then g u else f u
  have hinj : Function.Injective w := by
    intro u v he; dsimp only [w] at he
    split_ifs at he <;> first | exact f.injective he | exact g.injective he | exact False.elim (hfg _ _ he) | exact False.elim (hfg _ _ he.symm)
  let pole (b : Bool) := if b then q else p
  have hpinj : Function.Injective pole := by intro u v he; cases u <;> cases v <;> simp [pole,hpq,hpq.symm] at *
  apply rlRoute_of_rich_branches H side ⟨w,hinj⟩ ⟨pole,hpinj⟩ _ _ _ hmass
  · intro u b; cases hs : side u <;> cases b <;> simp [w,pole,hs] <;>
      intro he <;> first | exact hpX (he ▸ hf' u) | exact hpY (he ▸ hg' u) | exact hqX (he ▸ hf' u) | exact hqY (he ▸ hg' u)
  · intro u; cases hs : side u <;> simp [w,pole,hs,hpa _ (hf' u), hqa _ (hg' u)]
  · intro u v huv
    have hne := hside u v huv
    cases hu : side u <;> cases hv : side v <;> simp [w,hu,hv] at *
    · exact hr _ (hf' u) _ (hg' v)
    · exact (hr _ (hf' v) _ (hg' u)).symm

/-- Uniform finishing constants. The outer `B` for short sections may be much
larger: the lower bound here is independent of the density extraction. -/
noncomputable abbrev shortBudget (H : SimpleGraph U) (k : ℕ) :=
  Nat.card U + 2 + Nat.card H.edgeSet * (k-1)
noncomputable abbrev shortMass (H : SimpleGraph U) (k : ℕ) :=
  shortBudget H k + Nat.card U + 2*k + 10
noncomputable abbrev shortTailBlock (H : SimpleGraph U) (k : ℕ) :=
  shortBudget H k + shortMass H k + 1

theorem rlRoute_of_supply [Fintype U] (H : SimpleGraph U) (side : U → Bool)
    (hside : ∀ u v, H.Adj u v → side u ≠ side v) {B j k : ℕ} (hj : 0 < j) (hjk : j≤k)
    (p : V) (A R : Finset V) (hA : shortMass H k + 2 ≤ #A)
    (hbase : ∀ a∈A, G.Adj p a) (hrich : ∀ a∈A, ∀ r∈R, Rich G B j a r)
    (s₀ : PoleTailSupply G A R 0 (shortTailBlock H k) (shortMass H k))
    (s₁ : PoleTailSupply G A R (k%j) (shortTailBlock H k) (shortMass H k))
    (hB : shortBudget H k + 3*k + 4 ≤ B) : Nonempty (RLRoute H side k G) := by
  let b := shortBudget H k
  let m := k/j
  let h := k%j
  have hk : k=m*j+h := (Nat.div_add_mod' ..).symm
  have hm : 0 < m := Nat.div_pos hjk hj
  have hm' : m≤k := Nat.div_le_self ..
  have hh' : h≤k := Nat.mod_le ..
  have Mbig : b+h+m+4 ≤ shortMass H k := by dsimp only [shortMass]; omega
  have Bbig : b+h+m*j+2*m+4 ≤ B := by change b+3*k+4 ≤ B at hB; omega
  have rect := poleRectangle_of_supply p A R hA hbase hrich s₀ s₁ hm (le_refl (shortTailBlock H k) : b + shortMass H k + 1 ≤ shortTailBlock H k) Mbig Bbig
  rw [←hk] at rect
  apply rlRoute_of_poleRectangle H side hside _ (le_refl b) rect
  simp only [shortMass, Nat.card_eq_fintype_card]; omega

end Erdos571.ShortPolePortable

import Submission.Interfaces

/-! Routing through a rich rectangle while reserving a bounded set of vertices. -/

open Finset SimpleGraph

namespace Erdos571.Work.HeavyAux

variable {W : Type} {G : SimpleGraph W}

/-- Internal positions of a word. -/
def InsidePos {n : ℕ} (i : Fin (n+1)) : Prop := 0 < i.val ∧ i.val < n

/-- A simple route with specified ends whose internal vertices avoid `Z`. -/
def Clean (G : SimpleGraph W) (n : ℕ) (x y : W) (Z : Finset W) : Prop :=
  ∃ p : Word W n, Route G p ∧ firstV p = x ∧ lastV p = y ∧ ∀ i, InsidePos i → p i ∉ Z

/-- Concatenate at a shared vertex. The length equation allows use without casts. -/
def glue {a b n : ℕ} (hn : a+b=n) (p : Word W a) (q : Word W b) : Word W n :=
  fun i => if hi : i.val ≤ a then p ⟨i.val, by omega⟩ else q ⟨i.val-a, by omega⟩

theorem glue_left {a b n : ℕ} (hn : a+b=n) (p : Word W a) (q : Word W b)
    (i : Fin (n+1)) (hi : i.val ≤ a) : glue hn p q i = p ⟨i.val, by omega⟩ := by
  simp [glue, hi]

theorem glue_right {a b n : ℕ} (hn : a+b=n) {p : Word W a} {q : Word W b}
    (he : lastV p = firstV q) (i : Fin (n+1)) (hi : a ≤ i.val) :
    glue hn p q i = q ⟨i.val-a, by omega⟩ := by
  by_cases h : i.val ≤ a
  · rw [glue_left hn p q i h]
    exact (congrArg p (Fin.ext (by simp; omega) : (⟨i.val, by omega⟩ : Fin (a+1)) = Fin.last a)).trans
      (he.trans (congrArg q (Fin.ext (by simp; omega))))
  · simp [glue, h]

theorem glue_first {a b n : ℕ} (hn : a+b=n) (p : Word W a) (q : Word W b) :
    firstV (glue hn p q) = firstV p := glue_left hn p q 0 (Nat.zero_le _)

theorem glue_last {a b n : ℕ} (hn : a+b=n) {p : Word W a} {q : Word W b}
    (he : lastV p = firstV q) : lastV (glue hn p q) = lastV q := by
  rw [lastV, glue_right hn he _ (by simp; omega)]
  exact congrArg q (Fin.ext (by simp; omega))

theorem glue_steps {a b n : ℕ} (hn : a+b=n) {p : Word W a} {q : Word W b}
    (he : lastV p = firstV q)
    (hp : ∀ i : Fin a, G.Adj (p i.castSucc) (p i.succ))
    (hq : ∀ i : Fin b, G.Adj (q i.castSucc) (q i.succ)) :
    ∀ i : Fin n, G.Adj (glue hn p q i.castSucc) (glue hn p q i.succ) := by
  intro i
  by_cases h : i.val < a
  · rw [glue_left hn p q _ (by simpa using h.le), glue_left hn p q _ (by simpa using h)]
    exact hp ⟨i.val,h⟩
  · rw [glue_right hn he _ (by simp; omega), glue_right hn he _ (by simp; omega)]
    convert hq ⟨i.val-a, by omega⟩ using 2 <;> exact Fin.ext (by simp <;> omega)

/-- Simple words which intersect only at their meeting point glue to a simple word. -/
theorem glue_route {a b n : ℕ} (hn : a+b=n) {p : Word W a} {q : Word W b}
    (hp : Route G p) (hq : Route G q) (he : lastV p = firstV q)
    (hsep : ∀ i k, p i = q k → k = 0) : Route G (glue hn p q) := by
  refine ⟨?_, glue_steps hn he hp.2 hq.2⟩
  have cross (i k : Fin (n+1)) (hi : i.val ≤ a) (hk : ¬ k.val ≤ a) :
      glue hn p q i ≠ glue hn p q k := by
    rw [glue_left hn p q _ hi, glue_right hn he _ (by omega)]
    intro e
    have := congrArg Fin.val (hsep _ _ e)
    simp only [Fin.val_zero] at this
    omega
  intro i k e
  by_cases hi : i.val ≤ a <;> by_cases hk : k.val ≤ a
  · rw [glue_left hn p q i hi, glue_left hn p q k hk] at e
    have hh := congrArg Fin.val (hp.1 e)
    exact Fin.ext hh
  · exact (cross i k hi hk e).elim
  · exact (cross k i hk hi e.symm).elim
  · rw [glue_right hn he i (by omega), glue_right hn he k (by omega)] at e
    have := congrArg Fin.val (hq.1 e)
    exact Fin.ext (by dsimp at this; omega)

/-- A union bound over the forbidden vertices and the `j-1` internal positions. -/
theorem rich_clean {j L T : ℕ} (hj : 0 < j) {S : Finset (Word W j)}
    (hS : ∀ p ∈ S, Route G p)
    (hit : ∀ u v w (i : Fin (j+1)), 0 < i.val → i.val < j → (hitAt S u v w i).card ≤ L^2)
    {x y : W} (hr : T < (endsAt S x y).card) (Z : Finset W)
    (hZ : Z.card*(j-1)*L^2 ≤ T) : Clean G j x y Z := by
  classical
  let idx (t : Fin (j-1)) : Fin (j+1) := ⟨t.val+1, by omega⟩
  let sites := Z ×ˢ (univ : Finset (Fin (j-1)))
  let bad := sites.biUnion fun z => hitAt S x z.1 y (idx z.2)
  have hb : bad.card ≤ Z.card*(j-1)*L^2 := calc
    _ ≤ sites.card * L^2 := card_biUnion_le_card_mul _ _ _ fun z _ =>
      hit _ _ _ _ (Nat.succ_pos _) (by dsimp [idx]; omega)
    _ = _ := by simp [sites]
  obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card ((hb.trans hZ).trans_lt hr)
  obtain ⟨hpS, hf, hl⟩ := mem_filter.mp hp
  refine ⟨p,hS p hpS,hf,hl,?_⟩
  intro i hi hv
  let t : Fin (j-1) := ⟨i.val-1, by rcases hi with ⟨_,_⟩; omega⟩
  have he : idx t = i := Fin.ext (by dsimp [idx,t]; rcases hi with ⟨_,_⟩; omega)
  apply hn
  refine mem_biUnion.mpr ⟨(p i,t), mem_product.mpr ⟨hv,mem_univ _⟩, ?_⟩
  exact mem_filter.mpr ⟨hp,congrArg p he⟩

theorem Clean.reverse {n : ℕ} {x y : W} {Z : Finset W} (h : Clean G n x y Z) :
    Clean G n y x Z := by
  obtain ⟨p,hp,hf,hl,hZ⟩ := h
  refine ⟨p ∘ Fin.rev, ⟨hp.1.comp Fin.rev_injective, ?_⟩, ?_, ?_, ?_⟩
  · intro i; simpa [Function.comp_def, Fin.rev_castSucc, Fin.rev_succ] using (hp.2 i.rev).symm
  · simpa [firstV,lastV,Function.comp_def] using hl
  · simpa [firstV,lastV,Function.comp_def] using hf
  · intro i hi; apply hZ
    rcases hi with ⟨_,_⟩
    simp only [InsidePos, Fin.val_rev]; omega

/-- Start on the X side precisely for an odd number of remaining rich segments. -/
def startPool {α : Type} (r : ℕ) (X Y : Finset α) := if r%2 = 1 then X else Y

/-- Route a chain of rich segments with prescribed distinct ends. Recursing
past the first segment reserves the initial vertex; choosing that segment
last lets us forbid the entire tail. -/
theorem chain {j M : ℕ} (hj : 0 < j) {X Y : Finset W} (hX : M ≤ X.card) (hY : M ≤ Y.card)
    (link : ∀ x ∈ X, ∀ y ∈ Y, ∀ Z : Finset W, Z.card ≤ M → Clean G j x y Z)
    {r : ℕ} (hr : 0 < r) {x y : W} (hx : x ∈ startPool r X Y) (hy : y ∈ Y) (hxy : x ≠ y)
    (Z : Finset W) (hbudget : Z.card + r*(j+2) + 2 ≤ M) : Clean G (r*j) x y Z := by
  classical
  induction r generalizing x Z with
  | zero => omega
  | succ r ih =>
    rw [Nat.succ_mul] at hbudget
    by_cases hz : r = 0
    · subst r; simp only [zero_add, one_mul]
      exact link x (by simpa [startPool] using hx) y hy Z (by omega)
    have hr' : 0 < r := Nat.pos_of_ne_zero hz
    let pool := startPool r X Y
    have hpool : M ≤ pool.card := by dsimp [pool,startPool]; split <;> assumption
    have hsize : (insert x (insert y Z)).card < pool.card := by
      have := card_insert_le x (insert y Z); have := card_insert_le y Z; omega
    obtain ⟨t,ht,htfree⟩ := exists_mem_notMem_of_card_lt_card hsize
    have htn : t ≠ x ∧ t ≠ y ∧ t ∉ Z := by simpa using htfree
    obtain ⟨q,hq,hqf,hql,hqsafe⟩ := ih hr' ht htn.2.1 (insert x Z) (by have := card_insert_le x Z; omega)
    let Vq := univ.image q
    have hqcard : Vq.card ≤ r*j+1 := by simpa [Vq] using (card_image_le (s:=univ) (f:=q))
    have hZ' : (Z ∪ Vq).card ≤ M := by
      have := card_union_le Z Vq
      rw [Nat.mul_add] at hbudget; omega
    have first : Clean G j x t (Z ∪ Vq) := by
      by_cases h : r%2 = 1
      · have hx' : x ∈ Y := by simpa [startPool, show (r+1)%2 ≠ 1 by omega] using hx
        exact (link t (by simpa [pool,startPool,h] using ht) x hx' _ hZ').reverse
      · have hx' : x ∈ X := by simpa [startPool, show (r+1)%2 = 1 by omega] using hx
        exact link x hx' t (by simpa [pool,startPool,h] using ht) _ hZ'
    obtain ⟨p,hp,hpf,hpl,hpsafe⟩ := first
    have he : lastV p = firstV q := hpl.trans hqf.symm
    have xfree (k : Fin (r*j+1)) : q k ≠ x := by
      by_cases hk : k.val = 0
      · rw [show k = 0 from Fin.ext hk]; exact fun he => htn.1 (hqf.symm.trans he)
      by_cases hk' : k.val = r*j
      · rw [show k = Fin.last _ from Fin.ext hk']; exact fun he => hxy (he.symm.trans hql)
      intro h; exact hqsafe k (by constructor <;> omega) (mem_insert.mpr (Or.inl h))
    have sep (i k) (h : p i = q k) : k = 0 := by
      by_cases hi : i.val = 0
      · rw [show i = 0 from Fin.ext hi] at h
        exact (xfree k (h.symm.trans hpf)).elim
      by_cases hi' : i.val = j
      · rw [show i = Fin.last j from Fin.ext hi'] at h; exact hq.1 (h.symm.trans he)
      have hm : p i ∈ Vq := h ▸ mem_image_of_mem q (mem_univ k)
      exact (hpsafe i (by constructor <;> omega) (mem_union_right _ hm)).elim
    have hn : j + r*j = (r+1)*j := by rw [Nat.succ_mul,Nat.add_comm]
    refine ⟨glue hn p q, glue_route hn hp hq he sep, (glue_first ..).trans hpf,
      (glue_last hn he).trans hql, ?_⟩
    intro i hi
    rcases hi with ⟨hi0,hin⟩
    by_cases hlt : i.val < j
    · rw [glue_left hn p q i hlt.le]
      exact fun h => hpsafe _ ⟨hi0,hlt⟩ (mem_union_left _ h)
    by_cases heq : i.val = j
    · rw [glue_left hn p q i heq.le]
      have hidx : (⟨i.val, by omega⟩ : Fin (j+1)) = Fin.last j := Fin.ext heq
      rw [hidx]; change lastV p ∉ Z; rw [hpl]; exact htn.2.2
    · rw [glue_right hn he i (by omega)]
      exact fun h => hqsafe _ (by constructor <;> dsimp <;> omega) (mem_insert_of_mem h)

end Erdos571.Work.HeavyAux

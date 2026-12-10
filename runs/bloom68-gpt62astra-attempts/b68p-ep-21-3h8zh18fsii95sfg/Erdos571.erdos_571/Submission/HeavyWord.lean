import Submission.HeavyCount
/-! Decomposing, counting and extending finite simple path words. -/
namespace TurEx.Hvy
open Finset SimpleGraph
open scoped Classical
variable {W : Type} {n j B : ℕ} {G : SimpleGraph W}
abbrev beg (p : Word W n) := p 0
abbrev tip (p : Word W n) := p (Fin.last n)
abbrev pre (p : Word W (n+1)) : Word W n := fun i ↦ p i.castSucc
abbrev aft (p : Word W (n+1)) : Word W n := fun i ↦ p i.succ
abbrev clean (p : Word W n) (Z : Finset W) := ∀ i, p i ∉ Z

theorem pre_ok {p : Word W (n+1)} (hp : p.ok G) : (pre p).ok G :=
  ⟨hp.1.comp (Fin.castSucc_injective _), fun i ↦ hp.2 i.castSucc⟩
theorem aft_ok {p : Word W (n+1)} (hp : p.ok G) : (aft p).ok G :=
  ⟨hp.1.comp (Fin.succ_injective _), fun i ↦ hp.2 i.succ⟩
theorem lastStep {p : Word W (n+1)} (hp : p.ok G) : G.Adj (tip (pre p)) (tip p) :=
  hp.2 (Fin.last n)
theorem firstStep {p : Word W (n+1)} (hp : p.ok G) : G.Adj (beg p) (beg (aft p)) := hp.2 0

theorem word_ext {p q : Word W (n+1)} (hi : pre p = pre q) (ht : tip p = tip q) : p = q := by
  funext i
  exact Fin.lastCases ht (congrFun hi) i

theorem word_ext' {p q : Word W (n+1)} (hi : aft p = aft q) (ht : beg p = beg q) : p = q := by
  funext i
  exact Fin.cases ht (congrFun hi) i

theorem push {p : Word W n} (hp : p.ok G) {v : W} (he : G.Adj (tip p) v)
    (hv : ∀ i, p i ≠ v) : Word.ok (Fin.snoc p v : Word W (n+1)) G := by
  refine ⟨Fin.snoc_injective_iff.mpr ⟨hp.1, fun ⟨i,hi⟩ ↦ hv i hi⟩, ?_⟩
  intro i
  refine Fin.lastCases ?_ (fun t ↦ ?_) i
  · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using he
  · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp.2 t

theorem push_clean {p : Word W n} {Z : Finset W} (hp : clean p Z) {v : W} (hv : v ∉ Z) :
    clean (Fin.snoc p v : Word W (n+1)) Z := by
  intro i
  exact Fin.lastCases (by simpa only [Fin.snoc_last] using hv)
    (fun i ↦ by simpa only [Fin.snoc_castSucc] using hp i) i

theorem push_ends (p : Word W n) (v : W) : ends (Fin.snoc p v : Word W (n+1)) = (beg p,v) := by
  simp [ends, Fin.snoc_apply_zero]

variable [Fintype W] [DecidableRel G.Adj]

omit [Fintype W] in
theorem tip_inj {S : Finset (Word W (n+1))} {u : Word W n} :
    Set.InjOn (@tip W (n+1)) (↑(fib S pre u) : Set (Word W (n+1))) := by
  intro p hp q hq he
  exact word_ext ((mem_fib.mp hp).2.trans (mem_fib.mp hq).2.symm) he

theorem ext_count {S : Finset (Word W (n+1))} (hok : ∀ p ∈ S, p.ok G) (u : Word W n) :
    (fib S pre u).card ≤ G.degree (tip u) := by
  classical
  rw [← card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn tip _ tip_inj
  intro p hp
  obtain ⟨hp,h⟩ := mem_fib.mp hp
  exact (G.mem_neighborFinset ..).mpr (h ▸ lastStep (hok p hp))

/-- The usual walk-count upper bound with specified first vertex. -/
theorem from_count {Δ : ℕ} (hd : ∀ v, G.degree v ≤ Δ) {x : W} {n : ℕ} (S : Finset (Word W n))
    (hok : ∀ p ∈ S, p.ok G) (hs : ∀ p ∈ S, beg p = x) : S.card ≤ Δ^n := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero]
    apply card_le_one.mpr
    intro p hp q hq
    exact funext fun i ↦ by rw [show i = 0 by ext; simp]; exact (hs p hp).trans (hs q hq).symm
  | succ n ih =>
    have hh : (S.image pre).card ≤ Δ^n := by
      apply ih
      · rintro p hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact pre_ok (hok q hq)
      · rintro p hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact hs q hq
    calc _ ≤ (S.image pre).card*Δ := upper pre (fun _ h ↦ mem_image_of_mem _ h)
               (fun u _ ↦ (ext_count hok u).trans (hd _))
         _ ≤ _ := by rw [pow_succ]; gcongr

theorem all_count {Δ : ℕ} (hd : ∀ v, G.degree v ≤ Δ) (S : Finset (Word W n))
    (hok : ∀ p ∈ S, p.ok G) : S.card ≤ Fintype.card W * Δ^n := by
  classical
  simpa using upper beg (T := univ) (fun _ _ ↦ mem_univ _) (fun x _ ↦
    from_count hd (fib S beg x) (fun p hp ↦ hok p (mem_fib.mp hp).1) (fun _ hp ↦ (mem_fib.mp hp).2))

/-- Splitting a word at an internal position embeds the fiber through one fixed
vertex into the product of two bounded segment classes. -/
theorem through {A S : Finset (Word W j)} (hsub : S ⊆ A)
    (hb : ∀ s, 0 < s → s < j → BoundedSeg A s B) {x y v : W}
    (he : ∀ p ∈ S, ends p = (x,y)) (hx : x ≠ v) (hy : y ≠ v) (i : Fin (j+1)) :
    (fib S (fun p ↦ p i) v).card ≤ B*B := by
  classical
  let U := fib S (fun p ↦ p i) v
  by_cases hi : i = 0
  · have h : U = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
          obtain ⟨hp,hv⟩ := mem_fib.mp hp
          exact hx ((congrArg Prod.fst (he p hp)).symm.trans (by simpa only [hi,ends] using hv))
    change U.card ≤ _; simp [h]
  by_cases hi' : i = Fin.last j
  · have h : U = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
          obtain ⟨hp,hv⟩ := mem_fib.mp hp
          exact hy ((congrArg Prod.snd (he p hp)).symm.trans (by simpa only [hi',ends] using hv))
    change U.card ≤ _; simp [h]
  have h₁ : 0 < i.val := by contrapose! hi; ext; simpa using hi
  have h₂ : i.val < j := by have := i.isLt; contrapose! hi'; ext; simp; omega
  let f (p : Word W j) := seg p 0 i.val (by omega)
  let g (p : Word W j) := seg p i.val (j-i.val) (by omega)
  let L := fib (A.image f) ends (x,v)
  let R := fib (A.image g) ends (v,y)
  have hL : L.card ≤ B := by
    convert! hb _ h₁ h₂ 0 (by omega) (x,v) using 2
    ext; simp [L,f,fib]
  have hR : R.card ≤ B := by
    convert! hb (j-i.val) (by omega) (by omega) i.val (by omega) (v,y) using 2
    ext; simp [R,g,fib]
  calc U.card ≤ (L ×ˢ R).card := by
         apply card_le_card_of_injOn (fun p ↦ (f p,g p))
         · intro p hp
           obtain ⟨hp,hv⟩ := mem_fib.mp hp
           obtain ⟨hx',hy'⟩ := Prod.mk.inj (he p hp)
           have hfin : (⟨i.val + (Fin.last (j-i.val)).val, by simp; omega⟩ : Fin (j+1)) = Fin.last j := by ext; simp; omega
           apply mem_product.mpr
           constructor
           · exact mem_fib.mpr ⟨mem_image_of_mem _ (hsub hp), Prod.ext hx' (by simpa [f,seg,ends] using hv)⟩
           · refine mem_fib.mpr ⟨mem_image_of_mem _ (hsub hp),Prod.ext ?_ ?_⟩
             · simpa [g,seg,ends] using hv
             · change p _ = y; rw [hfin]; exact hy'
         · intro p _ q _ hfg
           have ⟨hf,hg⟩ := Prod.mk.inj hfg
           funext t
           by_cases ht : t.val ≤ i.val
           · simpa [f,seg] using congrFun hf ⟨t.val,by omega⟩
           · have hh := congrFun hg ⟨t.val-i.val, by have := t.isLt; omega⟩
             simpa [g,seg,Nat.add_sub_of_le (by omega : i.val ≤ t.val)] using hh
       _ ≤ _ := by rw [card_product]; gcongr

theorem dirty_count {A S : Finset (Word W j)} (hsub : S ⊆ A)
    (hb : ∀ s, 0 < s → s < j → BoundedSeg A s B) {x y : W}
    (he : ∀ p ∈ S, ends p = (x,y)) (Z : Finset W) (hx : x ∉ Z) (hy : y ∉ Z) :
    (S.filter (fun p ↦ ¬clean p Z)).card ≤ Z.card*((j+1)*(B*B)) := by
  classical
  apply unionCount (fun v ↦ S.filter (fun p ↦ ∃ i, p i = v))
  · intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨p i, not_not.mp hi, mem_filter.mpr ⟨hp, i, rfl⟩⟩
  · intro v hv
    simpa using unionCount (T := (univ : Finset (Fin (j+1)))) (fun i ↦ fib S (fun p ↦ p i) v)
      (S := S.filter (fun p ↦ ∃ i, p i = v)) (fun p hp ↦ by
        obtain ⟨hp,i,hi⟩ := mem_filter.mp hp; exact ⟨i,mem_univ _,mem_filter.mpr ⟨hp,hi⟩⟩)
      (fun i _ ↦ through hsub hb he (fun h ↦ hx (h ▸ hv)) (fun h ↦ hy (h ▸ hv)) i)

end TurEx.Hvy

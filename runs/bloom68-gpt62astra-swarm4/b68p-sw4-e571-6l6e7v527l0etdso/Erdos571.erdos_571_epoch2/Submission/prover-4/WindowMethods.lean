import Submission.LightDefs

/-! Finite path-segment counting for the anchored lift. -/

namespace Erdos571.Anchor.Window
open Finset
universe u
variable {V : Type u} {G : SimpleGraph V}

noncomputable def segs {m : ℕ} (P : Finset (Seq V m)) (s l : ℕ) (hs : s+l ≤ m) : Finset (Seq V l) := by
  classical exact P.image (fun p ↦ cutSeq p s l hs)

lemma mem_segs {m s l : ℕ} {P : Finset (Seq V m)} {hs : s+l ≤ m} {q : Seq V l} :
    q ∈ segs P s l hs ↔ ∃ p ∈ P, cutSeq p s l hs = q := by classical exact mem_image

lemma mem_windows {m s l : ℕ} {P : Finset (Seq V m)} {hs : s+l ≤ m} {x y : V} {q : Seq V l} :
    q ∈ windows P s l hs x y ↔ q ∈ segs P s l hs ∧ q 0=x ∧ q (Fin.last l)=y := by
  classical exact mem_filter

lemma cut_walk {m : ℕ} {p : Seq V m} (hp : Walking G p) (s l : ℕ) (hs : s+l ≤ m) :
    Walking G (cutSeq p s l hs) := by
  intro i
  exact hp ⟨s+i.val, by omega⟩

lemma cut_inj {m : ℕ} {p : Seq V m} (hp : Function.Injective p) (s l : ℕ) (hs : s+l ≤ m) :
    Function.Injective (cutSeq p s l hs) := by
  intro i j h
  have hi := congrArg Fin.val (hp h)
  apply Fin.ext; dsimp [cutSeq] at hi; omega

lemma cut_cut {m l j : ℕ} (p : Seq V m) (s t : ℕ) (hs : s+l ≤ m) (ht : t+j ≤ l) :
    cutSeq (cutSeq p s l hs) t j ht = cutSeq p (s+t) j (by omega) := by
  funext i; simp [cutSeq, Nat.add_assoc]

lemma join_ext {j : ℕ} {p q : Seq V j} (i : ℕ) (hi : i  ≤  j)
    (h₁ : cutSeq p 0 i (by omega) = cutSeq q 0 i (by omega))
    (h₂ : cutSeq p i (j-i) (by omega) = cutSeq q i (j-i) (by omega)) : p=q := by
  funext b
  by_cases hb : b.val ≤ i
  · have := congrFun h₁ ⟨b.val, by omega⟩
    simpa [cutSeq] using this
  · have t := congrFun h₂ ⟨b.val-i, by omega⟩
    simpa [cutSeq, Nat.add_sub_of_le (show i  ≤  b.val by omega)] using t

/-- Forgetting everything except one contiguous window loses at most `D^(m-l)`
in multiplicity, by using rank labels for the steps outwards from the window. -/
theorem segment_bound [Fintype V] [DecidableRel G.Adj] (D : ℕ) (hD : 0<D)
    (hdeg : ∀ v, G.degree v  ≤  D) {m : ℕ} (P : Finset (Seq V m)) (pw : ∀ p ∈ P, Walking G p)
    (s l : ℕ) (hs : s+l ≤ m) : P.card  ≤  (segs P s l hs).card * D^(m-l) := by
  classical
  let emb (x : V) : ↑(G.neighborFinset x) ↪ Fin D := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, Fintype.card_fin]; exact hdeg x))
  let lab (x y : V) : Fin D := if hy : y ∈ G.neighborFinset x then emb x ⟨y,hy⟩ else ⟨0,hD⟩
  have sep (x y z : V) (hy : G.Adj x y) (hz : G.Adj x z) (e : lab x y=lab x z) : y=z := by
    rw [show lab x y = emb x ⟨y,(G.mem_neighborFinset x y).2 hy⟩ by simp [lab,hy],
      show lab x z = emb x ⟨z,(G.mem_neighborFinset x z).2 hz⟩ by simp [lab,hz]] at e
    exact congrArg Subtype.val ((emb x).injective e)
  let code {t : ℕ} (q : Seq V t) (i : Fin t) := lab (q i.castSucc) (q i.succ)
  have decode {t : ℕ} {q r : Seq V t} (hq : Walking G q) (hr : Walking G r)
      (he : q 0=r 0) (hc : code q=code r) : q=r := by
    funext i
    induction i using Fin.induction with
    | zero => exact he
    | succ i ih =>
      have hl := congrFun hc i
      simp only [code,ih] at hl
      exact sep _ _ _ (ih ▸ hq i) (hr i) hl
  let a (p : Seq V m) : Seq V s := (cutSeq p 0 s (by omega)) ∘ Fin.rev
  let b (p : Seq V m) : Seq V (m-(s+l)) := cutSeq p (s+l) (m-(s+l)) (by omega)
  let mid (p : Seq V m) := cutSeq p s l hs
  let f (p : Seq V m) := (mid p, code (a p), code (b p))
  let T := (segs P s l hs) ×ˢ (univ (α := Fin s → Fin D) ×ˢ univ (α := Fin (m-(s+l)) → Fin D))
  have e : P.card  ≤  T.card := by
    apply card_le_card_of_injOn f
    · intro p hp
      exact mem_product.mpr ⟨mem_segs.mpr ⟨p,hp,rfl⟩,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
    · intro p hp q hq eq
      have hmid : mid p= mid q := congrArg Prod.fst eq
      have wa (w : Seq V m) (hw : Walking G w) : Walking G (a w) := by
        intro i
        simpa only [a,Function.comp_apply,Fin.rev_castSucc,Fin.rev_succ] using
          (cut_walk hw 0 s (by omega) i.rev).symm
      have ea : a p=a q := decode (wa _ (pw _ hp)) (wa _ (pw _ hq))
        (by simpa [a,mid,cutSeq] using congrFun hmid 0) (congrArg (fun u => u.2.1) eq)
      have eb : b p=b q := decode (cut_walk (pw _ hp) _ _ _) (cut_walk (pw _ hq) _ _ _)
        (by simpa [b,mid,cutSeq] using congrFun hmid (Fin.last l)) (congrArg (fun u => u.2.2) eq)
      funext i
      by_cases h : i.val ≤ s
      · have hh := congrFun ea (Fin.rev ⟨i.val, by omega⟩)
        simpa [a,cutSeq] using hh
      by_cases h' : i.val ≤ s+l
      · have hh := congrFun hmid ⟨i.val-s, by omega⟩
        simpa [mid,cutSeq,Nat.add_sub_of_le (show s ≤ i.val by omega)] using hh
      · have hh := congrFun eb ⟨i.val-(s+l), by omega⟩
        simpa [b,cutSeq,Nat.add_sub_of_le (show s+l ≤ i.val by omega)] using hh
  simpa [T,← pow_add, show s+(m-(s+l)) = m-l by omega] using e

/-- Many windows with the same endpoints force one clean path after any bounded
internal ban if every shorter window has bounded multiplicity. -/
theorem many_windows_rich {m s j L M : ℕ} {P : Finset (Seq V m)}
    (pw : ∀ p ∈ P, Walking G p) (pi : ∀ p ∈ P, Function.Injective p)
    (hs : s+j ≤ m) (short : LightWindows P (j-1) L) {x y : V}
    (many : (j+1)*M*(L*L)<(windows P s j hs x y).card) : Rich G j M x y := by
  classical
  intro T hT
  let Q := windows P s j hs x y
  let hit (iu : Fin (j+1) × V) := Q.filter (fun q ↦ iu.1 ≠ 0 ∧ iu.1 ≠ Fin.last j ∧ q iu.1 = iu.2)
  have bound (iu : Fin (j+1) × V) : (hit iu).card  ≤  L*L := by
    rcases iu with ⟨i,u⟩
    by_cases h0 : i=0
    · simp [hit,h0]
    by_cases hlast : i=Fin.last j
    · simp [hit,hlast]
    have hi : 0 < i.val := by contrapose! h0; exact Fin.ext (by simpa only [Fin.val_zero] using Nat.eq_zero_of_le_zero h0)
    have hj : i.val < j := by contrapose! hlast; exact Fin.ext (by simp; omega)
    let U := windows P s i.val (by omega) x u
    let W := windows P (s+i.val) (j-i.val) (by omega) u y
    let mapW (q : Seq V j) := (cutSeq q 0 i.val (by omega), cutSeq q i.val (j-i.val) (by omega))
    have hmap : (hit (i,u)).card  ≤  (U×ˢW).card := by
      apply card_le_card_of_injOn mapW
      · intro q hq
        have hhit := mem_filter.mp hq
        have hmem := mem_windows.mp hhit.1
        obtain ⟨p,hp,ep⟩ := mem_segs.mp hmem.1
        have ep₁ : _ = cutSeq q 0 i.val (by omega) := (congrArg (fun z ↦ cutSeq z 0 i.val (by omega)) ep)
        have ep₂ : _ = cutSeq q i.val (j-i.val) (by omega) := (congrArg (fun z ↦ cutSeq z i.val (j-i.val) (by omega)) ep)
        simp only [cut_cut, Nat.add_zero] at ep₁ ep₂
        refine mem_product.mpr ⟨mem_windows.mpr ⟨mem_segs.mpr ⟨p,hp,ep₁⟩, ?_, ?_⟩,
          mem_windows.mpr ⟨mem_segs.mpr ⟨p,hp,ep₂⟩,?_, ?_⟩⟩
        · simpa [mapW,cutSeq] using hmem.2.1
        · simpa [mapW,cutSeq] using hhit.2.2.2
        · simpa [mapW,cutSeq] using hhit.2.2.2
        · exact (congrArg q (Fin.ext (show i.val+(j-i.val)=j by omega))).trans hmem.2.2
      · exact fun p _ q _ e => join_ext i.val hj.le (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact hmap.trans ((card_product U W) ▸ Nat.mul_le_mul (short s _ _ hi (by omega) x u)
      (short (s+i.val) _ _ (by omega) (by omega) u y))
  let Z := univ (α := Fin (j+1)) ×ˢ T
  have big : (Z.biUnion hit).card < Q.card := by
    have hz := card_biUnion_le_card_mul Z hit (L*L) (fun z _ ↦ bound z)
    calc _  ≤  Z.card*(L*L) := hz
         _  ≤  (j+1)*M*(L*L) := by simp only [Z,card_product,card_univ,Fintype.card_fin]; gcongr
         _ < _ := many
  have hn : ¬ Q ⊆ Z.biUnion hit := fun hh => big.not_ge (card_le_card hh)
  obtain ⟨q,hq,hnq⟩ := not_subset.mp hn
  have hmem := mem_windows.mp hq
  obtain ⟨p,hp,ep⟩ := mem_segs.mp hmem.1
  refine ⟨q,ep ▸ cut_walk (pw _ hp) s j hs,ep ▸ cut_inj (pi _ hp) s j hs,hmem.2.1,hmem.2.2,?_⟩
  intro i hi hi' hb
  exact hnq (mem_biUnion.mpr ⟨(i,q i),mem_product.mpr ⟨mem_univ _,hb⟩,
    mem_filter.mpr ⟨hq,hi,hi',rfl⟩⟩)

end Erdos571.Anchor.Window

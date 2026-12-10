import Submission.Parts.Sparse

/-! Embedding a complete link using a high-degree last-edge core. Connectors are grown
one at a time, reserving all branch vertices before any growth. -/
namespace ET.LinkProof
open Finset
noncomputable section
variable {V α : Type}

def Full (G : SimpleGraph V) (c : V → Bool) (k s : ℕ) : Prop :=
  ∃ L : Link G c k, s ≤ Fintype.card L.X ∧ s ≤ Fintype.card L.Y ∧ L.edges = univ

def reserve (k s : ℕ) := 2*s+2+s*s*k+k+s+4

/-- Enough paths with light proper segments let us avoid a prescribed set internally. -/
lemma avoid_rich {m B : ℕ} {G : SimpleGraph V} (P : Finset (Seq V (m+1))) (ht : Thin P m B)
    (hw : ∀ p ∈ P, Walks G p) (hi : ∀ p ∈ P, Function.Injective p) (x y : V) (S : Finset V)
    (hcard : S.card*m*(B*B) < (fib P ends (x,y)).card) :
    ∃ f : Fin m → V, Function.Injective f ∧ (∀ i, f i ∉ S) ∧ (x :: (List.ofFn f ++ [y])).IsChain G.Adj := by
  classical
  let Q := fib P ends (x,y)
  have hex : ∃ p ∈ Q, ∀ i : Fin m, pt p (i+1) ∉ S := by
    by_contra! h
    let I := S ×ˢ (univ : Finset (Fin m))
    let F (z : V × Fin m) := fib Q (pt · (z.2+1)) z.1
    have hb : Q.card ≤ I.card * (B*B) := count_cover Q I F _ (by
      intro p hp; obtain ⟨i,he⟩ := h _ hp
      exact ⟨(_,i),mem_product.mpr ⟨he,mem_univ _⟩,mem_fib.mpr ⟨hp,rfl⟩⟩) (by
      rintro ⟨v,i⟩ _; apply split_bound ht (i := i+1) (by omega) (by omega) (by omega) _ (fun _ h => (mem_fib.mp (mem_fib.mp h).1).1) x y v
      intro p hp; exact ⟨(mem_fib.mp (mem_fib.mp hp).1).2,(mem_fib.mp hp).2⟩)
    exact (not_lt_of_ge (by simpa [I,Q] using hb)) hcard
  obtain ⟨p,hp,ha⟩ := hex; obtain ⟨hp',he⟩ := mem_fib.mp hp
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  refine ⟨fun i => pt p (i+1),?_,ha,?_⟩
  · intro i l h
    change pt p (i+1) = pt p (l+1) at h
    rw [pt_eq _ (by omega),pt_eq _ (show l.val+1 ≤ m+1 by omega)] at h
    have eq := congrArg Fin.val (hi _ hp' h); exact Fin.ext (by dsimp at eq; omega)
  · simpa [hx,hy] using chain_seq (hw _ hp')

open Classical in
/-- Grow backwards from the right branch. Layer zero is the terminal side of the core. -/
lemma grow_tail (G : SimpleGraph V) (side : ℕ → Finset V) (M : ℕ)
    (hs : ∀ i b, b ∈ side (i+1) → M ≤ ((side i).filter (G.Adj b)).card)
    (r : ℕ) (b : V) (hb : b ∈ side r) (S : Finset V) (hS : S.card+r < M) :
    ∃ l : List V, l.length = r ∧ l.Nodup ∧ (∀ v ∈ l, v ∉ S) ∧ (l++[b]).IsChain G.Adj ∧
      ∃ z ∈ side 0, (l++[b]).head? = some z := by
  induction r generalizing b S with
  | zero => exact ⟨[],rfl,by simp,by simp,by simp,b,hb,rfl⟩
  | succ r ih =>
    obtain ⟨v,hv,hfresh⟩ := exists_mem_notMem_of_card_lt_card ((by omega : S.card < M).trans_le (hs r b hb))
    obtain ⟨hv,hadj⟩ := mem_filter.mp hv
    obtain ⟨l,hlen,hnd,havoid,hchain,z,hz,head⟩ := ih v hv (insert v S) (by have := card_insert_le v S; omega)
    refine ⟨l++[v],by simp [hlen],List.nodup_append.mpr ⟨hnd,by simp,?_⟩,?_,?_,z,hz,?_⟩
    · intro a ha w hw; simp only [List.mem_singleton] at hw; subst w
      exact fun e => havoid _ ha (mem_insert.mpr (Or.inl e))
    · intro a ha; rcases List.mem_append.mp ha with he | he
      · exact fun h => havoid _ he (mem_insert_of_mem h)
      · simpa using List.mem_singleton.mp he ▸ hfresh
    · simpa [List.append_assoc] using (List.isChain_split (l₁ := l) (c := v) (l₂ := [b]) (R := G.Adj)).mpr ⟨hchain,List.isChain_pair.mpr hadj.symm⟩
    · cases l <;> simpa using head

/-- Choose one block per request, excluding all earlier blocks. -/
lemma choose_blocks [Nonempty V] (k : ℕ) (base : Finset V) (ok : α → (Fin k → V) → Prop)
    (E : Finset α) (gen : ∀ e ∈ E, ∀ S : Finset V, base ⊆ S → S.card ≤ base.card+E.card*k →
      ∃ f : Fin k → V, ok e f ∧ Function.Injective f ∧ ∀ i, f i ∉ S) :
    ∃ f : α → Fin k → V, (∀ e ∈ E, ok e (f e) ∧ ∀ i, f e i ∉ base) ∧
      ∀ e ∈ E, ∀ e' ∈ E, ∀ i j, f e i = f e' j → e = e' ∧ i = j := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ _ => Classical.arbitrary V,by simp,by simp⟩
  | @insert a E ha ih =>
    obtain ⟨f,hf,hinj⟩ := ih (fun e he S hS hcard => gen e (mem_insert_of_mem he) S hS (hcard.trans (by rw [card_insert_of_notMem ha]; gcongr; omega)))
    let used := (E ×ˢ (univ : Finset (Fin k))).image (fun z => f z.1 z.2)
    have hused (e) (he : e ∈ E) (i : Fin k) : f e i ∈ used := mem_image_of_mem _ (mem_product.mpr ⟨he,mem_univ _⟩ : (e,i) ∈ E ×ˢ univ)
    have hc : used.card ≤ E.card*k := card_image_le.trans_eq (by simp)
    obtain ⟨p,hp,hi,hfresh⟩ := gen a (mem_insert_self ..) (base ∪ used) subset_union_left (by
      have := card_union_le base used; rw [card_insert_of_notMem ha, Nat.succ_mul]; omega)
    let g (e : α) := if e = a then p else f e
    refine ⟨g,?_,?_⟩
    · intro e he; by_cases h : e=a
      · subst e; simp only [g,if_true]; exact ⟨hp,fun i h => hfresh i (mem_union_left _ h)⟩
      · simpa [g,h] using hf e (mem_of_mem_insert_of_ne he h)
    · intro e he e' he' i j eq
      by_cases h : e=a <;> by_cases h' : e'=a <;> simp only [g,if_pos,h,h'] at eq
      · exact ⟨h.trans h'.symm,hi eq⟩
      · exact (hfresh i (mem_union_right _ (eq ▸ hused e' (mem_of_mem_insert_of_ne he' h') j))).elim
      · exact (hfresh j (mem_union_right _ (eq ▸ hused e (mem_of_mem_insert_of_ne he h) i))).elim
      · exact hinj _ (mem_of_mem_insert_of_ne he h) _ (mem_of_mem_insert_of_ne he' h') i j eq

open Classical in
/-- Embed the link once a terminal core rich to the already chosen left branches is given. -/
lemma build_full {k m s : ℕ} (hm : m ≤ k) (G : SimpleGraph V) (c : V → Bool)
    (w : V) (A : Finset V) (hA : A.card = s) (ha : ∀ x ∈ A, G.Adj w x)
    (side : ℕ → Finset V) (hsize : ∀ i, reserve k s < (side i).card)
    (hstep : ∀ i b, b ∈ side (i+1) → reserve k s + 1 ≤ ((side i).filter (G.Adj b)).card)
    (rich : ∀ x ∈ A, ∀ z ∈ side 0, ∀ T : Finset V, T.card ≤ reserve k s →
      ∃ f : Fin m → V, Function.Injective f ∧ (∀ i, f i ∉ T) ∧ (x :: (List.ofFn f ++ [z])).IsChain G.Adj) : Full G c k s := by
  let : Nonempty V := ⟨w⟩
  let r := k-m
  let F := insert w A
  have hF : F.card ≤ s+1 := (card_insert_le ..).trans_eq (by rw [hA])
  obtain ⟨h,hmem,hfree⟩ := exists_mem_notMem_of_card_lt_card (hF.trans_lt ((by dsimp [reserve]; omega : s+1 ≤ reserve k s).trans_lt (hsize (r+1))))
  let NB := ((side r).filter (G.Adj h)) \ insert h F
  have hB : s ≤ NB.card := by
    have := hstep r h hmem; have := card_insert_le h F
    exact le_trans (by dsimp [reserve] at *; omega) (le_card_sdiff ..)
  obtain ⟨B,hB,hBs⟩ := exists_subset_card_eq hB
  have bspec (y : B) : y.val ∈ side r ∧ G.Adj h y.val ∧ y.val ∉ insert h F := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp (hB y.property); exact ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2,hn⟩
  let base := insert w (insert h (A ∪ B))
  have hbsize : base.card ≤ 2*s+2 := by
    have := card_insert_le w (insert h (A ∪ B)); have := card_insert_le h (A ∪ B); have := card_union_le A B; dsimp [base]; omega
  let E := (univ : Finset (A × B))
  have hE : E.card = s*s := by simp [E,hA,hBs]
  let ok (e : A × B) (f : Fin k → V) := (e.1.val :: (List.ofFn f ++ [e.2.val])).IsChain G.Adj
  obtain ⟨f,hf,hclean⟩ := choose_blocks k base ok E (by
    intro e he S hsub hSc
    have hlim : S.card+r ≤ reserve k s := by dsimp [reserve,r]; rw [hE] at hSc; omega
    obtain ⟨l,hl,lnd,lfresh,lc,z,hz,lhead⟩ := grow_tail G side _ hstep r e.2.val (bspec e.2).1 S (by omega)
    obtain ⟨g,gi,gfresh,gc⟩ := rich e.1.val e.1.property z hz (S ∪ l.toFinset) (by
      have := card_union_le S l.toFinset; have := l.toFinset_card_le; omega)
    let ls := List.ofFn g ++ l
    have hlen : ls.length = k := by simp [ls,hl,r]; omega
    have nd : ls.Nodup := List.nodup_append.mpr ⟨List.nodup_ofFn.mpr gi,lnd,by
      intro v hv b hb eq; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv; subst b; exact gfresh i (mem_union_right _ (List.mem_toFinset.mpr hb))⟩
    let f (i : Fin k) := ls.get (i.cast hlen.symm)
    have hlist : List.ofFn f = ls := by dsimp [f]; subst_vars; simp
    refine ⟨f,?_,List.nodup_ofFn.mp (hlist ▸ nd),?_⟩
    · change (e.1.val :: (List.ofFn f ++ [e.2.val])).IsChain G.Adj
      rw [hlist]; unfold ls; rw [List.append_assoc]
      obtain ⟨tail,ht⟩ := List.head?_eq_some_iff.mp lhead
      rw [ht]; exact List.isChain_cons_split.mpr ⟨gc,ht ▸ lc⟩
    · intro i hi; have hx : f i ∈ ls := List.get_mem ..
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hx; exact gfresh j (mem_union_left _ (hj ▸ hi))
      · exact lfresh _ hx hi)
  let apex (b : Bool) := if b then h else w
  have hne : h ≠ w := fun eq => hfree (mem_insert.mpr (Or.inl eq))
  have ai : Function.Injective apex := by intro a b eq; cases a <;> cases b <;> simp_all [apex,eq_comm]
  let mid (e : E) := f e.val
  have mi : Function.Injective (fun t : E × Fin k => mid t.1 t.2) := by
    rintro ⟨e,i⟩ ⟨e',j⟩ eq; have hh := hclean _ e.property _ e'.property i j eq
    exact Prod.ext (Subtype.ext hh.1) hh.2
  have mf (e : E) (i : Fin k) : mid e i ∉ base := (hf _ e.property).2 i
  have xb (x : A) : x.val ∈ base := by simp [base,x.property]
  have yb (y : B) : y.val ∈ base := by simp [base,y.property]
  have ab (b : Bool) : apex b ∈ base := by cases b <;> simp [base,apex]
  let L : Link G c k := { X := A, Y := B, edges := E, apex := apex, left := Subtype.val, right := Subtype.val, mid := mid
                          spokeL := fun x => ha _ x.property, spokeR := fun y => (bspec y).2.1, path := fun e => (hf _ e.property).1
                          inj := by
                            apply ai.sumElim
                            · apply Subtype.val_injective.sumElim
                              · exact Subtype.val_injective.sumElim mi (by rintro y ⟨e,i⟩ eq; exact mf e i (eq ▸ yb y))
                              · rintro x (y | ⟨e,i⟩) eq
                                · change x.val = y.val at eq; exact (bspec y).2.2 (mem_insert_of_mem (mem_insert_of_mem (eq ▸ x.property)))
                                · change x.val = mid e i at eq; exact mf e i (eq ▸ xb x)
                            · rintro b (x | y | ⟨e,i⟩) eq
                              · change apex b = x.val at eq; cases b
                                · exact (ha _ x.property).ne eq
                                · change h = x.val at eq; exact hfree (mem_insert_of_mem (eq ▸ x.property))
                              · change apex b = y.val at eq; apply (bspec y).2.2
                                cases b
                                · exact mem_insert_of_mem (mem_insert.mpr (Or.inl eq.symm))
                                · exact mem_insert.mpr (Or.inl eq.symm)
                              · change apex b = mid e i at eq; exact mf e i (eq ▸ ab b) }
  exact ⟨L,by simpa only [L,Fintype.card_coe] using hA.ge,by simpa only [L,Fintype.card_coe] using hBs.ge,rfl⟩
end
end ET.LinkProof

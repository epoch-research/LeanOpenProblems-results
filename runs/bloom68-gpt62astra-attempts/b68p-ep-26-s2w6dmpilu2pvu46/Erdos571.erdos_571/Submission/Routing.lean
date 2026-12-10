import Submission.Interfaces

/-! Routing a pattern in a rectangle of robust pairs. The two end embeddings
reserve the hooks, principals, and the short tails. For each edge, a chain of
robust links is then chosen with all its interior labels fresh. -/

namespace E571
open Finset Function SimpleGraph
noncomputable section
namespace RoutingProof

variable {V : Type} {G : SimpleGraph V}

private def fiber [Fintype V] (G : SimpleGraph V) (j : ℕ) (x y : V) (Z : Finset V) :
    Finset (Word V j) := by
  classical exact (paths G j).filter fun f ↦ endpoints f = (x,y) ∧ Avoids f Z

private lemma mem_fiber [Fintype V] {j : ℕ} {x y : V} {Z : Finset V} {f : Word V j} :
    f ∈ fiber G j x y Z ↔ IsPath G f ∧ f 0 = x ∧ f (Fin.last j) = y ∧ Avoids f Z := by
  classical simp [fiber, paths, endpoints, and_assoc]

/-- Count all paths from one spare start, deleting forbidden *ends* as well
as requiring the robust witnesses to avoid the forbidden set internally. -/
private lemma seed_paths [Fintype V] {j D A L N : ℕ} {x : V} {Y U : Finset V}
    (hx : x ∉ U) (hU : U.card ≤ L) (hsmall : 2*U.card < Y.card)
    (hY : D^(j-1) ≤ A*Y.card) (hL : 2*N*A < L)
    (hrob : ∀ y ∈ Y, Robust G j L x y) :
    ∃ S : Finset (Word V j), (∀ f ∈ S, IsPath G f ∧ f 0 = x ∧ f (Fin.last j) ∈ Y ∧
      ∀ i, f i ∉ U) ∧ N*D^(j-1) < S.card := by
  classical
  let T := Y \ U
  let F := fun y ↦ fiber G j x y U
  refine ⟨T.biUnion F, ?_, ?_⟩
  · intro f hf
    obtain ⟨y, hy, hf⟩ := mem_biUnion.mp hf
    obtain ⟨hyY,hyU⟩ := mem_sdiff.mp hy
    obtain ⟨hp,hx',hy',ha⟩ := mem_fiber.mp hf
    refine ⟨hp,hx',hy' ▸ hyY, fun i ↦ ?_⟩
    by_cases h : i.val = 0
    · have hi : i = 0 := Fin.ext h
      rwa [hi, hx']
    by_cases h' : i.val = j
    · have hi : i = Fin.last j := Fin.ext h'
      rwa [hi, hy']
    exact ha i h h'
  · have dj : (T : Set V).PairwiseDisjoint F := by
      intro y _ z _ hne
      refine Finset.disjoint_left.mpr fun {f} hf hg ↦ hne ?_
      exact (mem_fiber.mp hf).2.2.1.symm.trans (mem_fiber.mp hg).2.2.1
    have ht := card_le_card_sdiff_add_card (s := Y) (t := U)
    change Y.card ≤ T.card + U.card at ht
    have ht' : Y.card ≤ 2*T.card := by omega
    have htpos : 0 < T.card := by omega
    calc
      N*D^(j-1) ≤ N*(A*Y.card) := Nat.mul_le_mul_left _ hY
      _ ≤ T.card*(2*N*A) := by nlinarith only [Nat.mul_le_mul_left (N*A) ht']
      _ < T.card*L := Nat.mul_lt_mul_of_pos_left hL htpos
      _ = ∑ _y ∈ T, L := by simp
      _ ≤ ∑ y ∈ T, (F y).card := sum_le_sum fun y hy ↦ hrob y (mem_sdiff.mp hy).1 U hU
      _ = _ := (card_biUnion dj).symm

/-- A list of private interior labels; the specified ends need not be fresh. -/
private abbrev Chain (G : SimpleGraph V) (x : V) (u : List V) (y : V) :=
  (x :: (u ++ [y])).IsChain G.Adj

private def Route (G : SimpleGraph V) (x y : V) (m : ℕ) (Z : Finset V) : Prop :=
  ∃ u : List V, u.length + 1 = m ∧ Chain G x u y ∧ u.Nodup ∧ ∀ a ∈ u, a ∉ Z

private lemma route_reverse {x y : V} {m : ℕ} {Z : Finset V} (h : Route G x y m Z) :
    Route G y x m Z := by
  obtain ⟨u,hlen,hc,hn,ha⟩ := h
  refine ⟨u.reverse, by simpa using hlen, ?_, by simpa using hn, fun a h ↦ ha a (by simpa using h)⟩
  have hr := List.isChain_reverse.mpr (List.IsChain.imp (fun {_ _} h ↦ G.adj_symm h) hc)
  simpa [List.reverse_cons, List.reverse_append] using hr

private lemma ofFn_chain {m : ℕ} {f : Word V m}
    (h : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)) : (List.ofFn f).IsChain G.Adj :=
  List.isChain_ofFn.mpr fun i hi ↦ h ⟨i, by omega⟩

private lemma robust_route [Fintype V] {x y : V} {j L : ℕ} (hj : 0 < j) (hL : 0 < L)
    (h : Robust G j L x y) (Z : Finset V) (hz : Z.card ≤ L) : Route G x y j Z := by
  classical
  obtain ⟨f,hf⟩ := card_pos.mp (hL.trans_le (show L ≤ (fiber G j x y Z).card from h Z hz))
  obtain ⟨hp,hx,hy,ha⟩ := mem_fiber.mp hf
  cases j with
  | zero => omega
  | succ n =>
    let mid := fun i : Fin n ↦ f i.castSucc.succ
    refine ⟨List.ofFn mid, by simp, ?_, List.nodup_ofFn.mpr ?_, ?_⟩
    · have hc := ofFn_chain hp.2
      rw [List.ofFn_succ, List.ofFn_succ_last (f := fun i : Fin (n+1) ↦ f i.succ)] at hc
      simpa only [Fin.succ_last, hx, hy] using hc
    · exact hp.1.comp ((Fin.succ_injective _).comp (Fin.castSucc_injective _))
    · intro a hmem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
      exact ha i.castSucc.succ (by simp) (by simp [Nat.ne_of_lt i.isLt])

private def pool (X Y : Finset V) (n : ℕ) := if n % 2 = 0 then Y else X

private lemma one_link [Fintype V] {j L : ℕ} {X Y : Finset V} (hj : 0 < j) (hL : 0 < L)
    (hr : ∀ x ∈ X, ∀ y ∈ Y, Robust G j L x y) {n : ℕ} {x z : V}
    (hx : x ∈ pool X Y (n+1)) (hz : z ∈ pool X Y n) (Z : Finset V) (hZ : Z.card ≤ L) :
    Route G x z j Z := by
  by_cases hn : n % 2 = 0
  · have hn' : (n+1) % 2 ≠ 0 := by omega
    simp only [pool, if_neg hn', if_pos hn] at hx hz
    exact robust_route hj hL (hr x hx z hz) Z hZ
  · have hn' : (n+1) % 2 = 0 := by omega
    simp only [pool, if_pos hn', if_neg hn] at hx hz
    exact route_reverse (robust_route hj hL (hr z hz x hx) Z hZ)

/-- Choose joints as needed. Each step consumes just `j` new labels: one
joint and the `j-1` interiors of its link. -/
private lemma route_links [Fintype V] {j p L : ℕ} {X Y : Finset V}
    (hj : 0 < j) (hp : p ≤ L) (hL : 0 < L) (hX : p ≤ X.card) (hY : p ≤ Y.card)
    (hr : ∀ x ∈ X, ∀ y ∈ Y, Robust G j L x y) (n : ℕ) (hn : 1 ≤ n)
    (x y : V) (hx : x ∈ pool X Y n) (hy : y ∈ Y) (Z : Finset V) (hz : Z.card + n*j < p) :
    Route G x y (n*j) Z := by
  classical
  induction n, hn using Nat.le_induction generalizing x Z with
  | base =>
    simpa only [one_mul] using robust_route hj hL (hr x (by simpa [pool] using hx) y hy) Z (by omega)
  | succ n hn ih =>
    rw [Nat.succ_mul] at hz ⊢
    have hc : p ≤ (pool X Y n).card := by unfold pool; split <;> assumption
    obtain ⟨z,hzpool,hfresh⟩ := exists_mem_notMem_of_card_lt_card (s := Z) (t := pool X Y n) (by omega)
    have hi := card_insert_le z Z
    obtain ⟨u,hu,hxu,hnu,hau⟩ := one_link hj hL hr hx hzpool (insert z Z) (by omega)
    let W := insert z Z ∪ u.toFinset
    have hw : W.card ≤ Z.card + j := by
      have h := card_union_le (insert z Z) u.toFinset
      have := u.toFinset_card_le
      dsimp [W]; omega
    obtain ⟨w,hwlen,hzw,hnw,haw⟩ := ih z hzpool W (by omega)
    have hznot : z ∉ w := fun h ↦ haw _ h (by simp [W])
    have hunot : z ∉ u := fun h ↦ hau _ h (by simp)
    have hdj : u.Disjoint w := List.disjoint_left.mpr fun {a} ha hb ↦
      haw a hb (mem_union_right _ (List.mem_toFinset.mpr ha))
    refine ⟨u ++ z :: w, by simp only [List.length_append,List.length_cons]; omega, ?_,
      hnu.append (List.nodup_cons.mpr ⟨hznot,hnw⟩) (List.disjoint_cons_right.mpr ⟨hunot,hdj⟩), ?_⟩
    · simpa only [Chain, List.append_assoc, List.cons_append] using
        (List.isChain_cons_split.mpr ⟨hxu,hzw⟩)
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact fun h ↦ hau a ha (mem_insert_of_mem h)
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact hfresh
        · exact fun h ↦ haw a ha (mem_union_left _ (mem_insert_of_mem h))

/-- Greedy packing of requests on a finite index type. The new request
forbids the fixed end embeddings and every previously chosen interior. -/
private lemma pack {E : Type} [Fintype E] (B : Finset V) (d : ℕ) (good : E → List V → Prop)
    (make : ∀ e (Z : Finset V), Z.card ≤ B.card + Fintype.card E * d →
      ∃ u : List V, u.length = d ∧ good e u ∧ u.Nodup ∧ ∀ a ∈ u, a ∉ Z) :
    ∃ u : E → List V, (∀ e, (u e).length = d ∧ good e (u e) ∧ (u e).Nodup ∧
      ∀ a ∈ u e, a ∉ B) ∧ ∀ e f, e ≠ f → (u e).Disjoint (u f) := by
  classical
  have go (s : Finset E) : ∃ u : E → List V,
      (∀ e ∈ s, (u e).length = d ∧ good e (u e) ∧ (u e).Nodup ∧ ∀ a ∈ u e, a ∉ B) ∧
      ∀ e ∈ s, ∀ f ∈ s, e ≠ f → (u e).Disjoint (u f) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ [], by simp, by simp⟩
    | @insert e s hnew ih =>
      obtain ⟨u,hu,hd⟩ := ih
      let used := s.biUnion fun f ↦ (u f).toFinset
      have hc : used.card ≤ Fintype.card E * d := calc
        used.card ≤ ∑ f ∈ s, (u f).toFinset.card := card_biUnion_le
        _ ≤ s.card * d := sum_le_card_nsmul _ _ _ fun f hf ↦
          ((u f).toFinset_card_le).trans_eq (hu f hf).1
        _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ _)
      obtain ⟨w,hw,hg,hn,ha⟩ := make e (B ∪ used) ((card_union_le B used).trans (Nat.add_le_add_left hc _))
      have dj {f : E} (hf : f ∈ s) : w.Disjoint (u f) := List.disjoint_left.mpr fun {a} ha' hb ↦
        ha a ha' (mem_union_right _ (mem_biUnion.mpr ⟨f,hf,List.mem_toFinset.mpr hb⟩))
      let u' := update u e w
      have he : u' e = w := update_self ..
      have hs {f : E} (hf : f ∈ s) : u' f = u f := update_of_ne (ne_of_mem_of_not_mem hf hnew) ..
      refine ⟨u', ?_, ?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · rw [he]; exact ⟨hw,hg,hn,fun a h hB ↦ ha a h (mem_union_left _ hB)⟩
        · rw [hs hf]; exact hu f hf
      · intro f hf g hg hne
        by_cases hfe : f = e
        · subst f
          have hgs := (mem_insert.mp hg).resolve_left hne.symm
          rw [he, hs hgs]; exact dj hgs
        have hfs := (mem_insert.mp hf).resolve_left hfe
        by_cases hge : g = e
        · subst g; rw [hs hfs, he]; exact (dj hfs).symm
        have hgs := (mem_insert.mp hg).resolve_left hge
        rw [hs hfs, hs hgs]; exact hd f hfs g hgs hne
  obtain ⟨u,hu,hd⟩ := go univ
  exact ⟨u, fun e ↦ hu e (mem_univ _), fun e f ↦ hd e (mem_univ _) f (mem_univ _)⟩

/-- Convert lists with private interiors to the exact `CV` labeling. -/
private lemma assemble {P : Pattern} {k : ℕ} (a : (Bool ⊕ P.V) ↪ V)
    (hooks : ∀ v, G.Adj (a (.inl (P.col v))) (a (.inr v))) (u : P.E → List V)
    (len : ∀ e, (u e).length = k) (hn : ∀ e, (u e).Nodup)
    (ha : ∀ e b, a b ∉ u e) (dj : ∀ e f, e ≠ f → (u e).Disjoint (u f))
    (hc : ∀ e, Chain G (a (.inr (P.l e))) (u e) (a (.inr (P.r e)))) : Cabled P k G := by
  let atPos (e : P.E) (i : Fin k) := (u e).get (Fin.cast (len e).symm i)
  have hm (e : P.E) (i : Fin k) : atPos e i ∈ u e := List.get_mem ..
  have hin : Injective (fun t : P.E × Fin k ↦ atPos t.1 t.2) := by
    rintro ⟨e,i⟩ ⟨f,j⟩ h
    change atPos e i = atPos f j at h
    by_cases hef : e = f
    · subst f
      have hij := (hn e).get_inj_iff.mp h
      exact congrArg (Prod.mk e) ((Fin.cast_injective _) hij)
    · exact (List.disjoint_left.mp (dj e f hef) (hm e i) (h ▸ hm f j)).elim
  let draw : CV P k → V
    | .inl b => a (.inl b)
    | .inr (.inl v) => a (.inr v)
    | .inr (.inr (e,i)) => atPos e i
  have hne (b : Bool ⊕ P.V) (e : P.E) (i : Fin k) : a b ≠ atPos e i := fun h ↦
    ha e b (h ▸ hm e i)
  have hi : Injective draw := by
    rintro (b|v|⟨e,i⟩) (c|w|⟨f,j⟩) h
    · simpa using a.injective h
    · simpa using a.injective h
    · exact (hne _ _ _ h).elim
    · simpa using a.injective h
    · simpa using a.injective h
    · exact (hne _ _ _ h).elim
    · exact (hne _ _ _ h.symm).elim
    · exact (hne _ _ _ h.symm).elim
    · exact congrArg (fun t ↦ Sum.inr (Sum.inr t)) (hin h)
  refine ⟨⟨draw,hi⟩, hooks, fun e i ↦ ?_⟩
  let f := fun t ↦ draw (cpos P k e t)
  have eqn : List.ofFn f = a (.inr (P.l e)) :: (u e ++ [a (.inr (P.r e))]) := by
    rw [List.ofFn_succ, List.ofFn_succ_last (f := fun i : Fin (k+1) ↦ f i.succ)]
    have hm' (i : Fin k) : f i.castSucc.succ = atPos e i := by simp [f,cpos,draw,Nat.ne_of_lt i.isLt]
    simp_rw [hm']
    have heq : List.ofFn (atPos e) = u e :=
      (List.ofFn_congr (len e) (u e).get).symm.trans (List.ofFn_get _)
    rw [heq, Fin.succ_last]
    simp [f, draw, cpos]
  have hchain : (List.ofFn f).IsChain G.Adj := eqn ▸ hc e
  exact List.isChain_ofFn.mp hchain i (by have := i.isLt; omega)

private abbrev Side (P : Pattern) (b : Bool) := {v : P.V // P.col v = b}
private abbrev LeftV (P : Pattern) := Unit ⊕ Side P false
private abbrev RightV (P : Pattern) (r : ℕ) := FanV (Side P true) P.E r
private abbrev Ends (P : Pattern) (r : ℕ) := LeftV P ⊕ RightV P r
private def li (P : Pattern) (e : P.E) : Side P false := ⟨P.l e, P.cl e⟩
private def ri (P : Pattern) (e : P.E) : Side P true := ⟨P.r e, P.cr e⟩

private def anchor (P : Pattern) (r : ℕ) : Bool ⊕ P.V → Ends P r
  | .inl false => .inl (.inl ())
  | .inl true => .inr (.inl ())
  | .inr v => if h : P.col v = false then .inl (.inr ⟨v,h⟩) else
      .inr (.inr (.inl ⟨v, Bool.eq_true_of_not_eq_false h⟩))

private def readEnd (P : Pattern) (r : ℕ) : Ends P r → Option (Bool ⊕ P.V)
  | .inl (.inl _) => some (.inl false)
  | .inl (.inr v) => some (.inr v.val)
  | .inr (.inl _) => some (.inl true)
  | .inr (.inr (.inl v)) => some (.inr v.val)
  | .inr (.inr (.inr _)) => none

private lemma read_anchor (P : Pattern) (r : ℕ) (s : Bool ⊕ P.V) :
    readEnd P r (anchor P r s) = some s := by
  rcases s with (_|_)|v
  · rfl
  · rfl
  · simp only [anchor]; split <;> rfl

private def anchors (P : Pattern) (r : ℕ) : Bool ⊕ P.V ↪ Ends P r :=
  ⟨anchor P r, fun a b h ↦ Option.some.inj (by simpa only [read_anchor] using congrArg (readEnd P r) h)⟩

private def tag (P : Pattern) {r : ℕ} (e : P.E) (z : Fin r) : Ends P r := .inr (.inr (.inr (e,z)))

private lemma tag_ne {P : Pattern} {r : ℕ} (e : P.E) (z : Fin r) (s : Bool ⊕ P.V) :
    tag P e z ≠ anchors P r s := by
  intro h
  have h' := congrArg (readEnd P r) h
  change none = readEnd P r (anchor P r s) at h'
  rw [read_anchor] at h'
  contradiction

private def joinEmb {I J : Type} (a : I ↪ V) (b : J ↪ V) (h : ∀ i j, a i ≠ b j) : (I ⊕ J) ↪ V :=
  ⟨Sum.elim a b, by
    rintro (i|j) (i'|j') he
    · exact congrArg Sum.inl (a.injective he)
    · exact (h _ _ he).elim
    · exact (h _ _ he.symm).elim
    · exact congrArg Sum.inr (b.injective he)⟩

private lemma neighbor_star {I : Type} [Fintype I] {X : Finset V} {v : V}
    (hX : Fintype.card I ≤ X.card) (hadj : ∀ x ∈ X, G.Adj v x) :
    ∃ a : (Unit ⊕ I) ↪ V, (∀ i : I, G.Adj (a (.inl ())) (a (.inr i))) ∧ ∀ i : I, a (.inr i) ∈ X := by
  obtain ⟨f⟩ : Nonempty (I ↪ X) := Embedding.nonempty_iff_card_le.mpr (by simpa using hX)
  let c : Unit ↪ V := ⟨fun _ ↦ v, fun _ _ _ ↦ Subsingleton.elim ..⟩
  let b : I ↪ V := f.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hb (i : I) : b i ∈ X := (f i).property
  exact ⟨joinEmb c b (fun _ i ↦ (hadj _ (hb i)).ne), fun i ↦ hadj _ (hb i), hb⟩

/-- Splice at the tip using the reversed list of the fan's private vertices.
If `r=0`, this list is empty and the tip is the principal itself. -/
private lemma splice {I E : Type} (ι : E → I) (r : ℕ) (g : FanV I E r → V) (e : E)
    (hadj : ∀ z : Fin r, G.Adj (g (fanpos ι r e z.castSucc)) (g (fanpos ι r e z.succ)))
    {x : V} {u : List V} (hc : Chain G x u (g (fanpos ι r e (Fin.last r)))) :
    Chain G x (u ++ (List.ofFn fun z : Fin r ↦ g (.inr (.inr (e,z)))).reverse) (g (.inr (.inl (ι e)))) := by
  let f := fun i ↦ g (fanpos ι r e i)
  have hs : (List.ofFn f).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (List.IsChain.imp (fun {_ _} h ↦ G.adj_symm h) (ofFn_chain hadj))
  have first : (List.ofFn f).reverse = (List.ofFn fun z : Fin r ↦ g (.inr (.inr (e,z)))).reverse ++
      [g (.inr (.inl (ι e)))] := by rw [List.ofFn_succ (f := f), List.reverse_cons]; rfl
  have last : (List.ofFn f).reverse = f (Fin.last r) :: (List.ofFn fun z : Fin r ↦ f z.castSucc).reverse := by
    rw [List.ofFn_succ_last (f := f), List.reverse_append]; rfl
  unfold Chain
  rw [List.append_assoc, ← first, last]
  exact List.isChain_cons_split.mpr ⟨hc, last ▸ hs⟩

/-- Once the two disjoint end systems are placed, all remaining requests use
only the robust rectangle. Tails are in the fixed forbidden image; they are
added to their own edges only after the robust links have been packed. -/
private lemma wire [Fintype V] {P : Pattern} {k j q r p L : ℕ} {X Y : Finset V}
    (hj : 0 < j) (hq : 1 ≤ q) (hm : q*j + r = k+1)
    (room : Fintype.card (Ends P r) + Fintype.card P.E * (q*j-1) + q*j < p)
    (hp : p ≤ L) (hL : 0 < L) (hX : p ≤ X.card) (hY : p ≤ Y.card)
    (hr : ∀ x ∈ X, ∀ y ∈ Y, Robust G j L x y)
    (a : LeftV P ↪ V) (b : RightV P r ↪ V) (hab : ∀ i w, a i ≠ b w)
    (ahl : ∀ i : Side P false, G.Adj (a (.inl ())) (a (.inr i)))
    (ahx : ∀ i : Side P false, a (.inr i) ∈ pool X Y q)
    (bhr : ∀ i : Side P true, G.Adj (b (.inl ())) (b (.inr (.inl i))))
    (bhe : ∀ e (z : Fin r), G.Adj (b (fanpos (ri P) r e z.castSucc)) (b (fanpos (ri P) r e z.succ)))
    (bhy : ∀ e, b (fanpos (ri P) r e (Fin.last r)) ∈ Y) : Cabled P k G := by
  classical
  let both : Ends P r ↪ V := joinEmb a b hab
  let nodes := (anchors P r).trans both
  have hooks (v : P.V) : G.Adj (nodes (.inl (P.col v))) (nodes (.inr v)) := by
    change G.Adj (both (anchor P r (.inl (P.col v)))) (both (anchor P r (.inr v)))
    by_cases h : P.col v = false
    · have hl : anchor P r (.inl (P.col v)) = .inl (.inl ()) := by rw [h]; rfl
      rw [hl, anchor, dif_pos h]; exact ahl ⟨v,h⟩
    · have ht := Bool.eq_true_of_not_eq_false h
      have hr' : anchor P r (.inl (P.col v)) = .inr (.inl ()) := by rw [ht]; rfl
      rw [hr', anchor, dif_neg h]; exact bhr ⟨v,ht⟩
  have left (e : P.E) : nodes (.inr (P.l e)) = a (.inr (li P e)) := by
    change both (anchor P r (.inr (P.l e))) = _
    rw [anchor, dif_pos (P.cl e)]; rfl
  have right (e : P.E) : nodes (.inr (P.r e)) = b (.inr (.inl (ri P e))) := by
    change both (anchor P r (.inr (P.r e))) = _
    rw [anchor, dif_neg (by simp [P.cr])]; rfl
  let B := univ.image both
  have hB : B.card = Fintype.card (Ends P r) := by rw [card_image_of_injective _ both.injective, card_univ]
  have hmem (s : Ends P r) : both s ∈ B := mem_image_of_mem _ (mem_univ _)
  let good (e : P.E) (u : List V) := Chain G (a (.inr (li P e))) u (b (fanpos (ri P) r e (Fin.last r)))
  have make (e : P.E) (Z : Finset V) (hZ : Z.card ≤ B.card + Fintype.card P.E * (q*j-1)) :
      ∃ u : List V, u.length = q*j-1 ∧ good e u ∧ u.Nodup ∧ ∀ t ∈ u, t ∉ Z := by
    obtain ⟨u,hlen,hc,hn,hu⟩ := route_links hj hp hL hX hY hr q hq _ _ (ahx (li P e)) (bhy e) Z (by omega)
    exact ⟨u,by omega,hc,hn,hu⟩
  obtain ⟨u,hu,hdis⟩ := pack B (q*j-1) good make
  let t (e : P.E) := (List.ofFn fun z : Fin r ↦ both (tag P e z)).reverse
  have ht {e : P.E} {x : V} : x ∈ t e ↔ ∃ z : Fin r, both (tag P e z) = x := by
    simp only [t, List.mem_reverse, List.mem_ofFn]
  have htn (e : P.E) : (t e).Nodup := by
    apply List.nodup_reverse.mpr (List.nodup_ofFn.mpr _)
    intro z w h
    simpa [tag] using both.injective h
  have utt (e f : P.E) : (u e).Disjoint (t f) := by
    apply List.disjoint_left.mpr
    intro x hx ht'
    obtain ⟨z,rfl⟩ := ht.mp ht'
    exact (hu e).2.2.2 _ hx (hmem _)
  have ttd (e f : P.E) (hef : e ≠ f) : (t e).Disjoint (t f) := by
    apply List.disjoint_left.mpr
    intro x hx hf
    obtain ⟨z,rfl⟩ := ht.mp hx
    obtain ⟨w,heq⟩ := ht.mp hf
    have he := both.injective heq
    simp only [tag, Sum.inr.injEq, Prod.mk.injEq] at he
    exact hef he.1.symm
  refine assemble nodes hooks (fun e ↦ u e ++ t e) ?_ ?_ ?_ ?_ ?_
  · intro e
    simp only [List.length_append, (hu e).1,t,List.length_reverse,List.length_ofFn]
    have := Nat.mul_pos (by omega : 0 < q) hj
    omega
  · intro e; exact (hu e).2.2.1.append (htn e) (utt e e)
  · intro e s hs
    rcases List.mem_append.mp hs with h | h
    · exact (hu e).2.2.2 _ h (hmem (anchors P r s))
    · obtain ⟨z,hz⟩ := ht.mp h
      exact tag_ne e z s (both.injective hz)
  · intro e f hef
    exact List.disjoint_append_left.mpr ⟨List.disjoint_append_right.mpr ⟨hdis e f hef,utt e f⟩,
      List.disjoint_append_right.mpr ⟨(utt f e).symm,ttd e f hef⟩⟩
  · intro e
    rw [left, right]
    exact splice (ri P) r b e (bhe e) (hu e).2.1

private def starIn (I : Type) : (Unit ⊕ I) ↪ FanV I I 0 :=
  (Function.Embedding.refl Unit).sumMap Embedding.inl

end RoutingProof

open RoutingProof in
/-- Route each old edge as `q` alternating robust `j`-links followed by a
reversed private tail of length `r`, where `k+1 = q*j+r`. -/
theorem routingOfEndFan : EndFanStatement → RoutingStatement := by
  classical
  intro fans P k j hj hjk
  let q := (k+1)/j
  let r := (k+1)%j
  have jpos : 0 < j := by omega
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le jpos).mpr (by simpa using hjk)
  have hr : r+1 ≤ j := Nat.mod_lt _ jpos
  have hm : q*j + r = k+1 := by rw [Nat.mul_comm q j]; exact Nat.div_add_mod _ _
  obtain ⟨Nl,fl⟩ := fans (Side P false) (Side P false) id 0 j (by omega)
  obtain ⟨Nr,fr⟩ := fans (Side P true) P.E (ri P) r j hr
  let C := Fintype.card (Ends P r) + Fintype.card P.E * (q*j-1) + q*j
  let p := 2*(C+2)+1
  have hCp : 2*(C+2) < p := Nat.lt_succ_self _
  have hEnds : Fintype.card (Ends P r) ≤ C := by dsimp only [C]; omega
  have hLeft : Fintype.card (LeftV P) ≤ Fintype.card (Ends P r) :=
    Fintype.card_le_of_embedding (Embedding.inl : LeftV P ↪ Ends P r)
  have hSide : Fintype.card (Side P false) ≤ Fintype.card (LeftV P) :=
    Fintype.card_le_of_embedding (Embedding.inr : Side P false ↪ LeftV P)
  have hp : 0 < p := by omega
  refine ⟨p,hp, fun A ↦ ?_⟩
  let L := p + 2*(Nl+Nr)*A + 1
  have hpL : p ≤ L := by dsimp only [L]; omega
  have hL : 0 < L := hp.trans_le hpL
  have hadd : 2*(Nl+Nr)*A = 2*Nl*A + 2*Nr*A := by ring
  have hNl : 2*Nl*A < L := by dsimp only [L]; omega
  have hNr : 2*Nr*A < L := by dsimp only [L]; omega
  refine ⟨L,hL, ?_⟩
  intro V _ G _ D v X Y hD hv hX hY hden hrob
  obtain ⟨x,hx⟩ := card_pos.mp (hp.trans_le hX)
  -- Even `q` starts in the far pool; odd `q` starts at neighbors of `v`.
  have left : ∃ a : LeftV P ↪ V, (∀ i : Side P false, G.Adj (a (.inl ())) (a (.inr i))) ∧
      ∀ i : Side P false, a (.inr i) ∈ pool X Y q := by
    by_cases even : q % 2 = 0
    · obtain ⟨S,hS,hcnt⟩ := seed_paths (U := ∅) (by simp) (by simp)
          (by simpa using hp.trans_le hY) hden hNl (hrob x hx)
      obtain ⟨g,_,hg,_,hy⟩ := fl G D x Y ∅ S hD hS hcnt
      refine ⟨(starIn _).trans g,hg,fun i ↦ ?_⟩
      rw [pool, if_pos even]; exact hy i
    · obtain ⟨a,ha,hi⟩ := neighbor_star (I := Side P false) (by omega) hv
      exact ⟨a,ha,fun i ↦ by simpa only [pool,if_neg even] using hi i⟩
  obtain ⟨a,ha,hi⟩ := left
  -- The second seed and all the paths used to obtain its fan are fresh.
  let U := insert x (univ.image a)
  have hU : U.card ≤ Fintype.card (LeftV P) + 1 := calc
    _ ≤ (univ.image a).card + 1 := card_insert_le _ _
    _ = _ := by rw [card_image_of_injective _ a.injective, card_univ]
  obtain ⟨x',hx',hxU⟩ := exists_mem_notMem_of_card_lt_card (s := U) (t := X) (by omega)
  obtain ⟨S,hS,hcnt⟩ := seed_paths hxU (by omega) (by omega) hden hNr (hrob x' hx')
  obtain ⟨b,hb,hbr,hbe,hby⟩ := fr G D x' Y U S hD hS hcnt
  have sep (i : LeftV P) (w : RightV P r) : a i ≠ b w := fun h ↦
    hb w (h ▸ mem_insert_of_mem (mem_image_of_mem a (mem_univ i)))
  exact wire jpos hq hm (show C < p by omega) hpL hL hX hY hrob a b sep ha hi hbr hbe hby

end
end E571

import Submission.Interfaces

/-! Extracting a broom from a dense family of simple paths with a fixed start. -/

open Finset SimpleGraph

namespace Erdos571.Work

variable {W : Type} {G : SimpleGraph W}

/-- A family with prescribed start, terminal set, and vertex-wise constraints. -/
private def BroomFamily (G : SimpleGraph W) (u : W) (Y : Finset W) (ok : W → Prop)
    {j : ℕ} (S : Finset (Word W j)) : Prop :=
  ∀ p ∈ S, Route G p ∧ firstV p = u ∧ lastV p ∈ Y ∧ ∀ i, ok (p i)

/-- Fix the position and value of a hit. We exclude hits only at positive
positions, so the same estimate applies when selecting arms at a shared root. -/
private theorem broom_clean (hc : PathCountsLaw) [Fintype W] [DecidableRel G.Adj]
    {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {u : W} {j : ℕ} {S : Finset (Word W j)}
    (hS : ∀ p ∈ S, Route G p ∧ firstV p = u) (X : Finset W) {K N : ℕ}
    (hX : X.card ≤ K) (hn : (j*K + N)*D^(j-1) < S.card) :
    ∃ A ⊆ S, N*D^(j-1) < A.card ∧ ∀ p ∈ A, ∀ i : Fin j, p i.succ ∉ X := by
  classical
  let sites := (univ : Finset (Fin j)) ×ˢ X
  let hit (iv : Fin j × W) := routesWith G j (fun p => firstV p = u ∧ p iv.1.succ = iv.2)
  let bad := sites.biUnion hit
  have hhit (iv : Fin j × W) : (hit iv).card ≤ D^(j-1) :=
    (((hc W G).2 D hD).2 j iv.1.succ (Nat.succ_pos _) u iv.2)
  have hbad : bad.card ≤ j*K*D^(j-1) := calc
    bad.card ≤ sites.card * D^(j-1) := card_biUnion_le_card_mul _ _ _ fun iv _ => hhit iv
    _ = (j*X.card)*D^(j-1) := by simp [sites]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX)
  have hrem : S.card ≤ (S \ bad).card + j*K*D^(j-1) :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hbad _)
  rw [Nat.add_mul] at hn
  refine ⟨S \ bad, sdiff_subset, by omega, ?_⟩
  intro p hp i hi
  obtain ⟨hpS, hnb⟩ := mem_sdiff.mp hp
  apply hnb
  refine mem_biUnion.mpr ⟨(i, p i.succ), mem_product.mpr ⟨mem_univ _, hi⟩, ?_⟩
  exact (mem_routesWith ..).mpr ⟨(hS p hpS).1, (hS p hpS).2, rfl⟩

private theorem broom_slice_route {j : ℕ} {p : Word W j} (hr : Route G p)
    {a k : ℕ} (ha : a+k ≤ j) : Route G (slice p a k ha) := by
  constructor
  · intro i i' h
    have e := congrArg Fin.val (hr.1 h)
    change a + i.val = a + i'.val at e
    exact Fin.ext (by omega)
  · intro i
    exact hr.2 ⟨a+i.val, by omega⟩

/-- The two contiguous pieces, overlapping at their common end, recover the word. -/
private theorem broom_join_ext {j a k : ℕ} (ha : a+k = j) {p q : Word W j}
    (hp : slice p 0 a (by omega) = slice q 0 a (by omega))
    (hs : slice p a k (by omega) = slice q a k (by omega)) : p = q := by
  funext i
  by_cases hi : i.val ≤ a
  · let t : Fin (a+1) := ⟨i.val, by omega⟩
    calc
      p i = slice p 0 a (by omega) t := congrArg p (Fin.ext (Nat.zero_add _).symm)
      _ = slice q 0 a (by omega) t := congrFun hp t
      _ = q i := congrArg q (Fin.ext (Nat.zero_add _))
  · let t : Fin (k+1) := ⟨i.val-a, by omega⟩
    have ht : a+t.val = i.val := by dsimp [t]; omega
    calc
      p i = slice p a k (by omega) t := congrArg p (Fin.ext ht.symm)
      _ = slice q a k (by omega) t := congrFun hs t
      _ = q i := congrArg q (Fin.ext ht)

/-- Among at most `D^(j-(s+1))` prefixes from `u`, some prefix has many
continuations. In one prefix fiber these give *distinct* suffixes. -/
private theorem broom_suffixes (hc : PathCountsLaw) [Fintype W] [DecidableRel G.Adj]
    {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {j s N : ℕ} (hs : s+1 ≤ j)
    {u : W} {Y : Finset W} {ok : W → Prop} {S : Finset (Word W j)}
    (hS : BroomFamily G u Y ok S) (hn : N*D^(j-1) < S.card) :
    ∃ (b : W) (T : Finset (Word W (s+1))), N*D^s < T.card ∧ BroomFamily G b Y ok T := by
  classical
  let a := j - (s+1)
  have ha : a+(s+1) = j := by dsimp [a]; omega
  let pre (p : Word W j) := slice p 0 a (by omega)
  let suf (p : Word W j) := slice p a (s+1) (by omega)
  let P := routesWith G a (fun q => slice q 0 0 (by omega) = fun _ => u)
  have hP : P.card ≤ D^a := by
    simpa only [Nat.sub_zero] using (((hc W G).2 D hD).1 a 0 0 (by omega) (fun _ => u))
  have hpre (p : Word W j) (hp : p ∈ S) : pre p ∈ P := by
    refine (mem_routesWith ..).mpr ⟨broom_slice_route (hS p hp).1 _, ?_⟩
    funext i
    have he : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst i
    exact (hS p hp).2.1
  have hcount : P.card*(N*D^s) < S.card := calc
    _ ≤ D^a*(N*D^s) := Nat.mul_le_mul_right _ hP
    _ = N*(D^a*D^s) := by ac_rfl
    _ = N*D^(j-1) := by rw [← pow_add, show a+s = j-1 by omega]
    _ < _ := hn
  obtain ⟨q, _, hq⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hpre hcount
  let A := S.filter fun p => pre p = q
  have hinj : Set.InjOn suf A := by
    intro p hp p' hp' he
    exact broom_join_ext ha ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) he
  refine ⟨lastV q, A.image suf, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]; exact hq
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    obtain ⟨hpS, hpq⟩ := mem_filter.mp hp
    obtain ⟨hr, _, hY, hok⟩ := hS p hpS
    refine ⟨broom_slice_route hr _, ?_, ?_, fun i => hok ⟨a + i.val, by omega⟩⟩
    · calc
        firstV (suf p) = lastV (pre p) := congrArg p (Fin.ext (by simp))
        _ = lastV q := congrArg lastV hpq
    · have he : lastV (suf p) = lastV p := congrArg p (Fin.ext ha)
      exact he.symm ▸ hY

/-- In a rich family of positive-arm suffixes there is a first neighbor with
many distinct tails. All vertices of these tails avoid the old center and `X`. -/
private theorem broom_child_fiber [Fintype W] [DecidableRel G.Adj]
    {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {s N : ℕ} (hs : 0 < s)
    {b : W} {Y X : Finset W} {ok : W → Prop} {T : Finset (Word W (s+1))}
    (hT : BroomFamily G b Y ok T) (hX : ∀ p ∈ T, ∀ i : Fin (s+1), p i.succ ∉ X)
    (hn : N*D^s < T.card) :
    ∃ (c : W) (R : Finset (Word W s)), G.Adj b c ∧ N*D^(s-1) < R.card ∧
      BroomFamily G c Y (fun w => ok w ∧ w ∉ X ∧ w ≠ b) R := by
  classical
  let tail (p : Word W (s+1)) : Word W s := Fin.tail p
  let next (p : Word W (s+1)) := firstV (tail p)
  have hmap (p) (hp : p ∈ T) : next p ∈ G.neighborFinset b := by
    obtain ⟨hr, hf, _⟩ := hT p hp
    apply (G.mem_neighborFinset ..).mpr
    rw [← hf]
    exact hr.2 0
  have hcount : (G.neighborFinset b).card * (N*D^(s-1)) < T.card := calc
    _ ≤ D*(N*D^(s-1)) := Nat.mul_le_mul_right _ (hD b)
    _ = N*(D*D^(s-1)) := by ac_rfl
    _ = N*D^s := by rw [← pow_succ', show s-1+1 = s by omega]
    _ < _ := hn
  obtain ⟨c, hc, hmany⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hcount
  let A := T.filter fun p => next p = c
  have hinj : Set.InjOn tail A := by
    intro p hp q hq e
    funext i
    exact Fin.cases (((hT p (mem_filter.mp hp).1).2.1).trans ((hT q (mem_filter.mp hq).1).2.1).symm)
      (fun k => congrFun e k) i
  refine ⟨c, A.image tail, (G.mem_neighborFinset ..).mp hc, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]; exact hmany
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    obtain ⟨hpT, hpc⟩ := mem_filter.mp hp
    obtain ⟨hr, hf, hl, hok⟩ := hT p hpT
    refine ⟨⟨hr.1.comp (Fin.succ_injective _), fun i => hr.2 i.succ⟩, hpc, hl, ?_⟩
    intro i
    refine ⟨hok i.succ, hX p hpT i, ?_⟩
    intro he
    exact Fin.succ_ne_zero i (hr.1 (he.trans hf.symm))

/-- Pack `h` copies of a finite shape. To choose the next copy it suffices to
avoid the image of the preceding copies, of size at most `h * card A`. -/
private theorem broom_pack {A : Type} [Fintype A] (h : ℕ) (P : (A → W) → Prop)
    (fresh : ∀ X : Finset W, X.card ≤ h * Fintype.card A →
      ∃ g : A → W, Function.Injective g ∧ P g ∧ ∀ a, g a ∉ X) :
    ∃ f : Fin h × A → W, Function.Injective f ∧ ∀ i, P (fun a => f (i,a)) := by
  classical
  suffices H : ∀ k ≤ h, ∃ f : Fin k × A → W, Function.Injective f ∧
      ∀ i, P (fun a => f (i,a)) from H h le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun z => Fin.elim0 z.1, fun {z} => Fin.elim0 z.1, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨f, hf, hPf⟩ := ih (by omega)
    let X := univ.image f
    have hX : X.card ≤ h * Fintype.card A := calc
      X.card ≤ (univ : Finset (Fin k × A)).card := card_image_le
      _ = k * Fintype.card A := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg, hPg, hnew⟩ := fresh X hX
    have hsep (a : A) (z : Fin k × A) : g a ≠ f z := by
      intro e; apply hnew a; rw [e]; exact mem_image_of_mem f (mem_univ z)
    let f' (z : Fin (k+1) × A) : W := Fin.cases (g z.2) (fun i => f (i,z.2)) z.1
    refine ⟨f', ?_, ?_⟩
    · rintro ⟨i,a⟩ ⟨j,a'⟩
      cases i using Fin.cases <;> cases j using Fin.cases
      · intro he; exact Prod.ext rfl (hg he)
      · intro he; exact (hsep _ _ he).elim
      · intro he; exact (hsep _ _ he.symm).elim
      · intro he
        exact congrArg (fun z : Fin k × A => (z.1.succ,z.2)) (hf he)
    · intro i; cases i using Fin.cases with
      | zero => exact hPg
      | succ i => exact hPf i

/-- Pack arms by their vertices *after* the common start. Each copy carries
its original route as witness of the edge and terminal conditions. -/
private theorem broom_arms (hc : PathCountsLaw) [Fintype W] [DecidableRel G.Adj]
    {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {h s : ℕ} {c : W} {R : Finset (Word W s)}
    (hR : ∀ p ∈ R, Route G p ∧ firstV p = c) (hn : (s*(h*s))*D^(s-1) < R.card) :
    ∃ a : Fin h × Fin s → W, Function.Injective a ∧
      ∀ l, ∃ p ∈ R, ∀ t, a (l,t) = p t.succ := by
  apply broom_pack h (fun g : Fin s → W => ∃ p ∈ R, ∀ t, g t = p t.succ)
  intro X hX
  obtain ⟨T,hsub,hmany,hfresh⟩ := broom_clean hc hD hR X (K := h*s) (N := 0)
    (by simpa using hX) (by simpa using hn)
  obtain ⟨p,hp⟩ := card_pos.mp (by simpa using hmany : 0 < T.card)
  exact ⟨fun t => p t.succ, (hR p (hsub hp)).1.1.comp (Fin.succ_injective _),
    ⟨p,hsub hp,fun _ => rfl⟩, hfresh p hp⟩

/-- The vertices used by one child and all its arms, excluding the broom center. -/
private abbrev BranchV (h s : ℕ) := Unit ⊕ (Fin h × Fin s)

private def branchPath {h s : ℕ} (f : BranchV h s → W) (l : Fin h) : Word W s :=
  Fin.cases (f (.inl ())) (fun t => f (.inr (l,t)))

private structure ValidBranch (G : SimpleGraph W) (b : W) (Y : Finset W) (ok : W → Prop)
    {h s : ℕ} (f : BranchV h s → W) : Prop where
  vertices : ∀ x, ok (f x) ∧ f x ≠ b
  attach : G.Adj b (f (.inl ()))
  arms : ∀ l, Route G (branchPath f l) ∧ lastV (branchPath f l) ∈ Y

/-- From suffixes already avoiding `X` off the center, take one neighbor and,
for positive arm length, enough tails at that neighbor to pack all its arms. -/
private theorem broom_fresh_branch (hc : PathCountsLaw) [Fintype W] [DecidableRel G.Adj]
    {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {h s : ℕ} {b : W} {Y X : Finset W} {ok : W → Prop}
    {T : Finset (Word W (s+1))} (hT : BroomFamily G b Y ok T)
    (hX : ∀ p ∈ T, ∀ i : Fin (s+1), p i.succ ∉ X) (hn : (s*(h*s))*D^s < T.card) :
    ∃ f : BranchV h s → W, Function.Injective f ∧ ValidBranch G b Y ok f ∧ ∀ x, f x ∉ X := by
  by_cases hs : s = 0
  · subst s
    obtain ⟨p, hp⟩ := card_pos.mp (by simpa using hn : 0 < T.card)
    obtain ⟨hr, hf, hl, hok⟩ := hT p hp
    let c := lastV p
    have hcb : c ≠ b := fun he => Fin.succ_ne_zero (0 : Fin 1) (hr.1 (he.trans hf.symm))
    let f (_ : BranchV h 0) := c
    refine ⟨f, ?_, ⟨fun _ => ⟨hok (Fin.last 1), hcb⟩, ?_, ?_⟩, fun _ => hX p hp 0⟩
    · rintro (x | ⟨_,t⟩) (y | ⟨_,t'⟩) _
      · exact congrArg Sum.inl (Subsingleton.elim x y)
      · exact t'.elim0
      · exact t.elim0
      · exact t.elim0
    · rw [← hf]; exact hr.2 0
    · intro l
      exact ⟨⟨fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _, fun t => t.elim0⟩, hl⟩
  · obtain ⟨c,R,hbc,hcard,hR⟩ := broom_child_fiber hD (Nat.pos_of_ne_zero hs) hT hX hn
    obtain ⟨q,hq⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hcard)
    have hcok : ok c ∧ c ∉ X ∧ c ≠ b := by
      rw [← (hR q hq).2.1]; exact (hR q hq).2.2.2 0
    obtain ⟨a,ha,hw⟩ := broom_arms hc hD (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩) hcard
    have hav (z : Fin h × Fin s) : (ok (a z) ∧ a z ∉ X ∧ a z ≠ b) ∧ a z ≠ c := by
      rcases z with ⟨l,t⟩
      obtain ⟨p,hp,he⟩ := hw l
      rw [he t]
      obtain ⟨hr, hf, _, hok⟩ := hR p hp
      exact ⟨hok t.succ, fun e => Fin.succ_ne_zero t (hr.1 (e.trans hf.symm))⟩
    let f : BranchV h s → W := Sum.elim (fun _ => c) a
    refine ⟨f, (Function.injective_of_subsingleton _).sumElim ha (fun _ z => (hav z).2.symm),
      ⟨?_, hbc, ?_⟩, ?_⟩
    · rintro (_ | z)
      · exact ⟨hcok.1,hcok.2.2⟩
      · exact ⟨(hav z).1.1,(hav z).1.2.2⟩
    · intro l
      obtain ⟨p,hp,he⟩ := hw l
      have heq : branchPath f l = p := by
        funext i
        exact Fin.cases (hR p hp).2.1.symm (fun t => he t) i
      rw [heq]
      exact ⟨(hR p hp).1, (hR p hp).2.2.1⟩
    · rintro (_ | z)
      · exact hcok.2.1
      · exact (hav z).1.2.1

/-- Reindex the disjoint branch copies by the vertex type in `PathCore`. -/
private theorem broom_assemble {h s : ℕ} {b : W} {Y Z : Finset W} (hb : b ∉ Z)
    {F : Fin h × BranchV h s → W} (hinj : Function.Injective F)
    (H : ∀ i, ValidBranch G b Y (fun w => w ∉ Z) (fun x => F (i,x))) :
    Nonempty (Broom (G:=G) h s Y Z) := by
  let place : Fin h ⊕ (Fin h × Fin h × Fin s) → Fin h × BranchV h s :=
    Sum.elim (fun i => (i, .inl ())) (fun z => (z.1, .inr z.2))
  have hp : Function.Injective place := by
    apply Function.Injective.sumElim
    · intro i i' e; exact congrArg Prod.fst e
    · intro z z' e
      have e₂ : (Sum.inr z.2 : BranchV h s) = .inr z'.2 := (Prod.mk.inj e).2
      exact Prod.ext (Prod.mk.inj e).1 (Sum.inr.inj e₂)
    · intro i z e
      have e₂ : (Sum.inl () : BranchV h s) = .inr z.2 := (Prod.mk.inj e).2
      cases e₂
  let f : BroomV h s ↪ W := ⟨Sum.elim (fun _ => b) (F ∘ place),
    (Function.injective_of_subsingleton _).sumElim (hinj.comp hp)
      (fun _ x => ((H (place x).1).vertices (place x).2).2.symm)⟩
  have hpath (i l : Fin h) (t : Fin (s+1)) :
      f (armPt i l t) = branchPath (fun x => F (i,x)) l t := by
    cases t using Fin.cases <;> rfl
  refine ⟨⟨f, ?_, ?_, ?_, ?_⟩⟩
  · rintro (_ | x)
    · exact hb
    · exact ((H (place x).1).vertices (place x).2).1
  · intro i; exact (H i).attach
  · intro i l t; rw [hpath, hpath]; exact ((H i).arms l).1.2 t
  · intro i l; rw [hpath]; exact ((H i).arms l).2

/-- Dense paths from a fixed start contain a broom avoiding the prescribed
set, with all arm terminals in `Y` (the children themselves when `s = 0`). -/
theorem broom (hc : PathCountsLaw) : BroomLaw := by
  intro j h s M hs _
  let K := h*(1+h*s)  -- maximum number of vertices in the selected branches
  let N := (s+1)*K + s*(h*s)
  refine ⟨j*M + N, ?_⟩
  intro W _ G _ D u Y Z S hD hu hZ hS hn
  obtain ⟨A,hAS,hcard,havoid⟩ := broom_clean hc hD
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩) Z hZ hn
  have hA : BroomFamily G u Y (fun w => w ∉ Z) A := by
    intro p hp
    obtain ⟨hr,hf,hl⟩ := hS p (hAS hp)
    have h0 : p 0 ∉ Z := by change firstV p ∉ Z; rw [hf]; exact hu
    exact ⟨hr,hf,hl,Fin.cases h0 (havoid p hp)⟩
  obtain ⟨b,T,hmany,hT⟩ := broom_suffixes hc hD hs hA hcard
  obtain ⟨q,hq⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hmany)
  have hb : b ∉ Z := by rw [← (hT q hq).2.1]; exact (hT q hq).2.2.2 0
  have fresh (X : Finset W) (hX : X.card ≤ h * Fintype.card (BranchV h s)) :
      ∃ f : BranchV h s → W, Function.Injective f ∧ ValidBranch G b Y (fun w => w ∉ Z) f ∧
        ∀ x, f x ∉ X := by
    have hK : X.card ≤ K := by simpa [K,BranchV] using hX
    have hn' : ((s+1)*K + s*(h*s))*D^(s+1-1) < T.card := by simpa [N] using hmany
    obtain ⟨T',hsub,hnum,hsafe⟩ := broom_clean hc hD
      (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) X hK hn'
    exact broom_fresh_branch hc hD (fun p hp => hT p (hsub hp)) hsafe (by simpa using hnum)
  obtain ⟨F,hinj,H⟩ := broom_pack h _ fresh
  exact broom_assemble hb hinj H

end Erdos571.Work

import Submission.Interfaces

/-! Counting and packing capped path records for the light link. -/

namespace E571.LightLink
open Finset Function SimpleGraph
noncomputable section

abbrev Record (V : Type) (k : ℕ) := Word V (k+3)
abbrev Idx (k : ℕ) := Fin (k+4)

def leftIdx (k : ℕ) : Idx k := ⟨1, by omega⟩
def rightIdx (k : ℕ) : Idx k := ⟨k+2, by omega⟩
def innerIdx {k : ℕ} (j : Fin k) : Idx k := ⟨j.val+2, by have := j.isLt; omega⟩
def terminals {V : Type} {k : ℕ} (p : Record V k) : V × V := (p (leftIdx k), p (rightIdx k))

/-- A simultaneous packing: terminal vertices may be reused in their own role;
interior vertices in any given role belong to only one row. Distinct roles
are already separated by `color`. -/
structure Packed {V : Type} (G : SimpleGraph V) (k : ℕ) where
  rows : Finset (Record V k)
  hooks : V × V
  color : V → Idx k
  path : ∀ p ∈ rows, IsPath G p
  ends : ∀ p ∈ rows, endpoints p = hooks
  role : ∀ p ∈ rows, ∀ i, color (p i) = i
  pair_unique : ∀ p ∈ rows, ∀ q ∈ rows, terminals p = terminals q → p = q
  pin_unique : ∀ p ∈ rows, ∀ q ∈ rows, ∀ i, p (innerIdx i) = q (innerIdx i) → p = q

private lemma largest_fiber {α β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (S : Finset α) (f : α → β) : ∃ b, S.card ≤ Fintype.card β * (S.filter (f · = b)).card := by
  classical
  obtain ⟨b, _, hb⟩ := univ.exists_max_image (fun b : β ↦ (S.filter (f · = b)).card) univ_nonempty
  refine ⟨b, ?_⟩
  calc
    S.card = ∑ a : β, (S.filter (f · = a)).card := card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
    _ ≤ ∑ _ : β, (S.filter (f · = b)).card := sum_le_sum hb
    _ = _ := by simp

/-- Overwriting the colors on an injective row costs at most `|I|^|I|`:
the overwritten coloring and the previous colors of these positions recover
the original coloring. Sum this inequality over the rows. -/
private lemma separate_roles {I V : Type} [Fintype I] [Nonempty I] [Fintype V]
    (S : Finset (I → V)) (hinj : ∀ p ∈ S, Injective p) :
    ∃ (c : V → I) (T : Finset (I → V)), T ⊆ S ∧ (∀ p ∈ T, ∀ i, c (p i) = i) ∧
      S.card ≤ Fintype.card I ^ Fintype.card I * T.card := by
  classical
  let D := Fintype.card I ^ Fintype.card I
  let good (c : V → I) (p : I → V) := ∀ i, c (p i) = i
  let keep (c : V → I) := S.filter (good c)
  have localBound (p : I → V) (hp : p ∈ S) : Fintype.card (V → I) ≤
      (univ.filter (fun c ↦ good c p)).card * D := by
    have h := card_le_card_of_injOn (s := (univ : Finset (V → I)))
      (t := (univ.filter (fun c ↦ good c p)) ×ˢ (univ : Finset (I → I)))
      (fun c ↦ (extend p id c, c ∘ p)) (by
        intro c _
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hinj p hp).extend_apply id c⟩, mem_univ _⟩)
      (by
        intro c _ d _ hcd
        funext v
        by_cases h : ∃ i, p i = v
        · obtain ⟨i, rfl⟩ := h
          exact congrFun (congrArg Prod.snd hcd) i
        · simpa only [extend_apply' _ _ _ h] using congrFun (congrArg Prod.fst hcd) v)
    simpa only [card_product, card_univ, D, Fintype.card_fun] using h
  obtain ⟨c, _, hc⟩ := univ.exists_max_image (fun c ↦ (keep c).card) univ_nonempty
  refine ⟨c, keep c, filter_subset .., fun p hp ↦ (mem_filter.mp hp).2, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card (V → I)) _ Fintype.card_pos
  calc
    Fintype.card (V → I) * S.card = ∑ _ ∈ S, Fintype.card (V → I) := by simp [mul_comm]
    _ ≤ ∑ p ∈ S, (univ.filter (fun c ↦ good c p)).card * D := sum_le_sum localBound
    _ = (∑ a : V → I, (keep a).card) * D := by
      rw [← sum_mul]
      congr 1
      simp only [keep, card_filter]
      rw [sum_comm]
    _ ≤ (∑ _ : V → I, (keep c).card) * D := Nat.mul_le_mul_right _ (sum_le_sum hc)
    _ = _ := by simp [D, mul_left_comm, mul_comm]

/-- Greedy packing for a symmetric conflict relation with bounded closed neighborhoods. -/
private lemma greedy {α : Type} (r : α → α → Prop) [DecidableRel r]
    (hr : ∀ x, r x x) (hs : ∀ {x y}, r x y → r y x) (B : ℕ) (S : Finset α)
    (hb : ∀ x ∈ S, (S.filter (r x)).card ≤ B) :
    ∃ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, r x y → x = y) ∧ S.card ≤ B * T.card := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨x, hx⟩ := hn
    let U := S.filter fun y ↦ ¬r x y
    have hU : U ⊆ S := filter_subset ..
    have hxU : x ∉ U := fun h ↦ (mem_filter.mp h).2 (hr x)
    have hlt : U.card < S.card := card_lt_card ((ssubset_iff_of_subset hU).mpr ⟨x,hx,hxU⟩)
    obtain ⟨T, hT, hi, hc⟩ := greedy r hr hs B U fun y hy ↦
      (card_le_card (filter_subset_filter (r y) hU)).trans (hb y (hU hy))
    refine ⟨insert x T, insert_subset hx (hT.trans hU), ?_, ?_⟩
    · intro y hy z hz hyz
      rcases mem_insert.mp hy with he | hyT
      · subst y
        rcases mem_insert.mp hz with he | hzT
        · exact he.symm
        · exact ((mem_filter.mp (hT hzT)).2 hyz).elim
      · rcases mem_insert.mp hz with he | hzT
        · subst z
          exact ((mem_filter.mp (hT hyT)).2 (hs hyz)).elim
        · exact hi _ hyT _ hzT hyz
    · rw [card_insert_of_notMem (fun h ↦ hxU (hT h)), Nat.mul_succ]
      have hsum : (S.filter (r x)).card + U.card = S.card := card_filter_add_card_filter_not _
      have := hb x hx
      omega
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    simp [not_nonempty_iff_eq_empty.mp hn]
termination_by S.card

private lemma agree_on_segment {V : Type} {j a l : ℕ} {h : a+l ≤ j} {p q : Word V j}
    (he : segment p a l h = segment q a l h) (i : Fin (j+1)) (ha : a ≤ i.val) (hb : i.val ≤ a+l) :
    p i = q i := by
  let u : Fin (l+1) := ⟨i.val-a, by omega⟩
  let v : Fin (j+1) := ⟨a+u.val, by have := u.isLt; omega⟩
  have hv : v = i := Fin.ext (by dsimp [v,u]; omega)
  exact hv ▸ (show p v = q v from congrFun he u)

section Windows
variable {V : Type} {k M : ℕ} {S T : Finset (Record V k)} {xy : V × V}

open Classical in
/-- With the two hooks fixed, the middle window determines the whole row. -/
private lemma terminal_bound (ht : T ⊆ S) (hc : WindowCap S (k+1) M)
    (he : ∀ p ∈ T, endpoints p = xy) (ab : V × V) :
    (T.filter (fun q ↦ terminals q = ab)).card ≤ M := by
  classical
  let mid (p : Record V k) := segment p 1 (k+1) (by omega)
  have hm (p : Record V k) : endpoints (mid p) = terminals p := by
    apply Prod.ext <;> apply congrArg p <;> apply Fin.ext <;>
      dsimp [endpoints, terminals, mid, segment, leftIdx, rightIdx]
    all_goals omega
  apply le_trans _ (hc 1 (k+1) (by omega) (by omega) le_rfl ab)
  apply card_le_card_of_injOn mid
  · intro q hq
    obtain ⟨hq, hqt⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_image_of_mem _ (ht hq), (hm q).trans hqt⟩
  · intro p hp q hq hpq
    have hends := (he p (mem_filter.mp hp).1).trans (he q (mem_filter.mp hq).1).symm
    funext i
    by_cases hz : i.val = 0
    · have hi : i = 0 := Fin.ext hz
      exact hi ▸ congrArg Prod.fst hends
    by_cases hl : i.val = k+3
    · have hi : i = Fin.last (k+3) := Fin.ext hl
      exact hi ▸ congrArg Prod.snd hends
    have := i.isLt
    exact agree_on_segment hpq i (by omega) (by omega)

open Classical in
/-- At a pinned interior position both the prefix and suffix are capped;
together they determine the row, regardless of its terminals. -/
private lemma pin_bound (ht : T ⊆ S) (hc : WindowCap S (k+1) M)
    (he : ∀ p ∈ T, endpoints p = xy) (j : Fin k) (z : V) :
    (T.filter (fun q ↦ q (innerIdx j) = z)).card ≤ M*M := by
  classical
  let a := j.val+2
  let b := k+1-j.val
  have hj := j.isLt
  have hab : a+b = k+3 := by dsimp [a,b]; omega
  have ha : 0 < a ∧ a ≤ k+1 := by dsimp [a]; omega
  have hb : 0 < b ∧ b ≤ k+1 := by dsimp [b]; omega
  let pre (p : Record V k) := segment p 0 a (by omega)
  let post (p : Record V k) := segment p a b hab.le
  have hpre (p : Record V k) : endpoints (pre p) = (p 0, p (innerIdx j)) := by
    apply Prod.ext <;> apply congrArg p <;> apply Fin.ext <;>
      dsimp [endpoints, pre, segment, innerIdx, a]
    all_goals omega
  have hpost (p : Record V k) : endpoints (post p) = (p (innerIdx j), p (Fin.last (k+3))) := by
    apply Prod.ext <;> apply congrArg p <;> apply Fin.ext <;>
      dsimp [endpoints, post, segment, innerIdx, a,b]
    all_goals omega
  let U := (S.image pre).filter fun q ↦ endpoints q = (xy.1,z)
  let W := (S.image post).filter fun q ↦ endpoints q = (z,xy.2)
  have hu : U.card ≤ M := hc 0 a (by omega) ha.1 ha.2 _
  have hw : W.card ≤ M := hc a b hab.le hb.1 hb.2 _
  calc
    _ ≤ (U ×ˢ W).card := by
      apply card_le_card_of_injOn (fun q ↦ (pre q, post q))
      · intro q hq
        obtain ⟨hq, hqz⟩ := mem_filter.mp hq
        have hq0 : q 0 = xy.1 := congrArg Prod.fst (he q hq)
        have hql : q (Fin.last (k+3)) = xy.2 := congrArg Prod.snd (he q hq)
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ (ht hq), by rw [hpre, hq0, hqz]⟩,
          mem_filter.mpr ⟨mem_image_of_mem _ (ht hq), by rw [hpost, hqz, hql]⟩⟩
      · intro p _ q _ hpq
        funext i
        have := i.isLt
        by_cases hi : i.val ≤ a
        · exact agree_on_segment (a := 0) (l := a) (h := by omega) (congrArg Prod.fst hpq) i (Nat.zero_le _) (by omega)
        · exact agree_on_segment (a := a) (l := b) (h := hab.le) (congrArg Prod.snd hpq) i (by omega) (by omega)
    _ = _ := card_product U W
    _ ≤ _ := Nat.mul_le_mul hu hw

end Windows

/-- The entire packing loss, after fixing the ordered hooks. -/
def loss (k M : ℕ) := (k+4)^(k+4) * (M + k*(M*M))

/-- Choose ordered hooks, separate roles by coloring, and greedily pack. -/
theorem pack {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {k M : ℕ}
    (S : Finset (Record V k)) (hpath : ∀ p ∈ S, IsPath G p) (hcap : WindowCap S (k+1) M) :
    ∃ W : Packed G k, S.card ≤ Fintype.card V * Fintype.card V * loss k M * W.rows.card := by
  classical
  obtain ⟨xy,hxy⟩ := largest_fiber S endpoints
  let F := S.filter (endpoints · = xy)
  have hf : F ⊆ S := filter_subset ..
  obtain ⟨c,T,ht,hcolor,hsize⟩ := separate_roles F (fun p hp ↦ (hpath p (hf hp)).1)
  have hts := ht.trans hf
  have he p (hp : p ∈ T) : endpoints p = xy := (mem_filter.mp (ht hp)).2
  let bad (p q : Record V k) := terminals q = terminals p ∨ ∃ i : Fin k, q (innerIdx i) = p (innerIdx i)
  let B := M + k*(M*M)
  have bound (p : Record V k) (_ : p ∈ T) : (T.filter (bad p)).card ≤ B := by
    let A := T.filter fun q ↦ terminals q = terminals p
    let U (i : Fin k) := T.filter fun q ↦ q (innerIdx i) = p (innerIdx i)
    have hsub : T.filter (bad p) ⊆ A ∪ univ.biUnion U := by
      intro q hq
      obtain ⟨hq, hbad⟩ := mem_filter.mp hq
      rcases hbad with h | ⟨i,h⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hq,h⟩⟩)
    apply (card_le_card hsub).trans ((card_union_le ..).trans _)
    apply Nat.add_le_add (terminal_bound hts hcap he _)
    apply card_biUnion_le.trans
    simpa using (sum_le_sum (s := univ) (fun i _ ↦ pin_bound hts hcap he i (p (innerIdx i))))
  obtain ⟨R,hr,huniq,hrsize⟩ := greedy bad (fun _ ↦ Or.inl rfl) (by
    rintro _ _ (h|⟨i,h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨i,h.symm⟩) B T bound
  let W : Packed G k := {
    rows := R, hooks := xy, color := c, path := fun p hp ↦ hpath p (hts (hr hp)),
    ends := fun p hp ↦ he p (hr hp), role := fun p hp ↦ hcolor p (hr hp),
    pair_unique := fun p hp q hq h ↦ huniq p hp q hq (.inl h.symm),
    pin_unique := fun p hp q hq i h ↦ huniq p hp q hq (.inr ⟨i,h.symm⟩) }
  refine ⟨W, ?_⟩
  change S.card ≤ _ * R.card
  rw [Fintype.card_prod] at hxy
  have hsize' : F.card ≤ (k+4)^(k+4) * T.card := by simpa using hsize
  calc
    S.card ≤ (Fintype.card V * Fintype.card V) * F.card := hxy
    _ ≤ (Fintype.card V * Fintype.card V) * ((k+4)^(k+4) * (B * R.card)) :=
      Nat.mul_le_mul_left _ (hsize'.trans (Nat.mul_le_mul_left _ hrsize))
    _ = _ := by simp only [loss,B,Nat.mul_assoc]

end
end E571.LightLink

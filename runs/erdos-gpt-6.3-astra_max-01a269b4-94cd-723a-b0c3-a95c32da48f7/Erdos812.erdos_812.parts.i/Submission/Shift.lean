import Submission.Pair

/-!
# An additive two-clique shift

In an extremal graph for `R(h+4)` choose disjoint monochromatic sets of size `h`,
one for each colour. Give each marked vertex three representatives and add two
more cliques of size `h+2`. This gives `6*h+4` additional vertices.
-/

open Combinatorics Finset

namespace Erdos812.Shift

variable {h : ℕ}
abbrev Rep (h : ℕ) := Fin h × Fin 3

/-- Pairs in one marked family assigned the colour opposite to the mark. -/
private def twist (x y : Rep h) : Prop :=
  (x.1 = y.1 ∧ (x.2 = 2 ∨ y.2 = 2)) ∨
  (x.1 < y.1 ∧ x.2 = 0 ∧ y.2 = 1) ∨ (y.1 < x.1 ∧ y.2 = 0 ∧ x.2 = 1)

private lemma twist_comm (x y : Rep h) : twist x y ↔ twist y x := by
  unfold twist
  omega

/-- A representative of a mark selected by a member of the extra clique. -/
private def win (x : Fin (h+2)) (i : Fin h) : Fin 3 :=
  if x.val ≤ i.val then 0 else if x.val = i.val+1 then 2 else 1

variable {A B : Finset (Rep h)}

/-- For a clique of the mark colour there can only be one repeated label,
and then it uses precisely the first two representatives. -/
private lemma repeated (ha : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬twist x y)
    (hlt : #(A.image Prod.fst) < A.card) : ∃ i : Fin h, (i,0) ∈ A ∧ (i,1) ∈ A := by
  obtain ⟨⟨i,x⟩,hx,⟨j,y⟩,hy,hne,he⟩ := exists_ne_map_eq_of_card_image_lt hlt
  have hn := ha _ hx _ hy hne
  change i = j at he
  subst j
  have hd : x ≠ y := fun e => hne (by rw [e])
  simp [twist] at hn
  rcases (show x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨i,hx,hy⟩
  · exact ⟨i,hy,hx⟩

private lemma own_size (ha : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬twist x y) :
    A.card ≤ #(A.image Prod.fst) + 1 := by
  by_contra! hg
  obtain ⟨i,hi,hi'⟩ := repeated ha (by omega)
  have he : #((A.erase (i,0)).image Prod.fst) < #(A.erase (i,0)) := by
    have := card_le_card (image_mono (f := Prod.fst) (erase_subset (i,0) A))
    have := card_erase_add_one hi
    omega
  obtain ⟨j,hj,hj'⟩ := repeated (A := A.erase (i,0))
    (fun x hx y hy => ha x (mem_erase.mp hx).2 y (mem_erase.mp hy).2) he
  have hji : j ≠ i := fun eq => (mem_erase.mp hj).1 (by rw [eq])
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · exact ha (j,0) (mem_erase.mp hj).2 (i,1) hi' (by simp)
      (Or.inr (Or.inl ⟨hlt,rfl,rfl⟩))
  · exact ha (i,0) hi (j,1) (mem_erase.mp hj').2 (by simp)
      (Or.inr (Or.inl ⟨hgt,rfl,rfl⟩))

/-- For the other colour there cannot be a triangle of representatives. -/
private lemma other_size (hb : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → twist x y) : B.card ≤ 2 := by
  by_cases hB : 1 < B.card
  · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hB
    have hsub : B ⊆ {x,y} := by
      intro z hz
      simp only [mem_insert,mem_singleton]
      by_contra! hn
      have hp := hb x hx y hy hxy
      have hq := hb z hz x hx hn.1
      have hr := hb z hz y hy hn.2
      unfold twist at hp hq hr
      simp only [Ne, Prod.ext_iff] at hxy hn
      omega
    exact (card_le_card hsub).trans card_le_two
  · omega

private lemma win_unique {z : Fin (h+2)}
    (hb : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → twist x y)
    (hwin : ∀ x ∈ B, win z x.1 = x.2) : B.card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  by_contra hn
  have ht := hb x hx y hy hn
  have h := hwin x hx
  have h' := hwin y hy
  simp only [Prod.ext_iff] at hn
  unfold twist at ht
  unfold win at h h'
  split_ifs at h h' <;> omega

/-- Distinct labels seen in the mark colour alongside a set `X` of extra
vertices inject into the positions omitted by `X`. -/
private lemma missing {X : Finset (Fin (h+2))} (hx : X.Nonempty)
    (ha : ∀ x ∈ X, ∀ i ∈ A, win x i.1 ≠ i.2) :
    #(A.image Prod.fst) + X.card ≤ h+2 := by
  let l := X.min' hx
  let u := X.max' hx
  let f (i : Fin h) : Fin (h+2) :=
    if i.val < l.val then ⟨i.val,by omega⟩
    else if u.val ≤ i.val+1 then ⟨i.val+2,by omega⟩ else ⟨i.val+1,by omega⟩
  have hf : StrictMono f := by
    intro i j hij
    unfold f
    split_ifs <;> simp only [Fin.mk_lt_mk] <;> omega
  have hmiss : #(A.image Prod.fst) ≤ #(univ \ X) := by
    refine card_le_card_of_injOn f ?_ hf.injective.injOn
    intro i hi
    obtain ⟨a,he,rfl⟩ := mem_image.mp hi
    refine mem_sdiff.mpr ⟨mem_univ _,fun hz => ?_⟩
    have hlow : l.val ≤ (f a.1).val := X.min'_le _ hz
    have hhigh : (f a.1).val ≤ u.val := X.le_max' _ hz
    have h₁ := ha l (X.min'_mem _) a he
    have h₂ := ha u (X.max'_mem _) a he
    have h₃ := ha (f a.1) hz a he
    by_cases h : a.1.val < l.val
    · simp [f,h] at hlow
      omega
    by_cases h' : u.val ≤ a.1.val + 1
    · simp [f,h,h'] at hhigh
      omega
    have hlo : l.val ≤ a.1.val := by omega
    have hup : win u a.1 = 1 := by unfold win; split_ifs <;> omega
    rw [hup] at h₂
    simp [win,hlo] at h₁
    simp [win,f,h,h'] at h₃
    omega
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hmiss
  have hc := card_le_univ X
  rw [Fintype.card_fin] at hc
  omega

/-- Across the two marked cliques only pairs of states 0 and 1 override the old edge.
The two by two override is a checkerboard. -/
private def cell (old : Bool) (j l : Fin 3) : Bool :=
  if j = 2 ∨ l = 2 then old else decide (j ≠ l)

private lemma cell_symm (old : Bool) (j l : Fin 3) : cell old j l = cell old l j := by
  simp [cell, or_comm, ne_comm]

private lemma forced {s t b : Bool} {j k l : Fin 3} (hn : j ≠ k) (hj : j ≠ 2) (hk : k ≠ 2)
    (hs : cell s j l = b) (ht : cell t k l = b) : l = 2 := by
  by_contra he
  cases b <;> simp [cell,hj,hk,he] at hs ht <;> omega

variable {b : Bool} {L : Fin h → Fin h → Bool}

/-- All cross pairs of the chosen representatives receive the desired colour. -/
private def Cross (b : Bool) (L : Fin h → Fin h → Bool) (A B : Finset (Rep h)) :=
  ∀ x ∈ A, ∀ y ∈ B, cell (L x.1 y.1) x.2 y.2 = b

private lemma other_states {y z : Rep h} (_hy : y.2 ≠ 2) (hz : z.2 ≠ 2)
    (ht : twist y z) : y.2 ≠ z.2 := by unfold twist at ht; omega

/-- At most one point need be discarded to project all marked points back into the
original graph. If a member of B can be kept, all its edges to A have the old colour. -/
private lemma count_reps
    (ha : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬twist x y)
    (hb : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → twist x y)
    (hc : Cross b L A B) :
    A.card + B.card ≤ #(A.image Prod.fst) + 1 ∨
    (A.card + B.card ≤ #(A.image Prod.fst) + 2 ∧
      ∃ y ∈ B, ∀ x ∈ A, L x.1 y.1 = b) := by
  have own := own_size ha
  have other := other_size hb
  by_cases h : A.card + B.card ≤ #(A.image Prod.fst) + 1
  · exact Or.inl h
  right
  by_cases hd : #(A.image Prod.fst) < A.card
  · obtain ⟨i,hi,hi'⟩ := repeated ha hd
    have hall : ∀ y ∈ B, y.2 = 2 := fun y hy => forced (j := 0) (k := 1)
      (by decide) (by decide) (by decide) (hc _ hi y hy) (hc _ hi' y hy)
    have ble : B.card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro y hy z hz
      by_contra hne
      have := hb y hy z hz hne
      simp [twist, hall y hy, hall z hz] at this
      exact hne (Prod.ext this ((hall y hy).trans (hall z hz).symm))
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
    refine ⟨by omega, y, hy, ?_⟩
    intro x hx
    simpa [cell, hall y hy] using hc x hx y hy
  · refine ⟨by omega, ?_⟩
    obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp (show 1 < B.card by omega)
    by_cases has : ∃ w ∈ B, w.2 = 2
    · obtain ⟨w,hw,hw'⟩ := has
      exact ⟨w,hw, fun x hx => by simpa [cell,hw'] using hc x hx w hw⟩
    · push Not at has
      have hst := other_states (has y hy) (has z hz) (hb _ hy _ hz hne)
      refine ⟨y,hy, ?_⟩
      intro x hx
      have hx' : x.2 = 2 := forced hst (has y hy) (has z hz)
        ((cell_symm _ _ _).trans (hc x hx y hy)) ((cell_symm _ _ _).trans (hc x hx z hz))
      simpa [cell,hx'] using hc x hx y hy

variable {α : Type} {g : α → α → Bool}

/-- Vertices retained without extra representatives. -/
abbrev Rest (a : Marks g h) := {x : α // ∀ c i, x ≠ a.point c i}

abbrev V (a : Marks g h) := Rest a ⊕ (Bool × Rep h) ⊕ (Bool × Fin (h+2))

private def rep (a : Marks g h) (b : Bool) (x : Rep h) : V a := .inr (.inl (b,x))
private def extra (a : Marks g h) (b : Bool) (x : Fin (h+2)) : V a := .inr (.inr (b,x))

private def extraLink (c : Bool) (x : Fin (h+2)) (d : Bool) (y : Rep h) : Bool :=
  if c = d then if win x y.1 = y.2 then !c else c
  else if y.2 = 2 then !c else c

open Classical in
/-- The larger colouring: the disjoint marks are replaced by triples, twisted in
opposite colours, and each new clique selects one state per matching mark. -/
noncomputable def color (a : Marks g h) : V a → V a → Bool
  | .inl x, .inl y => g x y
  | .inl x, .inr (.inl (b,y)) => g x (a.point b y.1)
  | .inr (.inl (b,y)), .inl x => g (a.point b y.1) x
  | .inl _, .inr (.inr (b,_)) | .inr (.inr (b,_)), .inl _ => !b
  | .inr (.inl (c,x)), .inr (.inl (d,y)) =>
    if c = d then (if twist x y then !c else c)
    else cell (g (a.point c x.1) (a.point d y.1)) x.2 y.2
  | .inr (.inr (c,x)), .inr (.inl (d,y)) | .inr (.inl (d,y)), .inr (.inr (c,x)) =>
    extraLink c x d y
  | .inr (.inr (c,_)), .inr (.inr (d,_)) => c && d

private lemma color_symm (a : Marks g h) (hs : Reversible g) : Reversible (color a) := by
  rintro (x|⟨c,x⟩|⟨c,x⟩) (y|⟨d,y⟩|⟨d,y⟩) <;> simp only [color]
  · exact hs _ _
  · exact hs _ _
  · exact hs _ _
  · by_cases hcd : c = d
    · subst d
      by_cases ht : twist x y
      · simp [ht,(twist_comm x y).mp ht]
      · simp [ht,mt (twist_comm x y).mpr ht]
    · rw [if_neg hcd, if_neg (Ne.symm hcd), hs]
      exact cell_symm _ _ _
  · exact Bool.and_comm _ _

variable {a : Marks g h} {S : Finset (V a)}

private lemma rep_inj (a : Marks g h) (b : Bool) : Function.Injective (rep a b) := by
  intro x y he
  simpa [rep] using he

private lemma own (hc : Clan (color a) b S) {x y : Rep h}
    (hx : rep a b x ∈ S) (hy : rep a b y ∈ S) (hne : x ≠ y) : ¬twist x y := by
  have hp := hc _ hx _ hy ((rep_inj a b).ne hne)
  intro ht
  simp [rep,color,ht] at hp

private lemma other (hc : Clan (color a) b S) {x y : Rep h}
    (hx : rep a (!b) x ∈ S) (hy : rep a (!b) y ∈ S) (hne : x ≠ y) : twist x y := by
  have hp := hc _ hx _ hy ((rep_inj a (!b)).ne hne)
  by_contra ht
  simp [rep,color,ht] at hp

private lemma own_win (hc : Clan (color a) b S) {x : Fin (h+2)} {y : Rep h}
    (hx : extra a b x ∈ S) (hy : rep a b y ∈ S) : win x y.1 ≠ y.2 := by
  have hp := hc _ hx _ hy (by simp [extra,rep])
  intro ht
  simp [extra,rep,color,extraLink,ht] at hp

private lemma other_win (hc : Clan (color a) b S) {x : Fin (h+2)} {y : Rep h}
    (hx : extra a (!b) x ∈ S) (hy : rep a (!b) y ∈ S) : win x y.1 = y.2 := by
  have hp := hc _ hx _ hy (by simp [extra,rep])
  by_contra ht
  simp [extra,rep,color,extraLink,ht] at hp

private lemma own_two (hc : Clan (color a) b S) {x : Fin (h+2)} {y : Rep h}
    (hx : extra a (!b) x ∈ S) (hy : rep a b y ∈ S) : y.2 = 2 := by
  have hp := hc _ hx _ hy (by simp [extra,rep])
  by_contra ht
  simp [extra,rep,color,extraLink,ht] at hp

private lemma rep_cross (hc : Clan (color a) b S) {x y : Rep h}
    (hx : rep a b x ∈ S) (hy : rep a (!b) y ∈ S) :
    cell (g (a.point b x.1) (a.point (!b) y.1)) x.2 y.2 = b := by
  have hp := hc _ hx _ hy (by simp [rep])
  simpa [rep,color] using hp

/-- The unmarked vertices and the labels of the marks in the clique determine
an original clique. A compatible opposite label may be included too. -/
private lemma project [DecidableEq α] {k : ℕ}
    (hs : Reversible g) (cap : Capped g k) (hc : Clan (color a) b S)
    (D : Finset (Rest a)) (hD : ∀ d ∈ D, Sum.inl d ∈ S)
    (hA : ∀ x ∈ A, rep a b x ∈ S) :
    D.card + #(A.image Prod.fst) ≤ k ∧
      ∀ y, rep a (!b) y ∈ S → (∀ x ∈ A, g (a.point b x.1) (a.point (!b) y.1) = b) →
      D.card + #(A.image Prod.fst) + 1 ≤ k := by
  let U := D.image Subtype.val
  let I := A.image Prod.fst
  let P := I.image (a.point b)
  have hu : Clan g b U := by
    intro u hu v hv hne
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hu
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv
    exact hc _ (hD d hd) _ (hD e he) (by simpa using (show d ≠ e from fun h => hne (congrArg Subtype.val h)))
  have hp : Clan g b P := by
    intro u hu v hv hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact a.mono b i j fun he => hne (congrArg _ he)
  have hd : Disjoint U P := by
    refine disjoint_left.mpr ?_
    intro u hu hp
    obtain ⟨d, _, rfl⟩ := mem_image.mp hu
    obtain ⟨i, _, he⟩ := mem_image.mp hp
    exact d.property b i he.symm
  have he : #(U ∪ P) = D.card + #(A.image Prod.fst) := by
    rw [card_union_of_disjoint hd, card_image_of_injective D Subtype.val_injective,
      card_image_of_injective I (a.inj _)]
  have hold : Clan g b (U ∪ P) := by
    refine hu.union hs hp ?_
    intro u hu v hv
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact hc _ (hD d hd) _ (hA x hx) (by simp [rep])
  rw [← he]
  refine ⟨cap b _ hold, ?_⟩
  intro y hy hy'
  let v := a.point (!b) y.1
  have hn : v ∉ U ∪ P := by
    intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨d, _, he⟩ := mem_image.mp h
      exact d.property (!b) _ he
    · obtain ⟨i, _, he⟩ := mem_image.mp h
      exact a.disj b _ _ he
  rw [← card_insert_of_notMem hn]
  apply cap b
  refine hold.insert hs ?_
  intro u hu
  rcases mem_union.mp hu with h | h
  · obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    exact hc _ (hD d hd) _ hy (by simp [rep])
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact hy' x hx

open Classical in
/-- Handle a clique of either colour by separating it into five parts. -/
theorem color_capped [Fintype α] (a : Marks g h) (hs : Reversible g) (cap : Capped g (h+3)) :
    Capped (color a) (h+4) := by
  classical
  intro b S hc
  let D : Finset (Rest a) := {d | Sum.inl d ∈ S}
  let A : Finset (Rep h) := {x | rep a b x ∈ S}
  let B : Finset (Rep h) := {x | rep a (!b) x ∈ S}
  let X : Finset (Fin (h+2)) := {x | extra a b x ∈ S}
  let Y : Finset (Fin (h+2)) := {x | extra a (!b) x ∈ S}
  have hD : ∀ d ∈ D, Sum.inl d ∈ S := fun _ hd => (mem_filter.mp hd).2
  have hA : ∀ x ∈ A, rep a b x ∈ S := by simp [A]
  have hB : ∀ x ∈ B, rep a (!b) x ∈ S := by simp [B]
  have hX : ∀ x ∈ X, extra a b x ∈ S := by simp [X]
  have hY : ∀ x ∈ Y, extra a (!b) x ∈ S := by simp [Y]
  have cardS : S.card ≤ D.card + A.card + B.card + X.card + Y.card := by
    have hsub : S ⊆ D.image Sum.inl ∪ A.image (rep a b) ∪ B.image (rep a (!b)) ∪
        X.image (extra a b) ∪ Y.image (extra a (!b)) := by
      rintro (d | ⟨c,x⟩ | ⟨c,x⟩) he
      · simp only [mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (mem_image_of_mem _ (by simp [D,he])))))
      · simp only [mem_union]
        by_cases hcb : c = b
        · subst c
          exact Or.inl (Or.inl (Or.inl (Or.inr (mem_image_of_mem _ (show x ∈ A from mem_filter.mpr ⟨mem_univ _,he⟩)))))
        · rw [Bool.eq_not_of_ne hcb] at he ⊢
          exact Or.inl (Or.inl (Or.inr (mem_image_of_mem _ (show x ∈ B from mem_filter.mpr ⟨mem_univ _,he⟩))))
      · simp only [mem_union]
        by_cases hcb : c = b
        · subst c
          exact Or.inl (Or.inr (mem_image_of_mem _ (show x ∈ X from mem_filter.mpr ⟨mem_univ _,he⟩)))
        · rw [Bool.eq_not_of_ne hcb] at he ⊢
          exact Or.inr (mem_image_of_mem _ (show x ∈ Y from mem_filter.mpr ⟨mem_univ _,he⟩))
    apply (card_le_card hsub).trans
    repeat' first | exact card_image_le | apply (card_union_le _ _).trans; apply Nat.add_le_add
  have ha := fun x hx y hy => own hc (hA x hx) (hA y hy)
  have hb := fun x hx y hy => other hc (hB x hx) (hB y hy)
  have hcross : Cross b (fun i j => g (a.point b i) (a.point (!b) j)) A B :=
    fun x hx y hy => rep_cross hc (hA x hx) (hB y hy)
  have yle : Y.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    by_contra hn
    have := hc _ (hY x hx) _ (hY y hy) (by simpa [extra])
    simp [extra,color] at this
  -- If Y contributes, there is no loss at all on the marked vertices.
  have tight (hy : Y.Nonempty) :
      A.card ≤ #(A.image Prod.fst) ∧ B.card ≤ 1 ∧
        ∀ y ∈ B, ∀ x ∈ A, g (a.point b x.1) (a.point (!b) y.1) = b := by
    obtain ⟨z,hz⟩ := hy
    have hh (x) (hx : x ∈ A) := own_two hc (hY z hz) (hA x hx)
    refine ⟨?_, win_unique (z := z) hb (fun y hy => other_win hc (hY z hz) (hB y hy)), ?_⟩
    · exact (card_image_iff.mpr (show Set.InjOn Prod.fst (↑A : Set (Rep h)) from
        fun x hx y hy he => Prod.ext he ((hh x hx).trans (hh y hy).symm))).ge
    · intro y hy x hx
      simpa [cell,hh x hx] using hcross x hx y hy
  rcases X.eq_empty_or_nonempty with hempty | hx
  · have hzero : X.card = 0 := card_eq_zero.mpr hempty
    obtain ⟨hproj,hkeep⟩ := project hs cap hc D hD hA
    rcases Y.eq_empty_or_nonempty with hy | hy
    · have : Y.card = 0 := card_eq_zero.mpr hy
      rcases count_reps ha hb hcross with h | ⟨h,y,hy,hc'⟩
      · omega
      · have := hkeep y (hB y hy) hc'
        omega
    · obtain ⟨ha',hb',hedge⟩ := tight hy
      rcases B.eq_empty_or_nonempty with hh | ⟨y,hy⟩
      · have : B.card = 0 := card_eq_zero.mpr hh
        omega
      · have := hkeep y (hB y hy) (hedge y hy)
        omega
  · have hd : D.card = 0 := by
      obtain ⟨z,hz⟩ := hx
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro d hd
      have := hc _ (hD d hd) _ (hX z hz) (by simp [extra])
      simp [extra,color] at this
    have hm := missing (A := A) hx (fun x hx y hy => own_win hc (hX x hx) (hA y hy))
    rcases Y.eq_empty_or_nonempty with hy | hy
    · have : Y.card = 0 := card_eq_zero.mpr hy
      rcases count_reps ha hb hcross with h | h <;> omega
    · have := tight hy
      omega

open Classical in
/-- The number of unmarked vertices plus the number of marked vertices is the old order. -/
private lemma size_rest [Fintype α] [DecidableEq α] (a : Marks g h) :
    Fintype.card (Rest a) + 2*h = Fintype.card α := by
  let p : Rest a ⊕ Bool × Fin h → α := Sum.elim Subtype.val (fun x => a.point x.1 x.2)
  have hp : Function.Bijective p := by
    constructor
    · rintro (x | ⟨b,i⟩) (y | ⟨c,j⟩) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · exact (x.property c j he).elim
      · exact (y.property b i he.symm).elim
      · change a.point b i = a.point c j at he
        by_cases hbc : c = b
        · subst c
          rw [a.inj b he]
        · rw [Bool.eq_not_of_ne hbc] at he
          exact (a.disj b i j he).elim
    · intro x
      by_cases hx : ∀ c i, x ≠ a.point c i
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · push Not at hx
        obtain ⟨c, i, he⟩ := hx
        exact ⟨.inr (c,i), he.symm⟩
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_congr (Equiv.ofBijective p hp)

open Classical in
theorem size [Fintype α] [DecidableEq α] (a : Marks g h) :
    Fintype.card (V a) = Fintype.card α + 6*h + 4 := by
  simp only [V, Rep, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have := size_rest a
  omega

local notation "R" => hypergraphRamsey 2

/-- Enlarging an extremal colouring increases its two ranks by at most one,
while adding six vertices per unit of `h` and four further vertices. -/
theorem additive_shift (h : ℕ) : R (h+4) + 6*h + 4 ≤ R (h+5) := by
  classical
  have hr := self_le_R (h+4)
  obtain ⟨g, hs, cap⟩ := exists_coloring_of_lt (k := h+3)
    (show R (h+4) - 1 < R (h+4) by omega)
  obtain ⟨a⟩ := cap.marks hs (by rw [Fintype.card_fin, Nat.add_assoc]; norm_num; omega) (show h < h+3 by omega)
  have ht := (color_capped a hs cap).lt_R (color_symm a hs)
  rw [size a, Fintype.card_fin, Nat.add_assoc h 4] at ht
  norm_num at ht
  omega

end Erdos812.Shift

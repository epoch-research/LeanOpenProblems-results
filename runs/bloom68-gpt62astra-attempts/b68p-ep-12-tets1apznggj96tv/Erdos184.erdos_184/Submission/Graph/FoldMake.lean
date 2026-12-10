import Submission.Graph.FoldData
import Submission.Graph.SparseInduct

/-!
# Constructing the boundary quotient

Strip long cycles from the arms out of `Q`, and separate the remaining arms.
Only ports in `Q \ Z` are relabelled. The labels are private to the quotient
(disjoint from `S`), but the *same* short interval of labels is used in every
separator group. Edges at a relabelled port stay in its group after the arms
into `Z` have been set aside.

`fold_make` returns a `FoldCert`. Its `splits` partitions the original graph;
`splits_after_lift` and `bound_after_lift` also allow interior edges used by a
lift to be charged with the forward piece instead of the interior.
-/

namespace CyclePartition

open Finset

namespace FoldMake

/-- The palette starts strictly above every old vertex, including when the host is empty. -/
private def palette (S : Vertices) (d : ℕ) : Vertices :=
  Ico (S.sup id + 1) (S.sup id + 1 + d)

private structure Labels (S Q Z : Vertices) (gs : List Vertices) (d : ℕ) (f : ℕ → ℕ) : Prop where
  fixed : ∀ ⦃x⦄, x ∉ Q \ Z → f x = x
  fresh : ∀ ⦃x⦄, x ∈ Q \ Z → f x ∈ palette S d
  collide : ∀ ⦃x y⦄, x ∈ S → y ∈ S → f x = f y → x ≠ y → x ∈ Q \ Z ∧ y ∈ Q \ Z
  group_inj : ∀ P ∈ gs, Set.InjOn f (↑P : Set ℕ)
  order_le : (S.image f).card ≤ S.card - Q.card + Z.card + d
  ports_le : (Q.image f).card ≤ Z.card + d

private theorem make_labels {S Q Z : Vertices} {H : Edges} {gs : List Vertices} {d : ℕ}
    (hQS : Q ⊆ S) (sep : Separator.SeparatedGroups (S \ Z) H gs)
    (size : ∀ P ∈ gs, P.card ≤ d) : ∃ f, Labels S Q Z gs d f := by
  classical
  let M := S.sup id + 1
  let group (x : ℕ) := if h : ∃ P ∈ gs, x ∈ P then h.choose else ∅
  have group_eq {P : Vertices} {x : ℕ} (hP : P ∈ gs) (hx : x ∈ P) : group x = P := by
    have ex : ∃ U ∈ gs, x ∈ U := ⟨P, hP, hx⟩
    rw [show group x = ex.choose by simp [group, ex]]
    by_contra ne
    exact disjoint_left.mp (sep.disjoint.forall ex.choose_spec.1 hP ne) ex.choose_spec.2 hx
  let f (x : ℕ) := if x ∈ Q \ Z then M + (group x).toList.idxOf x else x
  have fixed {x : ℕ} (hx : x ∉ Q \ Z) : f x = x := if_neg hx
  have label {x : ℕ} {P : Vertices} (hx : x ∈ Q \ Z) (hP : P ∈ gs) (hxP : x ∈ P) :
      f x = M + P.toList.idxOf x := by simp only [f, if_pos hx, group_eq hP hxP]
  have fresh {x : ℕ} (hx : x ∈ Q \ Z) : f x ∈ palette S d := by
    obtain ⟨hxQ, hxZ⟩ := mem_sdiff.mp hx
    obtain ⟨P, hP, hxP⟩ := (sep.cover x).mp (mem_sdiff.mpr ⟨hQS hxQ, hxZ⟩)
    have hidx : P.toList.idxOf x < P.card := by
      simpa only [length_toList] using List.idxOf_lt_length_of_mem (mem_toList.mpr hxP)
    rw [label hx hP hxP]
    exact mem_Ico.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left (hidx.trans_le (size P hP)) M⟩
  have collide_left {x y : ℕ} (hxS : x ∈ S) (eq : f x = f y) (ne : x ≠ y) : x ∈ Q \ Z := by
    by_contra hx
    by_cases hy : y ∈ Q \ Z
    · have hm : x ∈ palette S d := (eq.symm.trans (fixed hx)) ▸ fresh hy
      have hlo := (mem_Ico.mp hm).1
      have hhi : x ≤ S.sup id := le_sup (f := id) hxS
      omega
    · exact ne ((fixed hx).symm.trans (eq.trans (fixed hy)))
  have group_inj (P : Vertices) (hP : P ∈ gs) : Set.InjOn f (↑P : Set ℕ) := by
    intro x hx y hy eq
    by_contra ne
    have sub : P ⊆ S := fun z hz => (mem_sdiff.mp ((sep.cover z).mpr ⟨P, hP, hz⟩)).1
    have hxT := collide_left (sub hx) eq ne
    have hyT := collide_left (sub hy) eq.symm (Ne.symm ne)
    rw [label hxT hP hx, label hyT hP hy] at eq
    exact ne ((List.idxOf_inj (mem_toList.mpr hx)).mp (Nat.add_left_cancel eq))
  have ports : Q.image f ⊆ Z ∪ palette S d := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    by_cases hz : x ∈ Z
    · rw [fixed (by simp [hz])]; exact mem_union_left _ hz
    · exact mem_union_right _ (fresh (mem_sdiff.mpr ⟨hx, hz⟩))
  have hcard : (palette S d).card = d := by simp [palette]
  have hp : (Q.image f).card ≤ Z.card + d :=
    (card_le_card ports).trans ((card_union_le ..).trans_eq (by rw [hcard]))
  have host : S.image f ⊆ (S \ Q) ∪ Q.image f := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    by_cases hq : x ∈ Q
    · exact mem_union_right _ (mem_image_of_mem f hq)
    · rw [fixed (by simp [hq])]; exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hq⟩)
  refine ⟨f, fun {_} => fixed, fun {_} => fresh, fun {_ _} hx hy eq ne =>
    ⟨collide_left hx eq ne, collide_left hy eq.symm (Ne.symm ne)⟩, group_inj, ?_, hp⟩
  calc
    (S.image f).card ≤ (S \ Q).card + (Q.image f).card := (card_le_card host).trans (card_union_le ..)
    _ ≤ _ := by rw [card_sdiff_of_subset hQS]; omega

/-- Once both ends are off the separator, an `H`-edge cannot leave the group
of its first endpoint. -/
private theorem neighbor_mem {T : Vertices} {H : Edges} {gs : List Vertices}
    (sep : Separator.SeparatedGroups T H gs) {P : Vertices} {x y : ℕ}
    (hP : P ∈ gs) (hx : x ∈ P) (hy : y ∈ T) (he : s(x,y) ∈ H) : y ∈ P := by
  obtain ⟨R, hR, hyR⟩ := (sep.cover y).mp hy
  by_cases eq : P = R
  · exact eq.symm ▸ hyR
  · exact False.elim (sep.no_cross hP hR eq hx hyR he)

private theorem swap_mem {F : Edges} {x y : ℕ} (h : s(x,y) ∈ F) : s(y,x) ∈ F :=
  Sym2.eq_swap ▸ h

/-- The labeling becomes a `FoldMap` if all remaining arms from `Q` land in
private, exterior vertices and belong to the separated graph. -/
private theorem verify_map {S Q Z : Vertices} {H F : Edges} {gs : List Vertices} {d : ℕ}
    {f : ℕ → ℕ} (lab : Labels S Q Z gs d f) (hQS : Q ⊆ S) (host : On S F)
    (sep : Separator.SeparatedGroups (S \ Z) H gs) (size : ∀ P ∈ gs, P.card ≤ d)
    (arm : ∀ ⦃x y⦄, x ∈ Q → s(x,y) ∈ F → y ∉ Q ∧ y ∈ S \ Z ∧ s(x,y) ∈ H) :
    FoldMap S Q F f d ∧ ∀ x ∈ Q \ Z, (Routes.incident F x).card ≤ d := by
  have sub : Q \ Z ⊆ S \ Z := fun x hx =>
    mem_sdiff.mpr ⟨hQS (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  -- An oriented edge is recoverable from its two labels. If the first label
  -- collides, the opposite endpoint is fixed and locates the unique group.
  have endpoint {x y u v : ℕ} (he : s(x,y) ∈ F) (he' : s(u,v) ∈ F)
      (hx : f x = f u) (hy : f y = f v) : x = u := by
    by_contra ne
    obtain ⟨hxT, huT⟩ := lab.collide (host he).2.1 (host he').2.1 hx ne
    obtain ⟨hyQ, hyT, hxy⟩ := arm (mem_sdiff.mp hxT).1 he
    have eq : y = v := by
      by_contra nev
      exact hyQ (mem_sdiff.mp (lab.collide (host he).2.2 (host he').2.2 hy nev).1).1
    subst v
    obtain ⟨P, hP, hyP⟩ := (sep.cover y).mp hyT
    have hu := (arm (mem_sdiff.mp huT).1 he').2.2
    exact ne (lab.group_inj P hP (neighbor_mem sep hP hyP (sub hxT) (swap_mem hxy))
      (neighbor_mem sep hP hyP (sub huT) (swap_mem hu)) hx)
  have both {x y u v : ℕ} (he : s(x,y) ∈ F) (he' : s(u,v) ∈ F)
      (h : f x = f u ∧ f y = f v) : x = u ∧ y = v :=
    ⟨endpoint he he' h.1 h.2, endpoint (swap_mem he) (swap_mem he') h.2 h.1⟩
  have inj : Set.InjOn (Sym2.map f) (↑F : Set (Sym2 ℕ)) := by
    intro e he e' he' eq
    induction e using Sym2.ind with | h x y =>
      induction e' using Sym2.ind with | h u v =>
        rcases Sym2.eq_iff.mp eq with h | h
        · exact Sym2.eq_iff.mpr (Or.inl (both he he' h))
        · exact Sym2.eq_iff.mpr (Or.inr (both he (swap_mem he') h))
  have load (x : ℕ) (hx : x ∈ Q \ Z) : (Routes.incident F x).card ≤ d := by
    obtain ⟨P, hP, hxP⟩ := (sep.cover x).mp (sub hx)
    have hsub : Routes.incident F x ⊆ P.image (fun y => s(x,y)) := by
      intro e he
      obtain ⟨heF, hxe⟩ := mem_filter.mp he
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      obtain ⟨_, hyT, hxy⟩ := arm (mem_sdiff.mp hx).1 heF
      exact mem_image.mpr ⟨y, neighbor_mem sep hP hxP hyT hxy, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (size P hP))
  refine ⟨⟨host, hQS, ?_, ?_, inj, ?_⟩, load⟩
  · intro x hx y hy eq ne
    obtain ⟨hxT, hyT⟩ := lab.collide hx hy eq ne
    exact ⟨(mem_sdiff.mp hxT).1, (mem_sdiff.mp hyT).1⟩
  · intro x y he eq
    obtain ⟨hne, hxS, hyS⟩ := host he
    obtain ⟨hxT, hyT⟩ := lab.collide hxS hyS eq hne
    exact (arm (mem_sdiff.mp hxT).1 he).1 (mem_sdiff.mp hyT).1
  · rintro x hx ⟨y, hy, ne, eq⟩
    exact load x (lab.collide (hQS hx) hy eq ne).1

/-- The disjoint-union bookkeeping for deleting first the interior, then two
mutually disjoint subsets of what remains outside the interior. -/
private theorem residual_splits {E I B J F : Edges} (hi : I ⊆ E)
    (hb : B ⊆ E \ I) (hj : J ⊆ E \ I) (hd : Disjoint B J)
    (hf : F = (E \ I) \ (B ∪ J)) : Splits E [I, B, J, F] := by
  have hrest : B ∪ (J ∪ F) = E \ I := by
    rw [← union_assoc, hf, union_sdiff_of_subset (union_subset hb hj)]
  have hall : I ∪ (B ∪ (J ∪ F)) = E := hrest ▸ union_sdiff_of_subset hi
  have di : Disjoint I (B ∪ (J ∪ F)) := hrest ▸ disjoint_sdiff
  have dt : Disjoint (B ∪ J) F := hf ▸ disjoint_sdiff
  obtain ⟨db, dj⟩ := disjoint_union_left.mp dt
  have one (U : Edges) : Splits U [U] := by simp [Splits]
  rw [← hall]
  exact sparse_splits_append di (one I) (sparse_splits_append (disjoint_union_right.mpr ⟨hd, db⟩)
    (one B) (sparse_splits_append dj (one J) (one F)))

/-- Crossing arms, including the stripped edges, are outside the interior. -/
private theorem arms_sub {S Q W : Vertices} {E : Edges} : cross Q (S \ W) E ⊆ E \ ins W E := by
  classical
  intro e he
  obtain ⟨heE, x, _, y, hy, rfl⟩ := mem_filter.mp he
  exact mem_sdiff.mpr ⟨heE, fun h => (mem_sdiff.mp hy).2 ((mem_filter.mp h).2 y (Sym2.mem_mk_right ..))⟩

/-- Every surviving arm from `Q` belongs to `H` and ends outside both `W`
and the separator. -/
private theorem surviving_arm {S Q W Z : Vertices} {E H : Edges}
    (hQW : Q ⊆ W) (hE : On S E) {x y : ℕ} (hx : x ∈ Q)
    (he : s(x,y) ∈ (E \ ins W E) \ ((cross Q (S \ W) E \ H) ∪ cross Q (Z \ W) H)) :
    y ∈ (S \ W) \ Z ∧ s(x,y) ∈ H := by
  classical
  obtain ⟨heD, keep⟩ := mem_sdiff.mp he
  obtain ⟨heE, out⟩ := mem_sdiff.mp heD
  have hyW : y ∉ W := fun hy => out (by simp [ins, heE, hQW hx, hy])
  have hySW := mem_sdiff.mpr ⟨(hE heE).2.2, hyW⟩
  have ha : s(x,y) ∈ cross Q (S \ W) E := mem_filter.mpr ⟨heE, x, hx, y, hySW, rfl⟩
  have hH : s(x,y) ∈ H := by
    by_contra hn
    exact keep (mem_union_left _ (mem_sdiff.mpr ⟨ha, hn⟩))
  refine ⟨mem_sdiff.mpr ⟨hySW, fun hy => keep (mem_union_right _ ?_)⟩, hH⟩
  exact mem_filter.mpr ⟨hH, x, hx, y, mem_sdiff.mpr ⟨hy, hyW⟩, rfl⟩

end FoldMake

/-- The image of a fold is a simple graph on the image of its host. -/
theorem FoldMap.image_on {S Q : Vertices} {F : Edges} {f : ℕ → ℕ} {d : ℕ}
    (fold : FoldMap S Q F f d) : On (S.image f) (F.image (Sym2.map f)) := by
  intro a b he
  obtain ⟨x, y, hxy, eq⟩ := Sym2.exists.mp (mem_image.mp he)
  have hx := mem_image_of_mem f (fold.host hxy).2.1
  have hy := mem_image_of_mem f (fold.host hxy).2.2
  have ne := fold.loopless x y hxy
  rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ne, hx, hy⟩
  · exact ⟨ne.symm, hy, hx⟩

/-- The quotient does not lose any forward edge to a parallel edge. -/
theorem FoldMap.edge_card {S Q : Vertices} {F : Edges} {f : ℕ → ℕ} {d : ℕ}
    (fold : FoldMap S Q F f d) : (F.image (Sym2.map f)).card = F.card :=
  card_image_of_injOn fold.edgeInj

/-- Certificate of a boundary fold. `A` is the original set of arms, `H` its
short-circumference residual, `J` the exceptional arms, and `F` the edges
passed forward to the quotient. `splits` is on the **original** edge labels. -/
structure FoldCert (S Q W : Vertices) (E : Edges) (t b : ℕ) where
  A : Edges
  H : Edges
  Z : Vertices
  groups : List Vertices
  J : Edges
  F : Edges
  f : ℕ → ℕ
  part : Q ⊆ W
  A_eq : A = cross Q (S \ W) E
  H_sub : H ⊆ A
  short : NoLongCycle H t
  strip : Bound (A \ H) (A.card / (t + 1))
  Z_sub : Z ⊆ S
  Z_le : Z.card ≤ (t + 1) * (S.card / b)
  separated : Separator.SeparatedGroups (S \ Z) H groups
  group_size : ∀ P ∈ groups, P.card ≤ 2 * b
  group_count : groups.length ≤ S.card / b + 1
  J_eq : J = cross Q (Z \ W) H
  F_eq : F = (E \ ins W E) \ ((A \ H) ∪ J)
  splits : Splits E [ins W E, A \ H, J, F]
  arm : ∀ ⦃x y⦄, x ∈ Q → s(x,y) ∈ F → y ∈ (S \ W) \ Z ∧ s(x,y) ∈ H
  fixed : ∀ ⦃x⦄, x ∉ Q \ Z → f x = x
  fresh : ∀ ⦃x⦄, x ∈ Q \ Z → f x ∈ Ico (S.sup id + 1) (S.sup id + 1 + 2 * b)
  group_inj : ∀ P ∈ groups, Set.InjOn f (↑P : Set ℕ)
  private_load : ∀ x ∈ Q \ Z, (Routes.incident F x).card ≤ 2 * b
  fold : FoldMap S Q F f (2 * b)
  order_le : (S.image f).card ≤ S.card - Q.card + Z.card + 2 * b
  ports_le : (Q.image f).card ≤ Z.card + 2 * b
  touching_eq : touching Q F = H \ J

namespace FoldCert

variable {S Q W : Vertices} {E : Edges} {t b : ℕ} (c : FoldCert S Q W E t b)

/-- The two color classes of the exceptional arms are disjoint. -/
theorem sides_disjoint : Disjoint Q (c.Z \ W) :=
  disjoint_left.mpr fun {_} hx hy => (mem_sdiff.mp hy).2 (c.part hx)

theorem J_ends {e : Sym2 ℕ} (he : e ∈ c.J) : ∃ x ∈ Q, ∃ y ∈ c.Z \ W, e = s(x,y) := by
  rw [c.J_eq] at he
  exact (mem_filter.mp he).2

theorem J_cross : cross Q (c.Z \ W) c.J = c.J := by
  classical
  ext e
  exact ⟨fun h => (mem_filter.mp h).1, fun h => mem_filter.mpr ⟨h, c.J_ends h⟩⟩

theorem J_on : On (Q ∪ (c.Z \ W)) c.J := by
  intro a b he
  obtain ⟨x, hx, y, hy, eq⟩ := c.J_ends he
  have ne : x ≠ y := fun eq => disjoint_left.mp c.sides_disjoint (eq ▸ hx) hy
  have hx' := mem_union_left (c.Z \ W) hx
  have hy' := mem_union_right Q hy
  rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ne, hx', hy'⟩
  · exact ⟨ne.symm, hy', hx'⟩

theorem no_QQ {x y : ℕ} (hx : x ∈ Q) (hy : y ∈ Q) : s(x,y) ∉ c.F := fun he =>
  (mem_sdiff.mp (mem_sdiff.mp (c.arm hx he).1).1).2 (c.part hy)

/-- Every surviving arm with a private port stays within that port's group. -/
theorem arm_local {x y : ℕ} {P : Vertices} (hx : x ∈ Q) (hP : P ∈ c.groups)
    (hxP : x ∈ P) (he : s(x,y) ∈ c.F) : y ∈ P := by
  obtain ⟨hy, hH⟩ := c.arm hx he
  obtain ⟨hySW, hyZ⟩ := mem_sdiff.mp hy
  exact FoldMake.neighbor_mem c.separated hP hxP (mem_sdiff.mpr ⟨(mem_sdiff.mp hySW).1, hyZ⟩) hH

theorem touching_le : (touching Q c.F).card ≤ c.A.card := by
  rw [c.touching_eq]
  exact card_le_card (sdiff_subset.trans c.H_sub)

theorem image_on : On (S.image c.f) (c.F.image (Sym2.map c.f)) := c.fold.image_on

theorem disjoint_inside : Disjoint (ins W E) c.F := by
  rw [c.F_eq]
  exact disjoint_sdiff.mono_right sdiff_subset

theorem reconstruct : E = ins W E ∪ ((c.A \ c.H) ∪ (c.J ∪ c.F)) := by
  ext e
  rw [c.splits.2 e]
  simp

/-- Transfer the edges used by a lift out of the interior and into the forward
piece, retaining an exact edge partition. -/
theorem splits_after_lift {U : Edges} (hu : U ⊆ ins W E) :
    Splits E [ins W E \ U, c.A \ c.H, c.J, c.F ∪ U] := by
  have pw (I B J F : Edges) : List.Pairwise Disjoint [I, B, J, F] ↔
      (Disjoint I B ∧ Disjoint I J ∧ Disjoint I F) ∧ (Disjoint B J ∧ Disjoint B F) ∧
      Disjoint J F := by simp [List.pairwise_cons]
  obtain ⟨⟨dIB, dIJ, dIF⟩, ⟨dBJ, dBF⟩, dJF⟩ := (pw ..).mp c.splits.1
  constructor
  · apply (pw ..).mpr
    exact ⟨⟨dIB.mono_left sdiff_subset, dIJ.mono_left sdiff_subset,
      disjoint_union_right.mpr ⟨dIF.mono_left sdiff_subset, disjoint_sdiff.symm⟩⟩,
      ⟨dBJ, disjoint_union_right.mpr ⟨dBF, dIB.symm.mono_right hu⟩⟩,
      disjoint_union_right.mpr ⟨dJF, dIJ.symm.mono_right hu⟩⟩
  · intro e
    rw [c.splits.2 e]
    simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false,
      mem_sdiff, mem_union]
    have : e ∈ U → e ∈ ins W E := fun h => hu h
    tauto

/-- Add the three remaining bills to the already certified long-cycle charge. -/
theorem bound_after_lift {U : Edges} (hu : U ⊆ ins W E) {i k j : ℕ}
    (hi : Bound (ins W E \ U) i) (hk : Bound c.J k) (hj : Bound (c.F ∪ U) j) :
    Bound E (i + c.A.card / (t + 1) + k + j) := by
  have hs : List.Forall₂ Bound [ins W E \ U, c.A \ c.H, c.J, c.F ∪ U]
      [i, c.A.card / (t + 1), k, j] := .cons hi (.cons c.strip (.cons hk (.cons hj .nil)))
  simpa [Nat.add_assoc] using sparse_bound_of_splits (c.splits_after_lift hu) hs

end FoldCert

/-- Construct a lossless quotient of the forward edges. There is no scale
hypothesis on `t`, and `b` need only be positive. Use `c.fold` for lifting,
`c.image_on` for recursion, and `c.splits` to reassemble the result. -/
theorem fold_make {S Q W : Vertices} {E : Edges} {t b : ℕ}
    (hQW : Q ⊆ W) (hWS : W ⊆ S) (hE : On S E) (hb : 0 < b) :
    Nonempty (FoldCert S Q W E t b) := by
  classical
  let A := cross Q (S \ W) E
  obtain ⟨H, hH, short, strip⟩ := sparse_strip_bound A t
  obtain ⟨Z, gs, hZ, zle, sep, size, count⟩ := small_separator S H short hb
  let J := cross Q (Z \ W) H
  let F := (E \ ins W E) \ ((A \ H) ∪ J)
  have hA : A ⊆ E \ ins W E := FoldMake.arms_sub
  have hJ : J ⊆ H := filter_subset ..
  have sp : Splits E [ins W E, A \ H, J, F] := FoldMake.residual_splits (filter_subset ..)
    (sdiff_subset.trans hA) (hJ.trans (hH.trans hA)) (disjoint_sdiff.symm.mono_right hJ) rfl
  have arm {x y : ℕ} (hx : x ∈ Q) (he : s(x,y) ∈ F) : y ∈ (S \ W) \ Z ∧ s(x,y) ∈ H :=
    FoldMake.surviving_arm hQW hE hx he
  have host : On S F := fun {_ _} he => hE (mem_sdiff.mp (mem_sdiff.mp he).1).1
  obtain ⟨f, lab⟩ := FoldMake.make_labels (hQW.trans hWS) sep size
  obtain ⟨fold, load⟩ := FoldMake.verify_map lab (hQW.trans hWS) host sep size (by
    intro x y hx he
    obtain ⟨hy, hxy⟩ := arm hx he
    obtain ⟨hySW, hyZ⟩ := mem_sdiff.mp hy
    obtain ⟨hyS, hyW⟩ := mem_sdiff.mp hySW
    exact ⟨fun h => hyW (hQW h), mem_sdiff.mpr ⟨hyS, hyZ⟩, hxy⟩)
  have touch : touching Q F = H \ J := by
    ext e
    constructor
    · intro h
      obtain ⟨heF, x, hx, hxe⟩ := mem_filter.mp h
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      exact mem_sdiff.mpr ⟨(arm hx heF).2, fun hj => (mem_sdiff.mp heF).2 (mem_union_right _ hj)⟩
    · intro h
      obtain ⟨heH, heJ⟩ := mem_sdiff.mp h
      have heA := hH heH
      have heF : e ∈ F := mem_sdiff.mpr ⟨hA heA, fun hu => (mem_union.mp hu).elim
        (fun h => (mem_sdiff.mp h).2 heH) heJ⟩
      obtain ⟨_, x, hx, y, _, rfl⟩ := mem_filter.mp heA
      exact mem_filter.mpr ⟨heF, x, hx, Sym2.mem_mk_left ..⟩
  exact ⟨{
    A := A, H := H, Z := Z, groups := gs, J := J, F := F, f := f, part := hQW,
    A_eq := rfl, H_sub := hH, short := short, strip := strip, Z_sub := hZ, Z_le := zle,
    separated := sep, group_size := size, group_count := count, J_eq := rfl, F_eq := rfl,
    splits := sp, arm := fun {_ _} => arm, fixed := lab.fixed, fresh := lab.fresh,
    group_inj := lab.group_inj, private_load := load, fold := fold,
    order_le := lab.order_le, ports_le := lab.ports_le, touching_eq := touch }⟩

end CyclePartition

import Submission.CapTemplate

/-! # Projection of the cap template

In a linear incidence relation, an embedding of each sort of the template into sites
with `t` slots projects to the seven points and nine lines of `block`. Only same-sort
injectivity is claimed: in an ordinary host a row site can equal a column site.
-/

namespace Cap713

open Function SimpleGraph

/-- Two distinct row sites have at most one common column site. -/
abbrev LinearIncidence {P L : Type*} (E : P → L → Prop) : Prop :=
  ∀ x y, x ≠ y → ∀ a b, E x a → E y a → E x b → E y b → a = b

/-- The two embeddings account for the cap separately on each sort. -/
structure CapPlacement {P L : Type*} (E : P → L → Prop) where
  rows : Row ↪ P × Fin t
  cols : Col ↪ L × Fin t
  flags : ∀ r c, req r c → E (rows r).1 (cols c).1

/-- An injective family placed over one site injects into that site's slots. -/
theorem card_le_site_capacity {A B X : Type*} [Fintype A] {n : ℕ}
    (sites : B ↪ X × Fin n) (family : A ↪ B) (x : X)
    (hx : ∀ a, (sites (family a)).1 = x) : Fintype.card A ≤ n := by
  have hinj : Injective (fun a ↦ (sites (family a)).2) := by
    intro a b hab
    exact family.injective (sites.injective (Prod.ext ((hx a).trans (hx b).symm) hab))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

private def tieExtra (e : Tie) : Bool → Col
  | true => .left e
  | false => .right e

private def tieFamily (e : Tie) (b : Bool) : (Fin (t-1) ⊕ Bool) ↪ Col where
  toFun
    | .inl i => .pure e i
    | .inr false => .full e
    | .inr true => tieExtra e b
  inj' := by
    cases b <;> rintro (i|a) (j|c) h <;> (try cases a) <;> (try cases c) <;>
      simp_all [tieExtra]

namespace CapPlacement

variable {P L : Type*} {E : P → L → Prop} (D : CapPlacement E)

abbrev rowSite (r : Row) : P := (D.rows r).1
abbrev colSite (c : Col) : L := (D.cols c).1

/-- The equality gadget `E_t`: if the two roots differed, the full column and
all `t-1` pure columns would fill their join. The auxiliary lies on that join
and differs from at least one root, forcing one more column there. -/
theorem tie_eq (lin : LinearIncidence E) (e : Tie) :
    D.rowSite (.pt (lo e)) = D.rowSite (.pt (hi e)) := by
  by_contra hne
  have hlo := D.flags (.pt (lo e)) (.full e) (.inl rfl)
  have hhi := D.flags (.pt (hi e)) (.full e) (.inr rfl)
  have haux := D.flags (.aux e) (.full e) rfl
  have hp (u : Fin (t-1)) : D.colSite (.pure e u) = D.colSite (.full e) :=
    lin _ _ hne _ _ (D.flags _ _ (.inl rfl)) (D.flags _ _ (.inr rfl)) hlo hhi
  obtain ⟨b, hb⟩ : ∃ b, D.colSite (tieExtra e b) = D.colSite (.full e) := by
    by_cases h : D.rowSite (.pt (lo e)) = D.rowSite (.aux e)
    · have h' : D.rowSite (.pt (hi e)) ≠ D.rowSite (.aux e) :=
        fun he ↦ hne (h.trans he.symm)
      exact ⟨false, lin _ _ h' _ _ (D.flags _ _ rfl) (D.flags _ _ rfl) hhi haux⟩
    · exact ⟨true, lin _ _ h _ _ (D.flags _ _ rfl) (D.flags _ _ rfl) hlo haux⟩
  have bound := card_le_site_capacity D.cols (tieFamily e b) (D.colSite (.full e)) (by
    rintro (i|a)
    · exact hp i
    · cases a
      · rfl
      · exact hb)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at bound
  norm_num [t, s] at bound

/-- The row site attached to a logical point name. -/
def name (i : Fin 7) : P := D.rowSite (.pt (i, 0))

/-- Following the path of consecutive ties identifies every position of a name. -/
theorem pt_eq_name (lin : LinearIncidence E) (v : Pos) : D.rowSite (.pt v) = D.name v.1 := by
  obtain ⟨i, u⟩ := v
  refine Fin.induction (n := 4*s-1) ?_ (fun j ih ↦ ?_) u
  · rfl
  · exact (D.tie_eq lin (i, j)).symm.trans ih

private theorem not_constant (lin : LinearIncidence E) (x : P) : ¬ ∀ i, D.name i = x := by
  intro h
  let points : Pos ↪ Row := ⟨Row.pt, fun _ _ ↦ Row.pt.inj⟩
  have bound := card_le_site_capacity D.rows points x (fun v ↦ (D.pt_eq_name lin v).trans (h v.1))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at bound
  norm_num [t, s] at bound

end CapPlacement

/- Small facts about the incidence table. All finite tests here are on `Fin 7`
(point names) and `Fin 9` (blocks), not on the vertices of the template. -/

private theorem block_exists : ∀ x y : Fin 7, x ≠ y → ∃ k, x ∈ block k ∧ y ∈ block k := by decide
private theorem block_unique : ∀ x y : Fin 7, x ≠ y → ∀ k m, x ∈ block k → y ∈ block k →
    x ∈ block m → y ∈ block m → k = m := by decide
private theorem block_outside : ∀ k, ∃ z, z ∉ block k := by decide
private theorem block_two : ∀ k, ∃ x ∈ block k, ∃ y ∈ block k, x ≠ y := by decide
private theorem block_third : ∀ k x y, x < y → ¬ 4 ≤ x → x ∈ block k → y ∈ block k →
    ∃ z ∈ block k, z ≠ x ∧ z ≠ y := by decide
private theorem diagonal_pair : ∀ k : Fin 9, ¬ k.val < 6 → ∃ a b : Fin 7, a < b ∧
    ∀ p, p ∈ block k ↔ p = a ∨ p = b := by decide

/-- A pair column is charged to the block containing both of its point names. -/
def PairColumnOf (k : Fin 9) : Col → Prop
  | .pair z _ => z.1.1 ∈ block k ∧ z.1.2 ∈ block k
  | _ => False

private theorem pairColumnOf_unique {k m : Fin 9} (c : Col) (hk : PairColumnOf k c)
    (hm : PairColumnOf m c) : k = m := by
  cases c with
  | pair z _ => exact block_unique _ _ z.2.ne _ _ hk.1 hk.2 hm.1 hm.2
  | _ => exact hk.elim

private def pairFamily (z : Pair) {n : ℕ} (h : n ≤ mult z) : Fin n ↪ Col where
  toFun i := .pair z (i.castLE h)
  inj' := by
    intro i j he
    exact Fin.castLE_injective h (by simpa using he)

private theorem pairFamily_disjoint {z w : Pair} (hne : z ≠ w) {n m : ℕ} {hz : n ≤ mult z}
    {hw : m ≤ mult w} (i : Fin n) (j : Fin m) : pairFamily z hz i ≠ pairFamily w hw j :=
  fun he ↦ hne (Col.pair.inj he).1

private def sumEmb {A B C : Type*} (f : A ↪ C) (g : B ↪ C) (hd : ∀ a b, f a ≠ g b) :
    A ⊕ B ↪ C where
  toFun := Sum.elim f g
  inj' := by
    rintro (a|b) (a'|b') h
    · exact congrArg Sum.inl (f.injective h)
    · exact (hd _ _ h).elim
    · exact (hd _ _ h.symm).elim
    · exact congrArg Sum.inr (g.injective h)

private def Crosses {P : Type*} (p : Fin 7 → P) (k : Fin 9) (z : Pair) : Prop :=
  z.1.1 ∈ block k ∧ z.1.2 ∈ block k ∧ p z.1.1 ≠ p z.1.2

private theorem crosses_through {P : Type*} {p : Fin 7 → P} {k : Fin 9} {x y : Fin 7}
    (hx : x ∈ block k) (hy : y ∈ block k) (hne : p x ≠ p y) :
    ∃ z : Pair, Crosses p k z ∧ (x = z.1.1 ∨ x = z.1.2) := by
  rcases lt_or_gt_of_ne (fun he ↦ hne (congrArg p he)) with hlt | hgt
  · exact ⟨⟨(x,y), hlt⟩, ⟨hx, hy, hne⟩, Or.inl rfl⟩
  · exact ⟨⟨(y,x), hgt⟩, ⟨hy, hx, hne.symm⟩, Or.inr rfl⟩

/-- Some two names of the given block have different images. -/
def BlockNonconstant {P : Type*} (p : Fin 7 → P) (k : Fin 9) : Prop :=
  ∃ x ∈ block k, ∃ y ∈ block k, p x ≠ p y

namespace CapPlacement

variable {P L : Type*} {E : P → L → Prop} (D : CapPlacement E)

private theorem pt_flag (lin : LinearIncidence E) (v : Pos) (c : Col) (h : req (.pt v) c) :
    E (D.name v.1) (D.colSite c) := by
  rw [← D.pt_eq_name lin v]
  exact D.flags _ _ h

private theorem pair_flags (lin : LinearIncidence E) (z : Pair) (u : Fin (mult z)) :
    E (D.name z.1.1) (D.colSite (.pair z u)) ∧ E (D.name z.1.2) (D.colSite (.pair z u)) :=
  ⟨D.pt_flag lin (fstPos z) _ (.inl rfl), D.pt_flag lin (sndPos z) _ (.inr rfl)⟩

private theorem star_flags (lin : LinearIncidence E) (j : Fin 6) :
    ∀ x ∈ block ⟨j.val, by omega⟩, E (D.name x) (D.colSite (.star j)) :=
  fun x hx ↦ D.pt_flag lin (starPos j x) _ ⟨hx, rfl⟩

/-- Take the mandatory star column for a triple, or a mandatory pair column for
one of the three diagonal blocks. This works even before name injectivity is known. -/
theorem exists_block_line (lin : LinearIncidence E) (k : Fin 9) :
    ∃ l, ∀ x ∈ block k, E (D.name x) l := by
  by_cases h : k.val < 6
  · let j : Fin 6 := ⟨k.val, h⟩
    exact ⟨D.colSite (.star j), D.star_flags lin j⟩
  · obtain ⟨a, b, hab, hblock⟩ := diagonal_pair k h
    let z : Pair := ⟨(a,b), hab⟩
    let u : Fin (mult z) := ⟨0, by unfold mult; split <;> decide⟩
    obtain ⟨ha, hb⟩ := D.pair_flags lin z u
    refine ⟨D.colSite (.pair z u), fun x hx ↦ ?_⟩
    rcases (hblock x).mp hx with rfl | rfl
    · exact ha
    · exact hb

private theorem pairFamily_charged (lin : LinearIncidence E) {k : Fin 9} {l : L}
    (hline : ∀ x ∈ block k, E (D.name x) l) {z : Pair} (hz : Crosses D.name k z)
    {n : ℕ} (h : n ≤ mult z) (i : Fin n) :
    PairColumnOf k (pairFamily z h i) ∧ D.colSite (pairFamily z h i) = l := by
  obtain ⟨ha, hb⟩ := D.pair_flags lin z (i.castLE h)
  exact ⟨⟨hz.1, hz.2.1⟩, lin _ _ hz.2.2 _ _ ha hb (hline _ hz.1) (hline _ hz.2.1)⟩

/-- Every nonconstant block charges at least `14*s` distinct pair columns to its
line. A diagonal has a single batch of that size. On a triple there are two
crossing pairs, each with a private batch of at least `7*s` columns. -/
theorem block_slot_lower (lin : LinearIncidence E) {k : Fin 9} {l : L}
    (hline : ∀ x ∈ block k, E (D.name x) l) (hnc : BlockNonconstant D.name k) :
    ∃ f : Fin (14*s) ↪ Col, ∀ i, PairColumnOf k (f i) ∧ D.colSite (f i) = l := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc
  obtain ⟨z, hz, _⟩ := crosses_through hx hy hxy
  by_cases hlarge : 4 ≤ z.1.1
  · have hm : 14*s ≤ mult z := by simp [mult, hlarge]
    exact ⟨pairFamily z hm, D.pairFamily_charged lin hline hz hm⟩
  · obtain ⟨w, hw, hw₁, hw₂⟩ := block_third k _ _ z.2 hlarge hz.1 hz.2.1
    have another : ∃ z' : Pair, Crosses D.name k z' ∧ (w = z'.1.1 ∨ w = z'.1.2) := by
      by_cases he : D.name w = D.name z.1.1
      · exact crosses_through hw hz.2.1 (he ▸ hz.2.2 : D.name w ≠ D.name z.1.2)
      · exact crosses_through hw hz.1 he
    obtain ⟨z', hz', hw'⟩ := another
    have hne : z ≠ z' := by rintro rfl; exact hw'.elim hw₁ hw₂
    have small (v : Pair) : 7*s ≤ mult v := by unfold mult; split <;> decide
    let both := sumEmb (pairFamily z (small z)) (pairFamily z' (small z')) (pairFamily_disjoint hne)
    have hc : ∀ i, PairColumnOf k (both i) ∧ D.colSite (both i) = l := by
      rintro (i|i)
      · exact D.pairFamily_charged lin hline hz (small z) i
      · exact D.pairFamily_charged lin hline hz' (small z') i
    let splitBatch : Fin (14*s) ↪ Fin (7*s) ⊕ Fin (7*s) :=
      (finSumFinEquiv (m := 7*s) (n := 7*s)).symm.toEmbedding
    exact ⟨splitBatch.trans both, fun i ↦ hc (splitBatch i)⟩

/-- On a nonconstant side triple the star itself costs one further slot, in
addition to the two batches of pair columns. -/
theorem star_slot_lower (lin : LinearIncidence E) (j : Fin 6)
    (hnc : BlockNonconstant D.name ⟨j.val, by omega⟩) :
    ∃ f : Fin (14*s+1) ↪ Col, ∀ i, D.colSite (f i) = D.colSite (.star j) := by
  obtain ⟨f, hf⟩ := D.block_slot_lower lin (D.star_flags lin j) hnc
  let extra : Fin 1 ↪ Col := ⟨fun _ ↦ .star j, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hd (i u) : f i ≠ extra u := by
    intro he
    have h := (hf i).1
    rw [he] at h
    exact h
  let both := sumEmb f extra hd
  have hc : ∀ i, D.colSite (both i) = D.colSite (.star j) := by
    rintro (i|i)
    · exact (hf i).2
    · rfl
  let splitBatch := (finSumFinEquiv (m := 14*s) (n := 1)).symm.toEmbedding
  exact ⟨splitBatch.trans both, fun i ↦ hc (splitBatch i)⟩

/-- Different nonconstant blocks cannot demand the same line: their disjoint
families of pair columns would fill `28*s` slots, exceeding `t = 28*s-1`. -/
theorem demanded_lines_ne (lin : LinearIncidence E) {k m : Fin 9} (hkm : k ≠ m)
    {l l' : L} (hl : ∀ x ∈ block k, E (D.name x) l) (hl' : ∀ x ∈ block m, E (D.name x) l')
    (hk : BlockNonconstant D.name k) (hm : BlockNonconstant D.name m) : l ≠ l' := by
  rintro rfl
  obtain ⟨f, hf⟩ := D.block_slot_lower lin hl hk
  obtain ⟨g, hg⟩ := D.block_slot_lower lin hl' hm
  have hd (i j) : f i ≠ g j := fun he ↦
    hkm (pairColumnOf_unique (g j) (he ▸ (hf i).1) (hg j).1)
  have bound := card_le_site_capacity D.cols (sumEmb f g hd) l (by
    rintro (i|j)
    · exact (hf i).2
    · exact (hg j).2)
  rw [Fintype.card_sum, Fintype.card_fin] at bound
  norm_num [t, s] at bound

/-- A line incident with all the names of this block. For a nonconstant block
linearity determines it uniquely. -/
noncomputable def demandedLine (lin : LinearIncidence E) (k : Fin 9) : L :=
  (D.exists_block_line lin k).choose

theorem demandedLine_flags (lin : LinearIncidence E) (k : Fin 9) :
    ∀ x ∈ block k, E (D.name x) (D.demandedLine lin k) :=
  (D.exists_block_line lin k).choose_spec

/-- Two merged names force every name outside their original block to merge
with them: otherwise the two joins to that name coincide. -/
private theorem merge_outside (lin : LinearIncidence E) {x y z : Fin 7} {k : Fin 9}
    (hxy : x ≠ y) (he : D.name x = D.name y) (hx : x ∈ block k) (hy : y ∈ block k)
    (hz : z ∉ block k) : D.name z = D.name x := by
  by_contra hzx
  have hxz := Ne.symm hzx
  have hyz : D.name y ≠ D.name z := he ▸ hxz
  obtain ⟨a, hxa, hza⟩ := block_exists x z (fun h ↦ hxz (congrArg D.name h))
  obtain ⟨b, hyb, hzb⟩ := block_exists y z (fun h ↦ hyz (congrArg D.name h))
  have hab : a ≠ b := by
    rintro rfl
    have hak := block_unique x y hxy a k hxa hyb hx hy
    exact hz (hak ▸ hza)
  have distinct := D.demanded_lines_ne lin hab (D.demandedLine_flags lin a)
    (D.demandedLine_flags lin b) ⟨x, hxa, z, hza, hxz⟩ ⟨y, hyb, z, hzb, hyz⟩
  apply distinct
  exact lin _ _ hxz _ _ (D.demandedLine_flags lin a _ hxa) (D.demandedLine_flags lin a _ hza)
    (he ▸ D.demandedLine_flags lin b _ hyb) (D.demandedLine_flags lin b _ hzb)

/-- A collision would create a constant placement. First propagate outside
the block `xy`, then use a merged point there to propagate back into `xy`. -/
theorem name_injective (lin : LinearIncidence E) : Injective D.name := by
  intro x y he
  by_contra hxy
  obtain ⟨k, hx, hy⟩ := block_exists x y hxy
  obtain ⟨w, hw⟩ := block_outside k
  have hwx := D.merge_outside lin hxy he hx hy hw
  have hxw : x ≠ w := fun e ↦ hw (e ▸ hx)
  obtain ⟨j, hxj, hwj⟩ := block_exists x w hxw
  have hjk : j ≠ k := fun e ↦ hw (e ▸ hwj)
  apply D.not_constant lin (D.name x)
  intro z
  by_cases hz : z ∈ block k
  · by_cases hxz : x = z
    · rw [hxz]
    · have hzj : z ∉ block j := fun h ↦ hjk (block_unique x z hxz j k hxj h hx hz)
      exact D.merge_outside lin hxw hwx.symm hxj hwj hzj
  · exact D.merge_outside lin hxy he hx hy hz

/-- Once all names are distinct, all nine blocks are nonconstant and demand
different lines. -/
theorem demandedLine_injective (lin : LinearIncidence E) : Injective (D.demandedLine lin) := by
  intro k m he
  by_contra hkm
  have active (j : Fin 9) : BlockNonconstant D.name j := by
    obtain ⟨x, hx, y, hy, hxy⟩ := block_two j
    exact ⟨x, hx, y, hy, (D.name_injective lin).ne hxy⟩
  exact D.demanded_lines_ne lin hkm (D.demandedLine_flags lin k) (D.demandedLine_flags lin m)
    (active k) (active m) he

include D in
/-- The f87 cap projection, with separate row and column sorts. -/
theorem typed_projection (lin : LinearIncidence E) :
    ∃ (p : Fin 7 ↪ P) (l : Fin 9 ↪ L), ∀ i k, i ∈ block k → E (p i) (l k) :=
  ⟨⟨D.name, D.name_injective lin⟩, ⟨D.demandedLine lin, D.demandedLine_injective lin⟩,
    fun i k ↦ D.demandedLine_flags lin k i⟩

end CapPlacement

/-- The base host has no flag-preserving pair of injections of the point and
line names. Their ranges are *not* required to be disjoint. -/
def TypedNFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (p : Fin 7 ↪ V) (l : Fin 9 ↪ V), ∀ i k, i ∈ block k → G.Adj (p i) (l k)

/-- Restrict a copy in the independent blowup to its two sorts. -/
def placementOfCopy {V : Type*} {G : SimpleGraph V} (f : H.Copy (blow G)) :
    CapPlacement G.Adj where
  rows := Embedding.inl.trans f.toEmbedding
  cols := Embedding.inr.trans f.toEmbedding
  flags r c h := f.toHom.map_adj (show H.Adj (.inl r) (.inr c) from h)

/-- In a square-free host, a copy of `H` in the blowup would project to a typed
copy of the non-Fano configuration. Ordinary `N.Free G` does not express the
typed exclusion used here. -/
theorem template_free_of_linear {V : Type*} [Fintype V] (G : SimpleGraph V) (hn : TypedNFree G)
    (hsq : ∀ x y, x ≠ y → ∀ a b, G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) :
    H.Free (blow G) := by
  rintro ⟨f⟩
  exact hn ((placementOfCopy f).typed_projection hsq)

/-- Alternative name for the blowup theorem, with the same **typed** hypothesis. -/
alias H_free_blow_of_N_no_square := template_free_of_linear

end Cap713

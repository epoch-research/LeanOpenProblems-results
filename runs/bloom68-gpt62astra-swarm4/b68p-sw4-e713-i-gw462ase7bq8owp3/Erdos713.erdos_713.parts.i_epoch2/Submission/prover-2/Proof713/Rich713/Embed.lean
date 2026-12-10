import Submission.Proof713.Rich713.Defs

/-!
# Embedding the alias pattern in a thick net

The cross-cap is only used between *different* coordinates. Before reserving
an alias primary, we avoid the few primaries whose pool-2 carriers are mostly
blocked. We can then finish the alias without a same-coordinate cap.
-/

open SimpleGraph Finset Filter Function Erdos713.Seq
open scoped Classical

noncomputable section
namespace Erdos713.Rich
namespace EmbedAux

section Choices
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℕ} (B : Net G T)

/-- Carriers of a primary label. -/
private def fiber (i : I) (a : V) : Finset V := B.R.filter fun p => B.z i 0 p = a

private def tests (h : I) : Finset (I × Fin 3) := univ.filter fun t => h ≠ t.1

private def blocked (h : I) (a : V) (F : Finset V) : Finset V :=
  F.biUnion fun v => (tests h).biUnion fun t =>
    B.R.filter fun p => B.z h 0 p = a ∧ B.z t.1 t.2 p = v

omit [Fintype V] in
private lemma card_blocked (h : I) (a : V) (F : Finset V) :
    (blocked B h a F).card ≤ F.card * (21 * T) := by
  have htest : (tests h).card ≤ 21 := by simpa [I] using card_le_univ (tests h)
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _v ∈ F, (tests h).card * T := by
      apply sum_le_sum
      intro v _
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _t ∈ tests h, T := sum_le_sum fun t ht =>
          B.cap h t.1 (mem_filter.mp ht).2 0 t.2 a v
        _ = _ := by simp
    _ ≤ _ := by simpa using Nat.mul_le_mul_left F.card (Nat.mul_le_mul_right T htest)

omit [Fintype V] in
/-- In a subset of one primary fiber, each forbidden tag-coordinate-pool
combination away from that fiber's coordinate costs at most `T` carriers. -/
private lemma chooseFresh (h : I) (a : V) (O F S : Finset V)
    (hS : S ⊆ fiber B h a)
    (hbig : (O.card : ℝ) + F.card * (21 * (T : ℝ)) < S.card) :
    ∃ p ∈ S, p ∉ O ∧ ∀ j : I, h ≠ j → ∀ k, B.z j k p ∉ F := by
  have bound : (O ∪ blocked B h a F).card ≤ O.card + F.card * (21 * T) :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_blocked B h a F) _)
  have hlt : O.card + F.card * (21 * T) < S.card := by exact_mod_cast hbig
  obtain ⟨p, hp, hn⟩ := exists_mem_notMem_of_card_lt_card (bound.trans_lt hlt)
  refine ⟨p, hp, fun h => hn (mem_union_left _ h), ?_⟩
  intro j hj k hk
  obtain ⟨hm, he⟩ := mem_filter.mp (hS hp)
  apply hn <| mem_union_right _ <| mem_biUnion.mpr ⟨_, hk, mem_biUnion.mpr ?_⟩
  exact ⟨(j,k), mem_filter.mpr ⟨mem_univ _, hj⟩, mem_filter.mpr ⟨hm, he, rfl⟩⟩

private def dirty (i : I) (F : Finset V) : Finset V := B.R.filter fun p => B.z i 2 p ∈ F

private def marked (i : I) (F : Finset V) (H : ℝ) : Finset V :=
  univ.filter fun a => H / 2 ≤ (((dirty B i F).filter fun p => B.z i 0 p = a).card : ℝ)

/-- `C` is the ratio of the degree ceiling to half the primary thickness. -/
private lemma card_marked (i : I) (F : Finset V) {C H : ℝ} (hH : 0 < H)
    (hdeg : ∀ v, ((nbr G v).card : ℝ) ≤ C * (H / 2)) :
    ((marked B i F H).card : ℝ) ≤ F.card * C := by
  let D := dirty B i F
  let A := marked B i F H
  have sub : D ⊆ F.biUnion (nbr G) := by
    intro p hp
    obtain ⟨hp, hf⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨_, hf, mem_nbr.mpr (B.corner_adj p hp i 2).symm⟩
  have bound : (D.card : ℝ) ≤ F.card * (C * (H / 2)) := calc
    _ ≤ ∑ v ∈ F, ((nbr G v).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _v ∈ F, C * (H / 2) := sum_le_sum fun v _ => hdeg v
    _ = _ := by simp [nsmul_eq_mul]
  have count := sum_card_fiberwise_eq_card_filter D A (B.z i 0)
  have hnat := count.le.trans (card_filter_le ..)
  apply le_of_mul_le_mul_right (a := H / 2) _ (by positivity)
  calc
    (A.card : ℝ) * (H / 2) = ∑ _a ∈ A, H / 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ a ∈ A, ((D.filter fun p => B.z i 0 p = a).card : ℝ) :=
      sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ ≤ D.card := by exact_mod_cast hnat
    _ ≤ _ := bound.trans_eq (by ring)

private def clean (i : I) (a : V) (F : Finset V) : Finset V :=
  (fiber B i a).filter fun p => B.z i 2 p ∉ F

private lemma card_clean (i : I) (a : V) (F : Finset V) {H : ℝ}
    (hthick : H ≤ ((fiber B i a).card : ℝ)) (ha : a ∉ marked B i F H) :
    H / 2 ≤ ((clean B i a F).card : ℝ) := by
  have hf : (((dirty B i F).filter fun p => B.z i 0 p = a).card : ℝ) < H / 2 :=
    lt_of_not_ge fun he => ha (mem_filter.mpr ⟨mem_univ _, he⟩)
  have he : (dirty B i F).filter (fun p => B.z i 0 p = a) =
      (fiber B i a).filter (fun p => B.z i 2 p ∈ F) := by
    ext p
    simp only [dirty, fiber, mem_filter]; tauto
  rw [he] at hf
  have split : ((((fiber B i a).filter fun p => B.z i 2 p ∈ F).card : ℝ) +
      (clean B i a F).card) = (fiber B i a).card := by
    exact_mod_cast (fiber B i a).card_filter_add_card_filter_not (fun p => B.z i 2 p ∈ F)
  linarith

end Choices

open Erdos713.Alias (Point Line)

/- Each line belongs to the first corner at which it is reserved. Slot 0
is `x`, slot 1 is `y`, and slot 2 is `b`. The transmitter of a path row is
reserved at the parent, not claimed again at the child. -/

private def owner : Line → I
  | .w i | .s i | .t i | .r i _ | .u i => i
  | .row j _ => Alias.parent j

private def slot : Line → Fin 3
  | .w _ | .s _ | .row _ _ => 0
  | .t _ | .u _ => 1
  | .r _ _ => 2

private def other (i : I) : I := if i = 0 then 1 else 0

private def coord : Line → I
  | .w i | .s i | .t i | .r i _ => i
  | .u i => other i
  | .row j _ => Alias.anchor j

private def tone : Line → Fin 3
  | .w _ | .u _ => 0
  | .s _ => 1
  | .t _ => 2
  | .r _ d => if d = 0 then 1 else 2
  | .row j d => if 6 ≤ j.val then (if d = 0 then 1 else 2) else (if d = 0 then 0 else 1)

-- At Z, use X as an unused dummy incoming coordinate for the very first choice.
private def incoming : I → I := ![4,2,0,6,1,3,0]
private def prevRole : I → I := ![3,0,2,2,6,1,5]

private lemma inc_ne : ∀ i, incoming i ≠ i := by decide
private lemma other_ne : ∀ i, other i ≠ i := by decide
private lemma x_off_incoming : ∀ l, slot l = 0 → incoming (owner l) ≠ coord l := by decide
private lemma x_no_two : ∀ l, slot l = 0 → coord l = owner l → tone l ≠ 2 := by decide
private lemma y_key : ∀ l, slot l = 1 → (coord l = owner l ∧ tone l = 2) ∨
    (coord l = other (owner l) ∧ tone l = 0) := by decide
private lemma b_coord : ∀ l, slot l = 2 → coord l = owner l := by decide
set_option maxRecDepth 8000 in
private lemma unique_key : ∀ l m, owner l = owner m → slot l = slot m →
    coord l = coord m → tone l = tone m → l = m := by decide
private lemma three : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide

private def tag {V : Type*} {G : SimpleGraph V} {T : ℕ} (B : Net G T) (p : V) (l : Line) :=
  B.z (coord l) (tone l) p

private def claims (i : I) (k : Fin 3) : Finset Line := univ.filter fun l => owner l = i ∧ slot l = k

section Stages
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℕ} (B : Net G T)

private def stamps (p : V) (i : I) (k : Fin 3) : Finset V := (claims i k).image (tag B p)

omit [Fintype V] in
private lemma mem_stamps (p : V) {i k l} (hi : owner l = i) (hk : slot l = k) :
    tag B p l ∈ stamps B p i k := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hi, hk⟩)

omit [Fintype V] in
private lemma card_stamps (p : V) (i k) : (stamps B p i k).card ≤ 58 :=
  card_image_le.trans ((card_le_univ _).trans (by decide : Fintype.card Line ≤ 58))

private structure Ready (C H : ℝ) : Prop where
  ratio : 0 ≤ C
  pos : 0 < H
  deg : ∀ v, ((nbr G v).card : ℝ) ≤ C * (H / 2)
  thick : ∀ i p, p ∈ B.R → H ≤ ((fiber B i (B.z i 0 p)).card : ℝ)
  room : 25 + (200 * (1 + C)) * (21 * (T : ℝ)) < H / 2

private structure Step (i : I) (p : V) (O F : Finset V) where
  g : Fin 3 → V
  mem : ∀ k, g k ∈ B.R
  fresh : ∀ k, g k ∉ O
  inj : Injective g
  link : B.z (incoming i) 0 (g 0) = B.z (incoming i) 0 p
  w : B.z i 0 (g 1) = B.z i 0 (g 0)
  u : B.z (other i) 0 (g 2) = B.z (other i) 0 (g 1)
  freshL : ∀ l, owner l = i → tag B (g (slot l)) l ∉ F
  injL : ∀ l m, owner l = i → owner m = i → tag B (g (slot l)) l = tag B (g (slot m)) m → l = m

omit [Fintype V] in
private lemma inj_three {x y b : V} (hy : y ≠ x) (hb : b ≠ x) (hby : b ≠ y) :
    Injective (![x,y,b] : Fin 3 → V) := by
  intro k l he
  fin_cases k <;> fin_cases l <;> simp_all

/-- Finish a whole alias, claiming all lines it owns, while preserving the
incoming primary chosen at its parent. -/
private lemma chooseStep {C H : ℝ} (R : Ready B C H) (i : I) {p : V} (hp : p ∈ B.R)
    (O F : Finset V) (hO : O.card ≤ 21) (hF : F.card ≤ 58) : Nonempty (Step B i p O F) := by
  have budget {P K : Finset V} (hp : P.card ≤ 25) (hk : (K.card : ℝ) ≤ 200 * (1 + C)) :
      (P.card : ℝ) + K.card * (21 * (T : ℝ)) < H / 2 :=
    (add_le_add (by exact_mod_cast hp) (mul_le_mul_of_nonneg_right hk (by positivity))).trans_lt R.room
  have small {K : Finset V} (hk : K.card ≤ 200) : (K.card : ℝ) ≤ 200 * (1 + C) := by
    have := R.ratio
    have : (K.card : ℝ) ≤ 200 := by exact_mod_cast hk
    linarith
  let K := F ∪ marked B i F H
  have hK : (K.card : ℝ) ≤ 200 * (1 + C) := calc
    _ ≤ (F.card : ℝ) + (marked B i F H).card := by exact_mod_cast card_union_le ..
    _ ≤ F.card + F.card * C := add_le_add le_rfl (card_marked B i F R.pos R.deg)
    _ = F.card * (1 + C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show F.card ≤ 200 by omega))
      (by linarith [R.ratio])
  have half : H / 2 ≤ H := by linarith [R.pos]
  obtain ⟨x, hx, hxO, hxf⟩ := chooseFresh B (incoming i) (B.z (incoming i) 0 p) O K _
    Subset.rfl ((budget (by omega) hK).trans_le (half.trans (R.thick _ _ hp)))
  obtain ⟨hxR, hxin⟩ := mem_filter.mp hx
  have xFresh (l : Line) (hi : owner l = i) (hk : slot l = 0) : tag B x l ∉ F :=
    fun h => hxf _ (hi ▸ x_off_incoming l hk) _ (mem_union_left _ h)
  have hm : B.z i 0 x ∉ marked B i F H := fun h => hxf _ (inc_ne i) 0 (mem_union_right _ h)
  let Fx := F ∪ stamps B x i 0
  let Ox := insert x O
  have hFx : Fx.card ≤ 116 := (card_union_le ..).trans (by have := card_stamps B x i 0; omega)
  have hOx : Ox.card ≤ 22 := (card_insert_le ..).trans (by omega)
  obtain ⟨y, hy, hyO, hyf⟩ := chooseFresh B i (B.z i 0 x) Ox Fx _ (filter_subset ..)
    ((budget (by omega) (small (by omega))).trans_le (card_clean B i _ F (R.thick i x hxR) hm))
  obtain ⟨hyfib, hy2⟩ := mem_filter.mp hy
  obtain ⟨hyR, hyw⟩ := mem_filter.mp hyfib
  have hy2x : B.z i 2 y ∉ Fx := by
    intro h
    obtain hof | hstamp := mem_union.mp h
    · exact hy2 hof
    · obtain ⟨l, hl, he⟩ := mem_image.mp hstamp
      obtain ⟨hi, hk⟩ := (mem_filter.mp hl).2
      obtain ⟨hc, ht⟩ := B.pool x hxR y hyR _ _ _ _ he
      exact x_no_two l hk (hc.trans hi.symm) ht
  have yFresh (l : Line) (hi : owner l = i) (hk : slot l = 1) : tag B y l ∉ Fx := by
    obtain ⟨hc, ht⟩ | ⟨hc, ht⟩ := y_key l hk
    · simpa only [tag, hc, hi, ht] using hy2x
    · simpa only [tag, hc, hi, ht] using hyf (other i) (other_ne i).symm 0
  let Fy := Fx ∪ stamps B y i 1
  let Oy := insert y Ox
  have hFy : Fy.card ≤ 174 := (card_union_le ..).trans (by have := card_stamps B y i 1; omega)
  have hOy : Oy.card ≤ 23 := (card_insert_le ..).trans (by omega)
  obtain ⟨b, hb, hbO, hbf⟩ := chooseFresh B (other i) (B.z (other i) 0 y) Oy Fy _
    Subset.rfl ((budget (by omega) (small (by omega))).trans_le (half.trans (R.thick _ _ hyR)))
  obtain ⟨hbR, hbu⟩ := mem_filter.mp hb
  have bFresh (l : Line) (hi : owner l = i) (hk : slot l = 2) : tag B b l ∉ Fy := by
    simpa only [tag, b_coord l hk, hi] using hbf i (other_ne i) (tone l)
  let g : Fin 3 → V := ![x,y,b]
  have gm : ∀ k, g k ∈ B.R := by intro k; fin_cases k <;> assumption
  have gf : ∀ k, g k ∉ O := by
    simp only [Oy, Ox, mem_insert, not_or] at hbO hyO
    intro k; fin_cases k
    exacts [hxO, hyO.2, hbO.2.2]
  have gi : Injective g := by
    simp only [Oy, Ox, mem_insert, not_or] at hbO hyO
    exact inj_three hyO.1 hbO.2.1 hbO.1
  have lineFresh (l : Line) (hi : owner l = i) : tag B (g (slot l)) l ∉ F := by
    obtain h | h | h := three (slot l) <;> rw [h]
    · exact xFresh l hi h
    · exact fun he => yFresh l hi h (mem_union_left _ he)
    · exact fun he => bFresh l hi h (mem_union_left _ (mem_union_left _ he))
  have noCollision {l m : Line} (hl : owner l = i) (hm : owner m = i)
      (hs : slot l < slot m) : tag B (g (slot l)) l ≠ tag B (g (slot m)) m := by
    intro he
    obtain h | h | h := three (slot m)
    · omega
    · have h' : slot l = 0 := by omega
      rw [h', h] at he
      change tag B x l = tag B y m at he
      apply yFresh m hm h
      rw [← he]
      exact mem_union_right _ (mem_stamps B x hl h')
    · apply bFresh m hm h
      obtain h' | h' | h' := three (slot l) <;> rw [h', h] at he
      · change tag B x l = tag B b m at he
        rw [← he]; exact mem_union_left _ (mem_union_right _ (mem_stamps B x hl h'))
      · change tag B y l = tag B b m at he
        rw [← he]; exact mem_union_right _ (mem_stamps B y hl h')
      · omega
  refine ⟨⟨g, gm, gf, gi, hxin, hyw, hbu, lineFresh, ?_⟩⟩
  intro l m hl hm he
  obtain hs | hs | hs := lt_trichotomy (slot l) (slot m)
  · exact (noCollision hl hm hs he).elim
  · obtain ⟨hc, hk⟩ := B.pool _ (gm _) _ (gm _) _ _ _ _ he
    exact unique_key l m (hl.trans hm.symm) hs hc hk
  · exact (noCollision hm hl hs he.symm).elim

private def lineVal (f : I → Fin 3 → V) (l : Line) := tag B (f (owner l) (slot l)) l

/-- An assignment on the roles in `A`. The entries outside `A` are harmless
placeholders in `R`. The parent of every placed nonroot role is already placed. -/
private structure Placed (A : Finset I) where
  f : I → Fin 3 → V
  mem : ∀ i k, f i k ∈ B.R
  inj : ∀ {i j}, i ∈ A → j ∈ A → ∀ {k l}, f i k = f j l → i = j ∧ k = l
  injL : ∀ {l m}, owner l ∈ A → owner m ∈ A → lineVal B f l = lineVal B f m → l = m
  link : ∀ i ∈ A, i ≠ 2 → prevRole i ∈ A ∧
    B.z (incoming i) 0 (f i 0) = B.z (incoming i) 0 (f (prevRole i) 0)
  w : ∀ i ∈ A, B.z i 0 (f i 1) = B.z i 0 (f i 0)
  u : ∀ i ∈ A, B.z (other i) 0 (f i 2) = B.z (other i) 0 (f i 1)

private def blank {p : V} (hp : p ∈ B.R) : Placed B ∅ := by
  refine ⟨fun _ _ => p, fun _ _ => hp, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma placeNext {C H : ℝ} (R : Ready B C H) {A : Finset I} (U : Placed B A)
    (i : I) (hi : i ∉ A) (hp : i ≠ 2 → prevRole i ∈ A) : Nonempty (Placed B (insert i A)) := by
  let O := (A.product (univ : Finset (Fin 3))).image fun t => U.f t.1 t.2
  let F := (univ.filter fun l => owner l ∈ A).image (lineVal B U.f)
  have hO : O.card ≤ 21 := card_image_le.trans ((card_le_univ _).trans
    (by decide : Fintype.card (I × Fin 3) ≤ 21))
  have hF : F.card ≤ 58 := card_image_le.trans ((card_le_univ _).trans
    (by decide : Fintype.card Line ≤ 58))
  have memO {j : I} (hj : j ∈ A) (d : Fin 3) : U.f j d ∈ O :=
    mem_image.mpr ⟨(j,d), mem_product.mpr ⟨hj, mem_univ _⟩, rfl⟩
  have memF {l : Line} (hl : owner l ∈ A) : lineVal B U.f l ∈ F :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hl⟩)
  obtain ⟨S⟩ := chooseStep B R i (U.mem (prevRole i) 0) O F hO hF
  let f (j : I) := if j = i then S.g else U.f j
  have fn : f i = S.g := if_pos rfl
  have fo {j} (hj : j ∈ A) : f j = U.f j := if_neg (fun he : j = i => hi (he ▸ hj))
  have ln {l : Line} (hl : owner l = i) : lineVal B f l = tag B (S.g (slot l)) l := by
    rw [lineVal, hl, fn]
  have lo {l : Line} (hl : owner l ∈ A) : lineVal B f l = lineVal B U.f l := by
    dsimp only [lineVal]; rw [fo hl]
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j d; by_cases h : j = i
    · rw [h, fn]; exact S.mem _
    · simpa only [f, if_neg h] using U.mem j d
  · intro j j' hj hj' k k' he
    obtain hn | ho := mem_insert.mp hj <;> obtain hn' | ho' := mem_insert.mp hj'
    · rw [hn, hn', fn] at he
      exact ⟨hn.trans hn'.symm, S.inj he⟩
    · rw [hn, fn, fo ho'] at he
      exact (S.fresh k (he.symm ▸ memO ho' k')).elim
    · rw [hn', fn, fo ho] at he
      exact (S.fresh k' (he ▸ memO ho k)).elim
    · rw [fo ho, fo ho'] at he; exact U.inj ho ho' he
  · intro l m hl hm he
    obtain hn | ho := mem_insert.mp hl <;> obtain hn' | ho' := mem_insert.mp hm
    · rw [ln hn, ln hn'] at he; exact S.injL l m hn hn' he
    · rw [ln hn, lo ho'] at he; exact (S.freshL l hn (he.symm ▸ memF ho')).elim
    · rw [ln hn', lo ho] at he; exact (S.freshL m hn' (he ▸ memF ho)).elim
    · rw [lo ho, lo ho'] at he; exact U.injL ho ho' he
  · intro j hj hne
    obtain hn | ho := mem_insert.mp hj
    · subst j
      exact ⟨mem_insert_of_mem (hp hne), by rw [fn, fo (hp hne)]; exact S.link⟩
    · obtain ⟨hprev, hlink⟩ := U.link j ho hne
      exact ⟨mem_insert_of_mem hprev, by rw [fo ho, fo hprev]; exact hlink⟩
  · intro j hj
    obtain hn | ho := mem_insert.mp hj
    · subst j; rw [fn]; exact S.w
    · rw [fo ho]; exact U.w j ho
  · intro j hj
    obtain hn | ho := mem_insert.mp hj
    · subst j; rw [fn]; exact S.u
    · rw [fo ho]; exact U.u j ho

/-- Z, A, X, Y, C, E, B. Only the root has no actual predecessor. -/
private lemma layout {C H : ℝ} (R : Ready B C H) (hR : B.R.Nonempty) :
    Nonempty (Placed B univ) := by
  obtain ⟨p, hp⟩ := hR
  obtain ⟨Z⟩ := placeNext B R (blank B hp) 2 (by decide) (by decide)
  obtain ⟨A⟩ := placeNext B R Z 3 (by decide) (by decide)
  obtain ⟨X⟩ := placeNext B R A 0 (by decide) (by decide)
  obtain ⟨Y⟩ := placeNext B R X 1 (by decide) (by decide)
  obtain ⟨C'⟩ := placeNext B R Y 5 (by decide) (by decide)
  obtain ⟨E⟩ := placeNext B R C' 6 (by decide) (by decide)
  obtain ⟨B'⟩ := placeNext B R E 4 (by decide) (by decide)
  have all_roles : insert (4 : I) (insert 6 (insert 5 (insert 1 (insert 0 (insert 3 (insert 2 ∅)))))) = (univ : Finset I) := by decide
  rw [← all_roles]; exact ⟨B'⟩

private def pointKey : Point → I ⊕ (I × Fin 3)
  | .a i => .inl i
  | .x i => .inr (i,0)
  | .y i => .inr (i,1)
  | .b i => .inr (i,2)

private lemma key_point_inj : Injective pointKey := by decide

private lemma child_table : ∀ j i, Alias.child j = some i → i ≠ 2 ∧
    prevRole i = Alias.parent j ∧ incoming i = Alias.anchor j ∧ tone (.row j 0) = 0 := by decide

/-- All flags are interpreted on actual vertices, including the flags at the
second carrier of a shared primary. Anchor/tag/corner separation also holds
on actual vertices, so this is an ordinary graph copy. -/
private def assembled (U : Placed B univ) : Alias.H.Copy G := by
  let corners (t : I × Fin 3) := U.f t.1 t.2
  let points := Sum.elim (B.a : I → V) corners
  let P := points ∘ pointKey
  let L := lineVal B U.f
  have hc : Injective corners := by
    rintro ⟨i,d⟩ ⟨j,e⟩ he
    obtain ⟨rfl,rfl⟩ := U.inj (i := i) (j := j) (k := d) (l := e) (mem_univ _) (mem_univ _) he
    rfl
  have hpts : Injective points := Sum.elim_injective.mpr
    ⟨B.a.injective, hc, fun i t => (B.point_ne _ (U.mem t.1 t.2) i).symm⟩
  have ha (l : Line) : G.Adj (B.a (coord l)) (L l) := B.anchor_adj _ (U.mem _ _) _ _
  have hown (l : Line) : G.Adj (U.f (owner l) (slot l)) (L l) := B.corner_adj _ (U.mem _ _) _ _
  refine Alias.copyOfFlags P L (hpts.comp key_point_inj)
    (fun l m he => U.injL (mem_univ _) (mem_univ _) he) ?_ ?_
  · intro p l
    have hn : L l ∉ B.R := B.tag_ne_R _ (U.mem _ _) _ _
    have sep (i d) : U.f i d ≠ L l := fun he => hn (he ▸ U.mem i d)
    cases p with
    | a i => exact (B.tag_ne_a _ (U.mem _ _) _ i _).symm
    | x i => exact sep i 0
    | y i => exact sep i 1
    | b i => exact sep i 2
  · intro p l h
    cases l with
    | w i =>
      obtain rfl | rfl | rfl := (Alias.flag_w p i).mp h
      · exact ha (.w i)
      · exact hown (.w i)
      · change G.Adj (U.f i 1) (B.z i 0 (U.f i 0))
        rw [← U.w i (mem_univ _)]; exact B.corner_adj _ (U.mem _ _) _ _
    | s i =>
      obtain rfl | rfl := (Alias.flag_s p i).mp h
      · exact ha (.s i)
      · exact hown (.s i)
    | t i =>
      obtain rfl | rfl := (Alias.flag_t p i).mp h
      · exact ha (.t i)
      · exact hown (.t i)
    | r i d =>
      obtain rfl | rfl := (Alias.flag_r p i d).mp h
      · exact ha (.r i d)
      · exact hown (.r i d)
    | u i =>
      obtain rfl | rfl := (Alias.flag_u p i).mp h
      · exact hown (.u i)
      · change G.Adj (U.f i 2) (B.z (other i) 0 (U.f i 1))
        rw [← U.u i (mem_univ _)]; exact B.corner_adj _ (U.mem _ _) _ _
    | row j d =>
      obtain rfl | rfl | ⟨rfl, i, hi, rfl⟩ := (Alias.flag_row p j d).mp h
      · exact ha (.row j d)
      · exact hown (.row j d)
      · obtain ⟨hne, hp, hc, ht⟩ := child_table j i hi
        have he := (U.link i (mem_univ _) hne).2
        rw [hp, hc] at he
        change G.Adj (U.f i 0) (B.z (Alias.anchor j) (tone (.row j 0)) (U.f (Alias.parent j) 0))
        rw [ht, ← he]; exact B.corner_adj _ (U.mem _ _) _ _

end Stages

private lemma eventually_room {τ : ℝ} (hτ : 0 < τ) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K < τ * Real.sqrt n / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (K + 1) / τ)^2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs : 2 * (K + 1) / τ ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (hN.le.trans (by exact_mod_cast hn))
  linarith only [(div_le_iff₀ hτ).mp hs]

end EmbedAux

open EmbedAux in
/-- A nonempty net with thick primary fibers in a capped host contains an
ordinary, jointly injective copy of the full alias graph. The threshold is
uniform in the host and the net. -/
theorem embedding {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (T : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (B : Net G T),
      (∀ x, ((Seq.nbr G x).card : ℝ) ≤ M * Real.sqrt n) → B.R.Nonempty →
      (∀ i p, p ∈ B.R → τ * Real.sqrt n ≤ ((B.R.filter fun x => B.z i 0 x = B.z i 0 p).card : ℝ)) →
      Nonempty (Alias.H.Copy G) := by
  let C := 2 * M / τ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [eventually_room hτ (25 + (200 * (1 + C)) * (21 * (T : ℝ)))] with n hroom
  intro G B hdeg hR hthick
  have hpos : 0 < τ * Real.sqrt n := by
    have h : 0 ≤ (200 * (1 + C)) * (21 * (T : ℝ)) := by positivity
    linarith only [hroom, h]
  have hscale : M * Real.sqrt n = C * (τ * Real.sqrt n / 2) := by
    dsimp [C]; field_simp [hτ.ne']
  have R : Ready B C (τ * Real.sqrt n) := by
    refine ⟨hC, hpos, fun v => (hdeg v).trans_eq hscale, ?_, hroom⟩
    intro i p hp
    unfold fiber
    convert hthick i p hp using 3
    exact filter_congr_decidable _ _ _
  obtain ⟨U⟩ := layout B R hR
  exact ⟨assembled B U⟩

end Erdos713.Rich

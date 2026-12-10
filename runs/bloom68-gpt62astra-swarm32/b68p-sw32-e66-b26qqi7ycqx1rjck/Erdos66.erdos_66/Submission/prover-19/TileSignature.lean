import Submission.TileData
import Submission.Signature30
import Submission.DigitDP

/-! # Compressed carry profiles of common-active physical tiles

`Tile.sameActiveSlot` uses exactly the digits of a requested whole label, including both guards.
`sameActiveCode` encodes an arbitrary natural target once, independently of the label queries.
`sameActiveRow_le` bounds the sum over outgoing carries. Only `Good.rawRoots` and
`Good.lightRoots` enter the proofs; neither prime modulus nor distinct fine tags within a raw
class are needed. -/

namespace Erdos66.Roll.Tile
open Finset
noncomputable section
variable (t : Tile)

/-- Only points with an actual tag are used as the parameter type of the codec. -/
abbrev Point := ↥t.points

private theorem tag_point (a : t.Point) : t.tag a.val = some ((t.tag a.val).getD 0) := by
  have h := (mem_filter.mp a.property).2
  cases he : t.tag a.val with
  | none => simp [he] at h
  | some l => simp

/-- The fine label is the whole unbuffered tag, not a second independent choice of colour. -/
def pointCodec : Signature.Codec t.Point (Fin t.K) (Fin t.H) t.p where
  payload := Subtype.val
  hash a := ⟨(t.tag a.val).getD 0, t.tag_lt _ _ (t.tag_point a)⟩
  palette a := ⟨t.rawAt a.val, t.raw_lt _ (t.tag_lt _ _ (t.tag_point a))⟩

private theorem pointCodec_inj : Signature.FiberInj t.pointCodec :=
  fun _ _ _ h => Subtype.ext h

/-- Translate the two binary incoming carries into the additive payload group. -/
private def bitPair (b : Signature.Bits) : Fin t.p × Fin t.p :=
  (⟨b.1.val,b.1.isLt.trans_le t.hp⟩,⟨b.2.val,b.2.isLt.trans_le t.hp⟩)

private theorem raw_spec {u : Fin t.K × Fin t.K} {n : Fin t.p × Fin t.p}
    {b : Signature.Bits} {ab : t.Point × t.Point}
    (hab : ab ∈ Signature.raw t.pointCodec t.pointCodec u n b) :
    t.rawAt ab.1.val = u.1.val ∧ t.rawAt ab.2.val = u.2.val ∧
      ab.2.val = n - t.bitPair b - ab.1.val := by
  classical
  let : NeZero t.p := ⟨t.ppos.ne'⟩
  simp only [Signature.raw, mem_filter, mem_univ, true_and] at hab
  obtain ⟨hu,hx,hy⟩ := hab
  refine ⟨congrArg (fun z : Fin t.K × Fin t.K => z.1.val) hu,
          congrArg (fun z : Fin t.K × Fin t.K => z.2.val) hu, ?_⟩
  have he : ab.1.val + ab.2.val + t.bitPair b = n := by
    apply Prod.ext <;> apply Fin.ext
    · simpa only [Prod.fst_add, Fin.val_add, Nat.mod_add_mod, bitPair, pointCodec] using hx
    · simpa only [Prod.snd_add, Fin.val_add, Nat.mod_add_mod, bitPair, pointCodec] using hy
  rw [← he]; abel

/-- Any subtable of `raw` injects into the one-variable cyclic count of TileData:
for a prescribed left point both coordinates of the right point are forced. -/
private theorem card_le_pairs_of_raw {u : Fin t.K × Fin t.K} {n : Fin t.p × Fin t.p}
    {b : Signature.Bits} {S : Finset (t.Point × t.Point)}
    (hS : S ⊆ Signature.raw t.pointCodec t.pointCodec u n b)
    (A B : Finset (Fin t.p × Fin t.p))
    (hAB : ∀ z ∈ S, z.1.val ∈ A ∧ z.2.val ∈ B) :
    S.card ≤ t.pairs A B (n - t.bitPair b) := by
  classical
  apply card_le_card_of_injOn (fun z : t.Point × t.Point => z.1.val)
  · intro z hz
    exact mem_filter.mpr ⟨(hAB z hz).1, (t.raw_spec (hS hz)).2.2 ▸ (hAB z hz).2⟩
  · intro z hz w hw h
    change z.1.val = w.1.val at h
    refine Prod.ext (Subtype.ext h) (Subtype.ext ?_)
    rw [(t.raw_spec (hS hz)).2.2, (t.raw_spec (hS hw)).2.2, h]

/-- Width two for *all* incoming carry pairs, from just the ordinary cyclic raw-root law. -/
theorem raw_card_le_two {err : ℝ} (hg : t.Good err) (u : Fin t.K × Fin t.K)
    (n : Fin t.p × Fin t.p) (b : Signature.Bits) :
    (Signature.raw t.pointCodec t.pointCodec u n b).card ≤ 2 := by
  refine le_trans (t.card_le_pairs_of_raw (fun _ h => h) (t.rawSet u.1) (t.rawSet u.2) ?_)
    (hg.rawRoots ..)
  intro z hz
  have h := t.raw_spec hz
  exact ⟨mem_filter.mpr ⟨z.1.property,h.1⟩,mem_filter.mpr ⟨z.2.property,h.2.1⟩⟩

private theorem fine_mem {a : t.Point} {h : Fin t.H} (ha : t.pointCodec.hash a = h) :
    a.val ∈ t.refineSet h.val := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  exact (t.tag_point a).trans (congrArg some (congrArg Fin.val ha))

open scoped Classical in
/-- The stronger bound is required only after the two tagged fibres and distinct
raw labels have been specified; no all-raw-pairs injectivity is used. -/
private theorem fine_card_le_one {err : ℝ} (hg : t.Good err) (u : Fin t.K × Fin t.K)
    (h : Fin t.H × Fin t.H) (hne : t.raw h.1.val ≠ t.raw h.2.val)
    (n : Fin t.p × Fin t.p) (b : Signature.Bits) :
    ((Signature.raw t.pointCodec t.pointCodec u n b).filter (fun z =>
      (t.pointCodec.hash z.1, t.pointCodec.hash z.2) = h)).card ≤ 1 := by
  classical
  refine le_trans (t.card_le_pairs_of_raw (filter_subset _ _) (t.refineSet h.1) (t.refineSet h.2) ?_)
    (hg.lightRoots _ _ _ hne)
  intro z hz
  have he := (mem_filter.mp hz).2
  exact ⟨t.fine_mem (congrArg Prod.fst he), t.fine_mem (congrArg Prod.snd he)⟩

/-- The numeric whole-tag code stores the two guards *after* the unbuffered label. -/
def wholeFine (u : ℕ) : ℕ := u / t.s / t.s

def wholeRaw (u : ℕ) : ℕ := t.raw (t.wholeFine u)

def labelGuards (u : ℕ) : Signature.Guard t.s :=
  (⟨u/t.s % t.s, Nat.mod_lt _ t.spos⟩,⟨u%t.s,Nat.mod_lt _ t.spos⟩)

def digitGuards (d : ℕ) : Signature.Guard t.s :=
  (⟨t.guardX d, Nat.mod_lt _ t.spos⟩,⟨t.guardY d, Nat.mod_lt _ t.spos⟩)

private theorem decode_packLabel (l : ℕ) (g : Signature.Guard t.s) :
    t.wholeFine (t.packLabel l g.1 g.2) = l ∧ t.labelGuards (t.packLabel l g.1 g.2) = g := by
  have div (a : ℕ) (x : Fin t.s) : (a*t.s+x.val)/t.s = a := by
    rw [Nat.mul_comm, Nat.mul_add_div t.spos, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
  have mod' (a : ℕ) (x : Fin t.s) : (a*t.s+x.val)%t.s = x.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
  simp [wholeFine,labelGuards,packLabel,div,mod']

private theorem packLabel_decode (u : ℕ) :
    t.packLabel (t.wholeFine u) (t.labelGuards u).1 (t.labelGuards u).2 = u := by
  simp only [packLabel,wholeFine,labelGuards]
  calc
    _ = (u / t.s) * t.s + u % t.s := by
      congr 1
      rw [show u / t.s / t.s * t.s + u / t.s % t.s = u / t.s from by
        simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div (u/t.s) t.s]
    _ = _ := by simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div u t.s

/-- Reading a whole label is equivalent to reading the exact tag and the two actual guards. -/
theorem wholeTag_eq_some_iff (d u : ℕ) : t.wholeTag d = some u ↔
    t.tag (t.payload d) = some (t.wholeFine u) ∧ t.digitGuards d = t.labelGuards u := by
  constructor
  · intro hd
    obtain ⟨l, hl, hp⟩ := Option.map_eq_some_iff.mp hd
    have h : t.packLabel l (t.digitGuards d).1 (t.digitGuards d).2 = u := hp
    rw [← h]
    obtain ⟨hf,hg⟩ := t.decode_packLabel l (t.digitGuards d)
    exact ⟨hf.symm ▸ hl, hg.symm⟩
  · rintro ⟨hl,hg⟩
    refine Option.map_eq_some_iff.mpr ⟨_,hl,?_⟩
    change t.packLabel (t.wholeFine u) (t.digitGuards d).1.val (t.digitGuards d).2.val = u
    rw [hg, t.packLabel_decode]

/-- The decoded raw label agrees with the actual payload's raw class on every supported digit. -/
theorem wholeRaw_eq_rawAt {d u : ℕ} (h : t.wholeTag d = some u) :
    t.wholeRaw u = t.rawAt (t.payload d) := by
  rw [rawAt, ((t.wholeTag_eq_some_iff d u).mp h).1]; rfl

private theorem radix_eq_base : t.radix = Signature.base t.p t.s := by
  simp [radix,Signature.base,pow_two]

/-- Parse an arbitrary natural target, not just a target already known to lie below the radix. -/
def digitWord (d : ℕ) : Signature.Word t.p t.s :=
  (((t.payload d).1, (t.digitGuards d).1), ((t.payload d).2, (t.digitGuards d).2))

private theorem val_digitWord (d : ℕ) : Signature.val (t.digitWord d) = d % t.radix := by
  simp only [digitWord, payload, digitGuards, guardX, guardY, Signature.val, radix, pow_two,
    Nat.mul_assoc, Nat.mod_mul, Nat.div_div_eq_div_mul]

private theorem digitWord_val (w : Signature.Word t.p t.s) :
    t.digitWord (Signature.val w) = w := by
  simp [digitWord, payload, digitGuards, guardX, guardY, Signature.val,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ t.ppos, Nat.add_mul_div_left _ _ t.spos,
    Nat.div_eq_of_lt w.1.1.isLt, Nat.div_eq_of_lt w.1.2.isLt, Nat.div_eq_of_lt w.2.1.isLt,
    Nat.mod_eq_of_lt w.1.1.isLt, Nat.mod_eq_of_lt w.1.2.isLt, Nat.mod_eq_of_lt w.2.1.isLt,
    Nat.mod_eq_of_lt w.2.2.isLt]

/-- Physical digit alphabet with one fixed whole label. -/
def wholeDigits (u : ℕ) : Finset (Fin t.radix) :=
  univ.filter fun d => t.wholeTag d.val = some u

@[simp] theorem mem_wholeDigits (u : ℕ) (d : Fin t.radix) :
    d ∈ t.wholeDigits u ↔ t.wholeTag d.val = some u := by simp [wholeDigits]

/-- The actual common-active slot for any family of pairs of whole labels. -/
def sameActiveSlot {κ : Type*} (L R : κ → ℕ) : DigitDP.Slot κ where
  r := t.radix
  hr := t.toSlot.pos
  left k := t.wholeDigits (L k)
  right k := t.wholeDigits (R k)

theorem wholeDigits_eq_empty_of_not_lt {u : ℕ} (hu : ¬ t.wholeFine u < t.H) : t.wholeDigits u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  exact hu (t.tag_lt _ _ ((t.wholeTag_eq_some_iff ..).mp ((t.mem_wholeDigits ..).mp hd)).1)

/-- Physical digits as naturals, for consumers using a filtered `range` instead of `Fin`. -/
theorem image_wholeDigits (u : ℕ) : (t.wholeDigits u).image Fin.val =
    (range t.radix).filter (fun d => t.wholeTag d = some u) := by
  ext d
  simp only [mem_image, mem_wholeDigits, mem_filter, mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.isLt, hx⟩
  · rintro ⟨hd, he⟩; exact ⟨⟨d,hd⟩, he, rfl⟩

private def tagIdx (u : ℕ) (h : t.wholeFine u < t.H) : Fin t.H := ⟨_,h⟩

private def rawIdx (u : ℕ) (h : t.wholeFine u < t.H) : Fin t.K :=
  ⟨_,t.raw_lt _ h⟩

private theorem payload_val_word (w : Signature.Word t.p t.s) :
    t.payload (Signature.val w) = (w.1.1,w.2.1) :=
  congrArg (fun z : Signature.Word t.p t.s => (z.1.1,z.2.1)) (t.digitWord_val w)

private theorem digitGuards_val_word (w : Signature.Word t.p t.s) :
    t.digitGuards (Signature.val w) = (w.1.2,w.2.2) :=
  congrArg (fun z : Signature.Word t.p t.s => (z.1.2,z.2.2)) (t.digitWord_val w)

/-- Exact identification of the codec image with the physical whole-tag filter. -/
private theorem codec_digits_eq (u : ℕ) (hu : t.wholeFine u < t.H) :
    Signature.digits t.pointCodec (t.rawIdx u hu) (t.tagIdx u hu) (t.labelGuards u) =
      univ.filter (fun d : Fin (Signature.base t.p t.s) => t.wholeTag d.val = some u) := by
  classical
  ext d
  simp only [Signature.digits, Signature.labels, mem_image, mem_filter, mem_univ, true_and,
    t.wholeTag_eq_some_iff]
  constructor
  · rintro ⟨a,⟨_,hf⟩,rfl⟩
    change t.tag (t.payload (Signature.val _)) = _ ∧ t.digitGuards (Signature.val _) = _
    rw [t.payload_val_word,t.digitGuards_val_word]
    exact ⟨(t.tag_point a).trans (congrArg some (congrArg Fin.val hf)),rfl⟩
  · rintro ⟨ht,hg⟩
    let a : t.Point := ⟨t.payload d.val, mem_filter.mpr ⟨mem_univ _,by simp [ht]⟩⟩
    have hf : t.pointCodec.hash a = t.tagIdx u hu := by
      apply Fin.ext; change (t.tag (t.payload d.val)).getD 0 = t.wholeFine u; rw [ht]; rfl
    refine ⟨a,⟨Fin.ext (congrArg t.raw (congrArg Fin.val hf)),hf⟩,Fin.ext ?_⟩
    have he : Signature.asWord t.pointCodec a (t.labelGuards u) = t.digitWord d.val := by
      rw [← hg]; rfl
    change Signature.val (Signature.asWord _ _ _) = d.val
    rw [he, t.val_digitWord, Nat.mod_eq_of_lt (t.radix_eq_base.symm ▸ d.isLt)]

variable {κ : Type*} (L R : κ → ℕ)

/-- Recognize the common-active slot of an existing DP by its membership laws, avoiding
any `Fin.cast` hypotheses on the caller. In particular the code transports along this equality. -/
theorem eq_sameActiveSlot_of_mem (S : DigitDP.Slot κ) (h : S.r = t.radix)
    (hL : ∀ k d, d ∈ S.left k ↔ t.wholeTag d.val = some (L k))
    (hR : ∀ k d, d ∈ S.right k ↔ t.wholeTag d.val = some (R k)) : S = t.sameActiveSlot L R := by
  cases S with
  | mk r hr left right =>
    change r = t.radix at h; subst r
    have hleft : left = (fun k => t.wholeDigits (L k)) := funext (fun k => Finset.ext
      (fun d => (hL k d).trans (t.mem_wholeDigits _ d).symm))
    have hright : right = (fun k => t.wholeDigits (R k)) := funext (fun k => Finset.ext
      (fun d => (hR k d).trans (t.mem_wholeDigits _ d).symm))
    subst left; subst right; rfl

/-- The actual `DigitDP.localWays` kernel equals the guarded codec count, for all targets. -/
private theorem ways_eq_pairCount (n : ℕ) (k : κ) (hl : t.wholeFine (L k) < t.H)
    (hr : t.wholeFine (R k) < t.H) (c o : Fin 2) :
    DigitDP.localWays (t.sameActiveSlot L R) n k c o =
      Signature.pairCount t.pointCodec t.pointCodec (t.digitWord n)
        (t.rawIdx (L k) hl,t.rawIdx (R k) hr) (t.tagIdx (L k) hl,t.tagIdx (R k) hr)
        (t.labelGuards (L k),t.labelGuards (R k)) c o := by
  classical
  rw [DigitDP.localWays_eq_card, Signature.pairCount_eq_digits _ _ t.pointCodec_inj t.pointCodec_inj]
  simp only [t.codec_digits_eq, sameActiveSlot, wholeDigits, val_digitWord]
  let count (q : ℕ) := (((univ.filter (fun d : Fin q => t.wholeTag d.val = some (L k))) ×ˢ
      (univ.filter (fun d : Fin q => t.wholeTag d.val = some (R k)))).filter (fun ab =>
        ab.1.val + ab.2.val + c.val = n % t.radix + q * o.val)).card
  exact congrArg count t.radix_eq_base

/-- Uniform cap after summing both outgoing carries. Unequal *raw* labels are tested
only after undoing both packed guard digits. Infeasible labels have zero weight. -/
theorem sameActiveRow_le {err : ℝ} (hg : t.Good err) (n : ℕ) (k : κ) (c : Fin 2) :
    (∑ o : Fin 2, DigitDP.localWays (t.sameActiveSlot L R) n k c o) ≤
      if t.wholeRaw (L k) ≠ t.wholeRaw (R k) then 1 else 2 := by
  classical
  by_cases hl : t.wholeFine (L k) < t.H
  · by_cases hr : t.wholeFine (R k) < t.H
    · simp only [t.ways_eq_pairCount L R n k hl hr]
      apply Signature.row_sum_le _ _ t.hs
      intro n'
      rw [filter_congr_decidable _ _ _]
      split
      · exact t.fine_card_le_one hg (t.rawIdx (L k) hl,t.rawIdx (R k) hr)
          (t.tagIdx (L k) hl,t.tagIdx (R k) hr) (by assumption) n' (0,0)
      · exact (@card_filter_le _ _ _ _).trans (t.raw_card_le_two hg ..)
    · simp [DigitDP.localWays_eq_card, sameActiveSlot, t.wholeDigits_eq_empty_of_not_lt hr]
  · simp [DigitDP.localWays_eq_card, sameActiveSlot, t.wholeDigits_eq_empty_of_not_lt hl]

theorem sameActiveRow_le_two {err : ℝ} (hg : t.Good err) (n : ℕ) (k : κ) (c : Fin 2) :
    (∑ o : Fin 2, DigitDP.localWays (t.sameActiveSlot L R) n k c o) ≤ 2 := by
  refine (t.sameActiveRow_le L R hg n k c).trans ?_
  split <;> decide

theorem sameActiveRow_le_one {err : ℝ} (hg : t.Good err) (n : ℕ) (k : κ) (c : Fin 2)
    (hne : t.wholeRaw (L k) ≠ t.wholeRaw (R k)) :
    (∑ o : Fin 2, DigitDP.localWays (t.sameActiveSlot L R) n k c o) ≤ 1 := by
  simpa only [if_pos hne] using t.sameActiveRow_le L R hg n k c

/-- Equivalent cyclic formulation on physical digits (the target is allowed to exceed the radix). -/
theorem wholeDigits_modRow_le {err : ℝ} (hg : t.Good err) (l r n : ℕ) (c : Fin 2) :
    (((t.wholeDigits l) ×ˢ (t.wholeDigits r)).filter (fun ab =>
      ab.1.val + ab.2.val + c.val ≡ n [MOD t.radix])).card ≤
      if t.wholeRaw l ≠ t.wholeRaw r then 1 else 2 := by
  simpa only [DigitDP.localRow_eq_card, sameActiveSlot] using
    t.sameActiveRow_le (fun _ : Unit => l) (fun _ => r) hg n () c

/-- Target profile independent of the key type and of all label queries. -/
abbrev TargetShape := Signature.Compressed t.s 2 (Fin t.K) (Fin t.K) (Fin t.H) (Fin t.H)

def targetShape {err : ℝ} (hg : t.Good err) (n : ℕ) : t.TargetShape :=
  Signature.shape t.pointCodec t.pointCodec (t.raw_card_le_two hg) (t.digitWord n)

/-- Lookup on arbitrary numeric labels. No assumption that requested tags exist. -/
def replyWhole (m : t.TargetShape) (l r : ℕ) (c o : Fin 2) : ℕ :=
  if hl : t.wholeFine l < t.H then
    if hr : t.wholeFine r < t.H then
      Signature.reply m (t.rawIdx l hl,t.rawIdx r hr) (t.tagIdx l hl,t.tagIdx r hr)
        (t.labelGuards l,t.labelGuards r) c o
    else 0
  else 0

theorem sameActiveWays_eq_reply {err : ℝ} (hg : t.Good err) (n : ℕ) (k : κ) (c o : Fin 2) :
    DigitDP.localWays (t.sameActiveSlot L R) n k c o =
      t.replyWhole (t.targetShape hg n) (L k) (R k) c o := by
  unfold replyWhole
  split
  next hl =>
    split
    next hr =>
      rw [t.ways_eq_pairCount L R n k hl hr, targetShape, Signature.reply_shape]
    next hr => simp [DigitDP.localWays_eq_card, sameActiveSlot, t.wholeDigits_eq_empty_of_not_lt hr]
  next hl => simp [DigitDP.localWays_eq_card, sameActiveSlot, t.wholeDigits_eq_empty_of_not_lt hl]

/-- A direct `Code` for the common-active slot; no enlargement of the physical digit sets. -/
def sameActiveCode {err : ℝ} (hg : t.Good err) (L R : κ → ℕ) : DigitDP.Code (t.sameActiveSlot L R) where
  size := Fintype.card t.TargetShape
  encode n := Fintype.equivFin t.TargetShape (t.targetShape hg n)
  complete := by
    intro n m he k c o
    have h := (Fintype.equivFin t.TargetShape).injective he
    simp only [t.sameActiveWays_eq_reply L R hg, h]

/-- Exact size of this (not necessarily minimal) common-active code. -/
theorem sameActiveCode_size {err : ℝ} (hg : t.Good err) (L R : κ → ℕ) :
    (t.sameActiveCode hg L R).size = t.s^2 * (4*t.H^2 + 1)^(8*t.K^2) := by
  change Fintype.card (Signature.Compressed ..) = _
  rw [Signature.shape_card]
  simp only [Fintype.card_fin, ← pow_mul]
  rw [show t.H * t.H * 4 = 4*t.H^2 by ring, show 2 * (t.K*t.K*4) = 8*t.K^2 by ring]

end
end Erdos66.Roll.Tile

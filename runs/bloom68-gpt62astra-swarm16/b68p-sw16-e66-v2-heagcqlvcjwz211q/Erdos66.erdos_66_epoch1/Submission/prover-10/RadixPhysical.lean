import Submission.RadixKeys

/-! # Integer slots and the local deterministic certificates -/

namespace Erdos66.RawSlot
open Finset Radix
open scoped Classical

abbrev radix (K p H : ℕ) : ℕ := K*(p*(H*p))

variable {K p H : ℕ} (f : Fin K → Fin p → Fin p)

/-- The injection of parameter triples into a physical integer digit. -/
def code : Point K p H ↪ ℕ := (chartEmb f).trans Fin.valEmbedding

theorem code_val (a : Point K p H) : code f a = (chartEmb f a).val := rfl

def digits : Finset ℕ := univ.map (code (H:=H) f)

@[simp] lemma code_mem (a : Point K p H) : code f a ∈ digits (H:=H) f := mem_map_of_mem _ (mem_univ _)
@[simp] lemma mem_digits {z : ℕ} : z ∈ digits (H:=H) f ↔ ∃ a : Point K p H, code f a = z := by
  simp [digits]
@[simp] lemma digits_card : (digits (H:=H) f).card = K*(p*H) := by simp [digits]
lemma digits_lt {z : ℕ} (hz : z ∈ digits (H:=H) f) : z < radix K p H := by
  obtain ⟨a,rfl⟩ := (mem_digits f).mp hz; exact (chartEmb f a).isLt

lemma exists_pack (n : Fin (radix K p H)) :
    ∃ (t : Fin K) (x : Fin p) (g : Fin H) (y : Fin p), pack t x g y = n.val := by
  obtain ⟨⟨t,n₁⟩,rfl⟩ := (@push K (p*(H*p))).surjective n
  obtain ⟨⟨x,n₂⟩,rfl⟩ := (@push p (H*p)).surjective n₁
  obtain ⟨⟨g,y⟩,rfl⟩ := (@push H p).surjective n₂
  exact ⟨t,x,g,y,rfl⟩

/-- Pairs consistent with a cyclic target and incoming carry. Also used for
mismatched slots when only one endpoint is constrained or even neither. -/
def row (d : ℕ) (L R : Finset ℕ) (n c : ℕ) : Finset (ℕ × ℕ) :=
  (L ×ˢ R).filter fun z => z.1+z.2+c ≡ n [MOD d]

@[simp] lemma mem_row {d n c : ℕ} {L R : Finset ℕ} {z : ℕ×ℕ} :
    z ∈ row d L R n c ↔ (z.1∈L ∧ z.2∈R) ∧ z.1+z.2+c ≡ n [MOD d] := by simp [row]

variable [NeZero K] [NeZero p] [NeZero H]

noncomputable def decode : ℕ → Point K p H := Function.invFun (code f)
@[simp] theorem decode_code (a : Point K p H) : decode f (code f a) = a :=
  (Function.leftInverse_invFun (code f).injective) a
lemma code_decode {z : ℕ} (hz : z ∈ digits (H:=H) f) : code f (decode (H:=H) f z)=z := by
  obtain ⟨a,rfl⟩ := (mem_digits f).mp hz; simp

variable {C : Type*} [Encodable C] (hue : Hue K p C)
/-- Physical color, containing the tag, guard, both quarter-bin labels and
the hue assigned by the root separator. -/
noncomputable def color (z : ℕ) : ℕ := Encodable.encode (slotKey f hue (decode (H:=H) f z))
@[simp] theorem color_code_eq (a b : Point K p H) :
    color (H:=H) f hue (code f a) = color (H:=H) f hue (code f b) ↔ slotKey f hue a=slotKey f hue b := by
  simp [color]

/-- The arbitrary (usually much larger) encoding values do not increase the
number of labels on the actual physical chart. -/
theorem colors_card_le (pal : Finset C) (hhue : ∀ t x, hue t x ∈ pal) :
    ((digits (H:=H) f).image (color (H:=H) f hue)).card ≤ 16 * K * H * pal.card := by
  classical
  let S : Finset (Fin K × Fin H × ℕ × ℕ × C) := univ ×ˢ (univ ×ˢ (range 4 ×ˢ (range 4 ×ˢ pal)))
  have hs : ((digits (H:=H) f).image (color (H:=H) f hue)) ⊆ S.image Encodable.encode := by
    intro z hz; obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨a,rfl⟩ := (mem_digits f).mp hv
    refine mem_image.mpr ⟨slotKey f hue a, ?_, by simp [color]⟩
    simp [S,slotKey,bin_lt_four a.2.1.isLt,bin_lt_four (f a.1 a.2.1).isLt,hhue]
  apply (card_le_card hs).trans; apply card_image_le.trans
  simp [S]; exact Eq.le (by ring)

lemma row_sum {T : Fin K} {X : Fin p} {J : Fin H} {Y : Fin p} {c : ℕ}
    (V : ℕ×ℕ → ℝ) :
    ∑ z ∈ row (radix K p H) (digits (H:=H) f) (digits (H:=H) f) (pack T X J Y) c, V z =
    ∑ a : Point K p H, ∑ b : Point K p H, if sol f T X J Y c a b then V (code f a,code f b) else 0 := by
  classical
  unfold row; rw [sum_filter, sum_product]; simp only [digits, sum_map]
  apply Fintype.sum_congr; intro a; apply Fintype.sum_congr; intro b
  by_cases h : sol f T X J Y c a b
  · rw [if_pos h]; exact if_pos h
  · rw [if_neg h]; exact if_neg h

theorem row_card_eq (T : Fin K) (X : Fin p) (J : Fin H) (Y : Fin p) {c : ℕ} (hc : c ≤ 1) :
    ((row (radix K p H) (digits (H:=H) f) (digits (H:=H) f) (pack T X J Y) c).card : ℝ) =
      slotCount f T X J Y c hc := by
  have hr := row_sum (H:=H) f (T:=T) (X:=X) (J:=J) (Y:=Y) (c:=c) (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hr
  rw [hr,slotCount_eq_sum_packed f T X J Y hc]
  simp only [Fintype.sum_prod_type]
  congr 1; funext t; congr 1; funext x; congr 1; funext g
  congr 1; funext u; congr 1; funext z; congr 1; funext e
  by_cases h : sol f T X J Y c (t,x,g) (u,z,e)
  · rw [if_pos h]; exact (if_pos h).symm
  · rw [if_neg h]; exact (if_neg h).symm

/-- For the global argument multiplicities can be measured at an ordinary,
rather than a cyclic, sum of two digit values. -/
def fiber (S : Finset ℕ) (L : ℕ → ℕ) (z : ℕ×ℕ) : Finset (ℕ×ℕ) :=
  (S×ˢS).filter fun w => w.1+w.2=z.1+z.2 ∧ L w.1=L z.1 ∧ L w.2=L z.2

def ambiguous (S : Finset ℕ) (L : ℕ → ℕ) (z : ℕ×ℕ) : Prop :=
  ∃ w ∈ fiber S L z, w ≠ z

@[simp] lemma mem_fiber {w z : ℕ×ℕ} {S : Finset ℕ} {L : ℕ→ℕ} :
    w ∈ fiber S L z ↔ (w.1∈S ∧ w.2∈S) ∧ w.1+w.2=z.1+z.2 ∧ L w.1=L z.1 ∧ L w.2=L z.2 := by
  simp [fiber]

/-- Equality of the two entire colors pins the ordinary sum given its residue.
Thus two equal-color physical possibilities cannot disagree on the outgoing
carry. -/
theorem pinned {z w : ℕ×ℕ} (hz : z∈ digits (H:=H) f ×ˢ digits (H:=H) f)
    (hw : w∈ digits (H:=H) f ×ˢ digits (H:=H) f)
    (h : z.1+z.2 ≡ w.1+w.2 [MOD radix K p H])
    (h₁ : color (H:=H) f hue z.1 = color (H:=H) f hue w.1)
    (h₂ : color (H:=H) f hue z.2 = color (H:=H) f hue w.2) : z.1+z.2=w.1+w.2 := by
  classical
  obtain ⟨z1,z2⟩ := z; obtain ⟨w1,w2⟩ := w
  obtain ⟨hz1,hz2⟩ := mem_product.mp hz; obtain ⟨hw1,hw2⟩ := mem_product.mp hw
  obtain ⟨a, rfl⟩ := (mem_digits f).mp hz1; obtain ⟨b, rfl⟩ := (mem_digits f).mp hz2
  obtain ⟨a',rfl⟩ := (mem_digits f).mp hw1; obtain ⟨b',rfl⟩ := (mem_digits f).mp hw2
  let q := radix K p H
  have hq : 0 < q := mul_pos (NeZero.pos K) (mul_pos (NeZero.pos p) (mul_pos (NeZero.pos H) (NeZero.pos p)))
  let v := code f a + code f b
  obtain ⟨T,X,J,Y,hXY⟩ := exists_pack (K:=K) (p:=p) (H:=H) ⟨v%q, Nat.mod_lt _ hq⟩
  have hsol : sol f T X J Y 0 a b := by
    change v+0 ≡ pack T X J Y [MOD q]
    rw [add_zero,hXY]; exact (Nat.mod_modEq ..).symm
  have hsol' : sol f T X J Y 0 a' b' := by
    change _+0 ≡ pack T X J Y [MOD q]; rw [add_zero]
    apply h.symm.trans; change (chartEmb f a).val + (chartEmb f b).val ≡ _ [MOD K*(p*(H*p))]
    simpa only [sol,Nat.add_zero] using hsol
  have hcar := nextCarry_eq_of_keys f hue T X J Y (c:=0) (by omega) hsol hsol'
      ((color_code_eq f hue ..).1 h₁) ((color_code_eq f hue ..).1 h₂)
  obtain hh := sol_sum f T X J Y (c:=0) (by omega) hsol
  have hh' := sol_sum f T X J Y (c:=0) (by omega) hsol'
  rw [hcar] at hh
  change (chartEmb f a).val + (chartEmb f b).val = (chartEmb f a').val + (chartEmb f b').val
  simpa using hh.trans hh'.symm

lemma color_eq_iff (x y : ℕ) :
    color (H:=H) f hue x = color (H:=H) f hue y ↔
      slotKey f hue (decode (H:=H) f x) = slotKey f hue (decode (H:=H) f y) := by
  simp [color]

/-- The same bound applies to ordinary sum fibers in the natural digit set. -/
theorem fiber_card_le {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t u X Y, sliceRep f t u X Y ≤ B) (z : ℕ × ℕ) :
    ((fiber (digits (H:=H) f) (color (H:=H) f hue) z).card : ℝ) ≤ B := by
  classical
  let q := radix K p H
  have hq : 0 < q := mul_pos (NeZero.pos K) (mul_pos (NeZero.pos p) (mul_pos (NeZero.pos H) (NeZero.pos p)))
  obtain ⟨T,X,J,Y,hXY⟩ := exists_pack (K:=K) (p:=p) (H:=H) ⟨(z.1+z.2)%q, Nat.mod_lt _ hq⟩
  let S := fiber (digits (H:=H) f) (color (H:=H) f hue) z
  let d (w : ℕ×ℕ) := (decode (H:=H) f w.1,decode (H:=H) f w.2)
  have keyInj : Set.InjOn d S := by
    intro w hw v hv h
    obtain ⟨⟨ha,hb⟩,_⟩ := mem_fiber.mp hw
    obtain ⟨⟨ha',hb'⟩,_⟩ := mem_fiber.mp hv
    refine Prod.ext ?_ ?_
    · calc w.1 = code f (d w).1 := (code_decode f ha).symm
           _ = code f (d v).1 := congrArg _ (congrArg Prod.fst h)
           _ = _ := code_decode f ha'
    · calc w.2 = code f (d w).2 := (code_decode f hb).symm
           _ = code f (d v).2 := congrArg _ (congrArg Prod.snd h)
           _ = _ := code_decode f hb'
  rw [show fiber (digits (H:=H) f) (color (H:=H) f hue) z = S from rfl, ← card_image_of_injOn keyInj]
  apply key_fiber_le f hue T X J Y (c:=0) (by omega) _ _ _ hB hb
  · intro e he; obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    obtain ⟨⟨ha,hb⟩,hs,_⟩ := mem_fiber.mp hw
    change code f (decode (H:=H) f w.1) + code f (decode (H:=H) f w.2) + 0 ≡ pack T X J Y [MOD q]
    rw [code_decode f ha,code_decode f hb,add_zero,hs,hXY]; exact (Nat.mod_modEq ..).symm
  · intro e he e' he'; obtain ⟨w,hw,rfl⟩ := mem_image.mp he; obtain ⟨v,hv,rfl⟩ := mem_image.mp he'
    obtain ⟨_,_,h1,h2⟩ := mem_fiber.mp hw; obtain ⟨_,_,h1',h2'⟩ := mem_fiber.mp hv
    exact ⟨(color_eq_iff f hue _ _).1 (h1.trans h1'.symm),(color_eq_iff f hue _ _).1 (h2.trans h2'.symm)⟩

lemma ambiguous_marked (T : Fin K) (X : Fin p) (J : Fin H) (Y : Fin p) {c : ℕ} (hc : c ≤ 1)
    (a b : Point K p H) (hs : sol f T X J Y c a b)
    (h : ambiguous (digits (H:=H) f) (color (H:=H) f hue) (code f a,code f b)) :
    marked f hue T X J Y hc a := by
  obtain ⟨⟨w,v⟩,hw,hne⟩ := h
  obtain ⟨⟨hm1,hm2⟩,he,h₁,h₂⟩ := mem_fiber.mp hw
  obtain ⟨a',rfl⟩ := (mem_digits f).mp hm1; obtain ⟨b',rfl⟩ := (mem_digits f).mp hm2
  have hs' : sol f T X J Y c a' b' := by
    change (code f a' + code f b') + c ≡ _ [MOD radix K p H]
    change code f a' + code f b' = code f a + code f b at he
    rw [he]; exact hs
  have ha : a ≠ a' := by
    rintro rfl
    have hb := sol_partner_unique f T X J Y hc hs hs'
    exact hne (by rw [hb])
  exact duplicate_marked f hue T X J Y hc hs hs' ha
    ((color_code_eq f hue ..).mp h₁.symm) ((color_code_eq f hue ..).mp h₂.symm)

theorem ambiguous_card_le {B D : ℝ} (hB : 0 ≤ B) (hb : ∀ t u U V, sliceRep f t u U V ≤ B)
    (hm : ∀ (T : Fin K) (c : ℕ) (hc : c ≤ 1) e, e ≤ 1 → ∀ U V : Fin p,
      ((univ.filter fun t : Fin K => borrow T.val t.val c=e ∧ amb f hue t (mate T t c hc) U V).card : ℝ) ≤ D)
    (n : ℕ) (hn : n < radix K p H) {c : ℕ} (hc : c ≤ 1) :
    (((row (radix K p H) (digits (H:=H) f) (digits (H:=H) f) n c).filter
      (ambiguous (digits (H:=H) f) (color (H:=H) f hue))).card : ℝ) ≤ 4*D*B*H := by
  classical
  obtain ⟨T,X,J,Y,hXY⟩ := exists_pack (K:=K) (p:=p) (H:=H) ⟨n,hn⟩
  have he : n=pack T X J Y := hXY.symm
  rw [he, card_filter]; push_cast
  rw [row_sum]
  refine LE.le.trans ?_ (markedCount_le f hue T X J Y hc hb hB (hm T c hc))
  unfold markedCount
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases h : sol f T X J Y c a b
  · by_cases h' : ambiguous (digits (H:=H) f) (color (H:=H) f hue) (code f a,code f b)
    · simp [h,h',ambiguous_marked f hue T X J Y hc a b h h']
    · simp [h,h']; positivity
  · simp [h]

/-- Pointwise cyclic count of one complete slot, as an ordinary natural-number
set for the stream. -/
theorem row_close_of_slot {δ : ℝ}
    (hall : ∀ T X (J : Fin H) Y c (hc : c ≤ 1), |slotCount f T X J Y c hc - H*K| ≤ δ)
    (n : ℕ) (hn : n < radix K p H) {c : ℕ} (hc : c ≤ 1) :
    |((row (radix K p H) (digits (H:=H) f) (digits (H:=H) f) n c).card : ℝ) - H*K| ≤ δ := by
  obtain ⟨T,X,J,Y,hXY⟩ := exists_pack (K:=K) (p:=p) (H:=H) ⟨n,hn⟩
  change pack T X J Y = n at hXY
  rw [← hXY, row_card_eq f T X J Y hc]; exact hall ..

/-- Lift a tag/guard based cover (e.g. `LoopBound.slot_loop_cover`) to raw
integer digits with equal `color`. -/
lemma loop_cover_of_chart {M : ℕ}
    (hcover : ∀ (N : Fin (radix K p H)) c, c ≤ 1 → ∃ S : Finset ℕ, S.card ≤ M ∧
      ∀ t x z (g : Fin H), pack t x g (f t x) + pack t z g (f t z) + c ≡ N.val [MOD radix K p H] →
        pack t x g (f t x) ∈ S)
    (n : ℕ) (hn : n < radix K p H) {c : ℕ} (hc : c ≤ 1) :
    ∃ S : Finset ℕ, S.card ≤ M ∧
      ∀ z ∈ row (radix K p H) (digits (H:=H) f) (digits (H:=H) f) n c,
        color (H:=H) f hue z.1=color (H:=H) f hue z.2 → z.1 ∈ S := by
  obtain ⟨S,hs,h₁⟩ := hcover ⟨n,hn⟩ c hc
  refine ⟨S,hs, ?_⟩
  rintro ⟨v,w⟩ hw he
  obtain ⟨⟨hv,hw⟩,sum⟩ := mem_row.mp hw
  obtain ⟨⟨t,x,g⟩,rfl⟩ := (mem_digits f).mp hv
  obtain ⟨⟨u,z,e⟩,rfl⟩ := (mem_digits f).mp hw
  have he := (color_code_eq f hue ..).mp he
  rcases Prod.mk.inj he with ⟨ht,hk⟩; rcases Prod.mk.inj hk with ⟨hg,_⟩
  change t=u at ht; change g=e at hg; subst u; subst e
  exact h₁ t x z g sum

end Erdos66.RawSlot

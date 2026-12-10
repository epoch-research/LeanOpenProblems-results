import Submission.TileSection7

/-! # Local unnormalized counts for far-stage slabs
The full physical digit row bound is `4 K² s²` for every carried target,
without near-flatness or any reference to the number of hash colors.
-/
namespace Erdos66.FarLocal

open Finset Erdos66.Roll

/-- Same counting kernel as `FarDigits.cyclicHits`, written here so this local module
can also be used without the rest of the far-digit DP. -/
def hits (q : ℕ) (L R : Finset ℕ) (z : ℤ) : ℕ :=
  ((range q).filter fun x : ℕ => x ∈ L ∧ ((z-(x:ℤ))%q).toNat ∈ R).card

/-- Count on the partial coarse digit near the top of a slab. -/
def partialCount (q : ℕ) (B : Finset ℕ) (z : ℤ) (len : ℕ) :=
  ((range len).filter fun i : ℕ => ((z-(i:ℤ))%q).toNat ∈ B).card

private lemma hits_mono {q : ℕ} {L L' R R' : Finset ℕ} (hl : L⊆L') (hr : R⊆R') (z : ℤ) :
    hits q L R z ≤ hits q L' R' z := by
  apply card_le_card
  intro x hx
  obtain ⟨h,hL,hR⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,hl hL,hr hR⟩

variable (t : Tile)
private abbrev width := t.p*t.s
private abbrev borrow (a b : ℕ) : ℕ := if width t≤a%(width t)+b%(width t) then 1 else 0

private theorem intDigit_cast [NeZero t.radix] (z : ℤ) : (t.intDigit z : ZMod t.radix) = (z:ZMod t.radix) := by
  have h := congrArg Int.toNat (ZMod.val_intCast (n:=t.radix) z)
  rw [Int.toNat_natCast] at h
  rw [show t.intDigit z=(z:ZMod t.radix).val from h.symm, ZMod.natCast_zmod_val]

private lemma reduced_add (z : ℤ) (a : ℕ) :
    (a+t.intDigit (z-a)) % t.radix = t.intDigit z := by
  let : NeZero t.radix := ⟨Nat.ne_zero_of_lt t.toSlot.pos⟩
  have h : ((a+t.intDigit (z-a) : ℕ) : ZMod t.radix) = (t.intDigit z : ZMod t.radix) := by
    rw [Nat.cast_add, intDigit_cast, intDigit_cast, Int.cast_sub, Int.cast_natCast]; abel
  simpa only [ZMod.val_natCast,ZMod.val_cast_of_lt (t.intDigit_lt z)] using congrArg ZMod.val h

open Fin.CommRing in
private lemma payload_partner [NeZero t.p] {w a b : ℕ} (h : (a+b)%t.radix=w) :
    (t.payload w - (0, (⟨(borrow t a b)%t.p,Nat.mod_lt _ t.ppos⟩:Fin t.p))) - t.payload a = t.payload b := by
  let R := width t
  have hd : t.p ∣ R := dvd_mul_right ..
  have hz : t.radix=R*R := by simp [Tile.radix,R,width,pow_two]
  have hd' : t.p ∣ t.radix := hz.symm ▸ hd.trans (dvd_mul_right R R)
  have h1 : (((a+b : ℕ) : Fin t.p))=(w : Fin t.p) := Fin.ext (by
    simpa only [Fin.val_natCast,Nat.mod_mod_of_dvd _ hd'] using congrArg (· % t.p) h)
  rw [hz] at h
  have h2 : ((((a+b)/R : ℕ) : Fin t.p))=((w/R : ℕ) : Fin t.p) := Fin.ext (by
    simpa only [Tile.radix,pow_two,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd,Fin.val_natCast]
      using congrArg (fun z : ℕ => z/R%t.p) h)
  rw [Nat.add_div (Nat.mul_pos t.ppos t.spos)] at h2
  change (((a/R+b/R+borrow t a b : ℕ) : Fin t.p)) = _ at h2
  push_cast at h1 h2
  apply Prod.ext
  · change (w : Fin t.p)-0-(a : Fin t.p) = (b : Fin t.p)
    rwa [sub_zero, sub_eq_iff_eq_add, add_comm, eq_comm]
  · change (((w/R : ℕ):Fin t.p)-(borrow t a b : Fin t.p))-((a/R : ℕ):Fin t.p) = ((b/R:ℕ):Fin t.p)
    rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add, eq_comm] 
    convert h2 using 1
    dsimp [borrow]; split <;> simp <;> abel

private lemma raw_mem {d : ℕ} (h : d∈t.allowedDigits) : t.payload d ∈ t.rawSet (t.rawAt (t.payload d)) :=
  mem_filter.mpr ⟨(t.payload_mem_points d).mpr (mem_filter.mp h).2,rfl⟩

private lemma raw_lt {d : ℕ} (h : d∈t.allowedDigits) : t.rawAt (t.payload d)<t.K := by
  have ht := (mem_filter.mp h).2
  rw [t.wholeTag_isSome] at ht
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ht
  exact (by simpa [Tile.rawAt,hl] using t.raw_lt l (t.tag_lt _ l hl))

/-- The only carry into the second payload coordinate is one bit. Fix the raw
parameters on both sides, both guards on the first side, and this one bit;
then valid first payloads inject into one raw pair row on the plane. -/
theorem hits_full_le {ε : ℝ} (hg : t.Good ε) (z : ℤ) :
    hits t.radix t.allowedDigits t.allowedDigits z ≤ 4*t.K^2*t.s^2 := by
  let : NeZero t.p := ⟨t.ppos.ne'⟩
  let b (a : ℕ) := t.intDigit (z-a)
  let S := (range t.radix).filter fun a => a∈t.allowedDigits ∧ b a∈t.allowedDigits
  let T := range t.K ×ˢ (range t.K ×ˢ (range t.s ×ˢ (range t.s ×ˢ range 2)))
  let f (a : ℕ) := (t.rawAt (t.payload a), t.rawAt (t.payload (b a)), t.guardX a, t.guardY a, borrow t a (b a))
  have hf (a) (ha : a∈S) : f a ∈ T := by
    obtain ⟨ha,hb⟩ := (mem_filter.mp ha).2
    exact mem_product.mpr ⟨mem_range.mpr (raw_lt t ha), mem_product.mpr ⟨mem_range.mpr (raw_lt t hb),
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ t.spos), mem_product.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ t.spos),mem_range.mpr (by dsimp [f,borrow]; split <;> omega)⟩⟩⟩⟩
  have hrow (k : ℕ × ℕ × ℕ × ℕ × ℕ) : (S.filter (fun a => f a=k)).card≤2 := by
    let c := k.2.2.2.2
    let g : Fin t.p := ⟨c%t.p,Nat.mod_lt _ t.ppos⟩
    refine le_trans ?_ (hg.rawRoots (t.payload (t.intDigit z) - (0,g)) k.1 k.2.1)
    apply card_le_card_of_injOn t.payload
    · intro a ha
      obtain ⟨hS,he⟩ := mem_filter.mp ha
      have hit := (mem_filter.mp hS).2
      have hx := raw_mem t hit.1
      have hy := raw_mem t hit.2
      change t.payload a ∈ (t.rawSet _).filter _
      have hleft : t.rawAt (t.payload a)=k.1 := congrArg Prod.fst he
      have hright : t.rawAt (t.payload (b a))=k.2.1 := congrArg (fun k => k.2.1) he
      have hc : borrow t a (b a)=c := congrArg (fun k => k.2.2.2.2) he
      rw [hleft] at hx
      rw [hright] at hy
      refine mem_filter.mpr ⟨hx,?_⟩
      dsimp only [g]
      rw [← hc, payload_partner t (reduced_add t z a)]
      exact hy
    · intro a ha x hx e
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      have hr₁ : t.guardX a=t.guardX x := congrArg (fun k => k.2.2.1) (ea.trans ex.symm)
      have hr₂ : t.guardY a=t.guardY x := congrArg (fun k => k.2.2.2.1) (ea.trans ex.symm)
      have ha' := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)
      have hx' := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1)
      rw [← ha',← hx',← t.pack_payload,← t.pack_payload x,hr₁,hr₂,e]
  have count := card_le_mul_card_image_of_maps_to hf 2 (fun k _ => hrow k)
  change S.card≤_
  apply le_trans count
  simp only [T,card_product,card_range]
  nlinarith only [show 2*(t.K*(t.K*(t.s*(t.s*2))))=4*t.K^2*t.s^2 by ring]

/-- Crude cost of the local raw template; it is independent of the refined palette size `H`. -/
def cost (t : Tile) := 16*(t.K+1)^2*t.s^2

private lemma cost_ge_four_k2s2 : 4*t.K^2*t.s^2 ≤ cost t := by
  unfold cost
  gcongr <;> omega

private lemma cost_ge_16ks : 16*t.K*t.s ≤ cost t := by
  unfold cost
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide) _)))
    (Nat.le_self_pow (by decide) _)

private lemma cost_ge_eight : 8≤cost t := by
  unfold cost
  nlinarith [Nat.succ_pos t.K, t.spos, Nat.one_le_pow 2 (t.K+1) (by omega), Nat.one_le_pow 2 t.s t.spos]

private lemma fixed_subset (v : ℕ) : t.fixedDigits v⊆t.allowedDigits := by
  intro a ha
  obtain ⟨hr,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hr,by simp [he]⟩

private lemma card_partial_allowed {ε : ℝ} (hg : t.Good ε) (z : ℤ) {h : ℕ} (hs : h≤t.radix) :
    (partialCount t.radix t.allowedDigits z (2*h) : ℝ) ≤ cost t*Real.sqrt h := by
  let f := fun i : ℕ => if t.intDigit (z-i) ∈ t.allowedDigits then (1:ℝ) else 0
  have esum : ∑ i ∈ range (2*h), f i = (partialCount t.radix t.allowedDigits z (2*h) : ℝ) :=
    sum_boole (fun i : ℕ => t.intDigit (z-i)∈t.allowedDigits) _
  have H := t.sum_allowed_partial hg z (len:=2*h) (by omega) (f:=f) (by
    intro i _; simp only [f, Tile.allowedDigits, mem_filter, mem_range, Tile.intDigit_lt, true_and]; rfl)
  have hsqr : Real.sqrt ((2:ℝ)*h) ≤ 2*Real.sqrt h := by
    rw [Real.sqrt_mul (by norm_num)]
    gcongr; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hes : (16:ℝ)*t.K*t.s≤cost t := by exact_mod_cast cost_ge_16ks t
  rw [esum] at H; push_cast at H
  calc _ ≤ 8*t.K*t.s*(2*Real.sqrt h) := H.trans (mul_le_mul_of_nonneg_left hsqr (by positivity))
       _ = 16*t.K*t.s*Real.sqrt h := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hes (Real.sqrt_nonneg _)

private lemma card_partial_fixed {ε : ℝ} (hg : t.Good ε) (v : ℕ) (z : ℤ) (h : ℕ) :
    (partialCount t.radix (t.fixedDigits v) z (2*h) : ℝ) ≤ cost t*(1+h/((t.p*t.s:ℕ):ℝ)) := by
  let f := fun i : ℕ => if t.intDigit (z-i)∈t.fixedDigits v then (1:ℝ) else 0
  have esum : ∑ i ∈ range (2*h), f i = (partialCount t.radix (t.fixedDigits v) z (2*h) : ℝ) :=
    sum_boole (fun i : ℕ => t.intDigit (z-i)∈t.fixedDigits v) _
  have H := t.sum_fixed_partial hg v z (2*h) (f:=f) (by
    intro i _; simp only [f, Tile.fixedDigits, mem_filter, mem_range, Tile.intDigit_lt,true_and]; rfl)
  rw [esum] at H
  have he : (8:ℝ)≤cost t := by exact_mod_cast cost_ge_eight t
  apply H.trans <| le_trans ?_ (mul_le_mul_of_nonneg_right he (a:=1+(h:ℝ)/((t.p*t.s:ℕ):ℝ)) (by positivity))
  push_cast
  ring_nf
  norm_num

/-- Unweighted physical support of a whole digit, with no labels/guards fixed. -/
def live (s : Slot) : Finset ℕ := (range s.r).filter fun d => (s.lab d).isSome

/-- Fixed refined label of a whole physical digit. -/
def tag (s : Slot) (v : ℕ) : Finset ℕ := (range s.r).filter fun d => s.lab d = some v

/-- Local estimates required by the far-endpoint product bound. At a position active
on a random endpoint the unweighted bounds tolerate a normalizing factor `√s.r`.
`K` here stands for the whole slot cost, not merely the raw parameter count. -/
structure Caps (s : Slot) (K : ℝ) : Prop where
  ge_two : 2≤K
  card_live : Real.sqrt s.r * (live s).card ≤ K*s.r
  live_live (z : ℤ) : (hits s.r (live s) (live s) z : ℝ) ≤ K
  live_tag (z : ℤ) (v : ℕ) : (hits s.r (live s) (tag s v) z : ℝ) ≤ K
  tag_live (z : ℤ) (v : ℕ) : (hits s.r (tag s v) (live s) z : ℝ) ≤ K
  card_tag (v : ℕ) : ((tag s v).card : ℝ) ≤ K * Real.sqrt s.r
  partial_live (z : ℤ) (h : ℕ) (hh : h ≤ s.r) :
    (partialCount s.r (live s) z (2*h) : ℝ) ≤ K*Real.sqrt h
  partial_tag (z : ℤ) (v h : ℕ) :
    (partialCount s.r (tag s v) z (2*h) : ℝ) ≤ K*(1+h/Real.sqrt s.r)

/-- Instantiate every far-slab bound directly from `Tile.Good` with a common
cost `16*(Kraw+1)^2*s^2`; no incoming carry, stage, or label assumptions. -/
theorem caps {ε : ℝ} (hg : t.Good ε) : Caps t.toSlot (cost t) := by
  have s : Real.sqrt (t.toSlot.r : ℝ) = (t.p*t.s : ℕ) := by
    change Real.sqrt (↑((t.p*t.s)^2) : ℝ) = _
    rw [Nat.cast_pow,Real.sqrt_sq (by positivity)]
  have hu (z) : hits t.radix t.allowedDigits t.allowedDigits z ≤ cost t :=
    (hits_full_le t hg z).trans (cost_ge_four_k2s2 t)
  have hs := t.hs
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (le_trans (by decide : 2≤8) (cost_ge_eight t))
  · rw [s]; change (↑(t.p*t.s):ℝ)*t.allowedDigits.card≤(cost t:ℝ)*t.radix
    exact_mod_cast (show (t.p*t.s)*t.allowedDigits.card≤cost t*t.radix by
      rw [t.card_allowedDigits, Tile.radix]
      calc
        _ ≤ (t.p*t.s)*((2*t.p*t.K)*t.s^2) := by gcongr; exact t.card_points_le hg
        _ = (2*t.K*t.s)*(t.p*t.s)^2 := by ring
        _ ≤ _ := by
          gcongr
          have he := cost_ge_16ks t
          nlinarith only [he, Nat.zero_le (t.K*t.s)])
  · intro z; exact_mod_cast hu z
  · intro z v; exact_mod_cast (hits_mono (q:=t.radix) (Subset.rfl (s:=t.allowedDigits)) (fixed_subset t v) z).trans (hu z)
  · intro z v; exact_mod_cast (hits_mono (q:=t.radix) (fixed_subset t v) (Subset.rfl (s:=t.allowedDigits)) z).trans (hu z)
  · intro v; rw [s]
    exact_mod_cast (show (t.fixedDigits v).card≤cost t*(t.p*t.s) by
      have he := cost_ge_eight t
      calc
        _ ≤ 2*t.p := t.card_fixedDigits_le hg v
        _ ≤ t.p*t.s := by rw [mul_comm 2]; gcongr
        _ ≤ cost t*(t.p*t.s) := Nat.le_mul_of_pos_left _ (by omega))
  · intro z h hh; exact card_partial_allowed t hg z hh
  · intro z v h; rw [s]; exact card_partial_fixed t hg v z h

end Erdos66.FarLocal

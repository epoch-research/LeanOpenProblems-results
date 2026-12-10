import Submission.TileData
import Submission.Section7

/-! # Physical slot section estimates for a `Tile.Good` template

For a fixed whole tag, each aligned row of width `p*s` contains at most
*two* admitted digits. In the full support a row contains at most `2*K*s`
points: there are at most `K` raw curves and `s` possible low guards.
These estimates do not use (and hence do not pay for) the hash palette `H`.
-/
namespace Erdos66.Roll.Tile

open Finset Erdos66.Section7

variable (t : Tile)

def allowedDigits : Finset ℕ := (range t.radix).filter fun d => (t.wholeTag d).isSome

def fixedDigits (v : ℕ) : Finset ℕ := (range t.radix).filter fun d => t.wholeTag d = some v

private lemma unlabel {v l x y : ℕ} (hx : x<t.s) (hy : y<t.s)
    (h : t.packLabel l x y=v) : (v/t.s/t.s=l) ∧ (v/t.s%t.s=x) ∧ v%t.s=y := by
  subst v
  simp [packLabel, Nat.mul_add_div t.spos,
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mul_comm _ t.s]

lemma tag_parts {v d : ℕ} (h : t.wholeTag d=some v) :
    t.tag (t.payload d)=some (v/t.s/t.s) ∧ t.guardX d=v/t.s%t.s ∧ t.guardY d=v%t.s := by
  cases ht : t.tag (t.payload d) with
  | none => simp [wholeTag, ht] at h
  | some l =>
    have hh : t.packLabel l (t.guardX d) (t.guardY d)=v := by simpa [wholeTag, ht] using h
    obtain ⟨hl,hx,hy⟩ := unlabel t (by apply Nat.mod_lt _ t.spos) (by apply Nat.mod_lt _ t.spos) hh
    simp [hl, hx, hy]

private lemma payload_in_raw {z : Fin t.p × Fin t.p} {l : ℕ} (h : t.tag z = some l) :
    z ∈ t.rawSet (t.raw l) := by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [h]⟩, by simp [rawAt,h]⟩

private lemma row_inj {x y : ℕ} (hg : t.guardX x=t.guardX y)
    (hr : x/(t.p*t.s)=y/(t.p*t.s)) (hp : t.payload x=t.payload y) : x=y := by
  have hx : x%t.p=y%t.p := congrArg (fun z : Fin t.p × Fin t.p => z.1.val) hp
  have hy : x%(t.p*t.s)=y%(t.p*t.s) := by simpa only [Nat.mod_mul, hx, guardX] using
    (congrArg (fun g : ℕ => y%t.p+t.p*g) hg)
  exact (Nat.mod_add_div x (t.p*t.s)).symm.trans
    ((congrArg₂ (·+·) hy (congrArg ((t.p*t.s)*·) hr)).trans (Nat.mod_add_div y (t.p*t.s)))

private lemma row_snd {x b : ℕ} (h : x/(t.p*t.s)=b) :
    (t.payload x).2 = (⟨b%t.p, Nat.mod_lt _ t.ppos⟩ : Fin t.p) := by
  apply Fin.ext
  simp only [payload, h]

theorem rowCap_fixed {ε : ℝ} (hg : t.Good ε) (v : ℕ) :
    RowCap (t.fixedDigits v) (t.p*t.s) 2 := by
  intro b
  refine le_trans ?_ (hg.sectionY (t.raw (v/t.s/t.s)) ⟨b%t.p, Nat.mod_lt _ t.ppos⟩)
  apply card_le_card_of_injOn t.payload
  · intro x hx
    obtain ⟨ht,hr⟩ := mem_filter.mp hx
    obtain ⟨_,hlabel⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨t.payload_in_raw (t.tag_parts hlabel).1, t.row_snd hr⟩
  · intro x hx y hy hp
    obtain ⟨ht,hr⟩ := mem_filter.mp hx
    obtain ⟨ht',hr'⟩ := mem_filter.mp hy
    exact t.row_inj ((t.tag_parts (mem_filter.mp ht).2).2.1.trans
      (t.tag_parts (mem_filter.mp ht').2).2.1.symm) (hr.trans hr'.symm) hp

private lemma points_raw_lt {z : Fin t.p × Fin t.p} (h : z ∈ t.points) : t.rawAt z<t.K := by
  cases ht : t.tag z with
  | none => simp [points, ht] at h
  | some l => simpa [rawAt, ht] using t.raw_lt _ (t.tag_lt z l ht)

theorem rowCap_allowed {ε : ℝ} (hg : t.Good ε) : RowCap t.allowedDigits (t.p*t.s) (2*(t.K*t.s)) := by
  intro b
  let S := t.allowedDigits.filter (fun x => x/(t.p*t.s)=b)
  let f := fun x : ℕ => (t.rawAt (t.payload x), t.guardX x)
  let T := (range t.K) ×ˢ (range t.s)
  have hf (x) (hx : x∈S) : f x∈T := by
    have hx' := (mem_filter.mp (mem_filter.mp hx).1).2
    exact mem_product.mpr ⟨mem_range.mpr (t.points_raw_lt ((t.payload_mem_points x).mpr hx')),
      mem_range.mpr (Nat.mod_lt _ t.spos)⟩
  have hb (a : ℕ × ℕ) : (S.filter (fun x => f x=a)).card≤2 := by
    refine le_trans ?_ (hg.sectionY a.1 ⟨b%t.p, Nat.mod_lt _ t.ppos⟩)
    apply card_le_card_of_injOn t.payload
    · intro x hx
      obtain ⟨hx,eq⟩ := mem_filter.mp hx
      obtain ⟨hx,hr⟩ := mem_filter.mp hx
      have ha := congrArg Prod.fst eq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(t.payload_mem_points _).mpr (mem_filter.mp hx).2, ha⟩, t.row_snd hr⟩
    · intro x hx y hy hp
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      obtain ⟨hy,ey⟩ := mem_filter.mp hy
      exact t.row_inj (congrArg Prod.snd (ex.trans ey.symm))
        (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm) hp
  simpa only [T, card_product, card_range] using card_le_mul_card_image_of_maps_to hf 2 (fun a _ => hb a)

/-- Decoding and packing are inverse up to the radix. -/
theorem pack_payload (d : ℕ) : pack t.p t.s (t.guardX d) (t.guardY d)
    (t.payload d).1.val (t.payload d).2.val = d % t.radix := by
  simp only [payload, guardX, guardY, pack, radix, pow_two]
  conv_rhs => rw [Nat.mod_mul (a:=t.p*t.s) (b:=t.p*t.s)]
  conv_rhs => lhs; rw [Nat.mod_mul]
  conv_rhs => rhs; rhs; rw [Nat.mod_mul]
  rw [Nat.div_div_eq_div_mul]

private lemma coord_lt (x ρ : ℕ) (hx : x<t.p) (hρ : ρ<t.s) : x+t.p*ρ<t.p*t.s := by
  have ec := Nat.mul_le_mul_left t.p hρ
  rw [Nat.mul_succ] at ec
  omega

/-- Payload and guards of a packed digit, in physical low-to-high order. -/
theorem unpack_physical (z : Fin t.p × Fin t.p) {ρ η : ℕ} (hρ : ρ<t.s) (hη : η<t.s) :
    let n := pack t.p t.s ρ η z.1.val z.2.val
    n<t.radix ∧ t.payload n=z ∧ t.guardX n=ρ ∧ t.guardY n=η := by
  let r := t.p*t.s
  let n := pack t.p t.s ρ η z.1.val z.2.val
  let x := z.1.val+t.p*ρ
  let y := z.2.val+t.p*η
  have hx : x<r := t.coord_lt _ _ z.1.isLt hρ
  have hy : y<r := t.coord_lt _ _ z.2.isLt hη
  have hpos : 0<r := Nat.mul_pos t.ppos t.spos
  have en : n=x+r*y := rfl
  have hx' : n%r=x := by rw [en, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hy' : n/r=y := by rw [en, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hx, zero_add]
  have hyη : y/t.p=η := by simp [y, Nat.add_mul_div_left _ _ t.ppos, Nat.div_eq_of_lt z.2.isLt]
  have ex : n%t.p=z.1.val := by
    rw [← Nat.mod_mod_of_dvd _ (b:=r) (dvd_mul_right t.p t.s), hx']
    simp [x, Nat.mod_eq_of_lt z.1.isLt]
  have ey : n/r%t.p=z.2.val := by
    rw [hy']; simp [y, Nat.mod_eq_of_lt z.2.isLt]
  change n<t.radix ∧ t.payload n=z ∧ t.guardX n=ρ ∧ t.guardY n=η
  refine ⟨?_, Prod.ext (Fin.ext ex) (Fin.ext ey), ?_, ?_⟩
  · rw [radix, pow_two]; exact (Nat.div_lt_iff_lt_mul hpos).mp (hy' ▸ hy)
  · rw [guardX, ← Nat.mod_mul_right_div_self, show t.p*t.s =r from rfl, hx']
    simp [x, Nat.add_mul_div_left _ _ t.ppos, Nat.div_eq_of_lt z.1.isLt]
  · rw [guardY, ← Nat.div_div_eq_div_mul, show t.p*t.s =r from rfl, hy', hyη, Nat.mod_eq_of_lt hη]

/-- Every admitted payload has exactly `s²` placements in the physical digit. -/
theorem card_allowedDigits : t.allowedDigits.card = t.points.card*t.s^2 := by
  classical
  let S := t.points ×ˢ ((range t.s) ×ˢ (range t.s))
  have eq : t.allowedDigits.card = S.card := by
    apply card_bij (fun d _ => (t.payload d, t.guardX d, t.guardY d))
    · intro d hd
      exact mem_product.mpr ⟨(t.payload_mem_points _).mpr (mem_filter.mp hd).2,
        mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ t.spos), mem_range.mpr (Nat.mod_lt _ t.spos)⟩⟩
    · intro a ha b hb h
      have hp := congrArg Prod.fst h
      have hx := congrArg (fun z => z.2.1) h
      have hy := congrArg (fun z => z.2.2) h
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      rw [← Nat.mod_eq_of_lt ha', ← Nat.mod_eq_of_lt hb', ← t.pack_payload, ← t.pack_payload b]
      change t.payload a = t.payload b at hp
      change t.guardX a = t.guardX b at hx
      change t.guardY a = t.guardY b at hy
      rw [hp,hx,hy]
    · intro z hz
      obtain ⟨hz,hg⟩ := mem_product.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hg
      let d := pack t.p t.s z.2.1 z.2.2 z.1.1.val z.1.2.val
      obtain ⟨hd,hp,hx,hy⟩ := t.unpack_physical z.1 (mem_range.mp hx) (mem_range.mp hy)
      exact ⟨d, mem_filter.mpr ⟨mem_range.mpr hd, (t.payload_mem_points _).mp (hp ▸ hz)⟩,
        Prod.ext hp (Prod.ext hx hy)⟩
  simpa [S, pow_two] using eq

lemma radix_le_card_allowed_sq {ε : ℝ} (hg : t.Good ε) : t.radix ≤ t.allowedDigits.card^2 := by
  rw [radix, card_allowedDigits]
  apply Nat.pow_le_pow_left
  exact Nat.mul_le_mul hg.card_ge (Nat.le_self_pow (by decide) _)

theorem card_rawSet_le {ε : ℝ} (hg : t.Good ε) (u : ℕ) : (t.rawSet u).card ≤ 2*t.p := by
  simpa using card_le_mul_card_image_of_maps_to (f:=Prod.snd) (s:=t.rawSet u) (t:=univ)
    (fun _ _ => mem_univ _) 2 (fun y _ => hg.sectionY u y)

theorem card_points_le {ε : ℝ} (hg : t.Good ε) : t.points.card ≤ (2*t.p)*t.K := by
  simpa [rawSet] using card_le_mul_card_image_of_maps_to (s:=t.points) (t:=range t.K) (f:=t.rawAt)
    (fun _ hx => mem_range.mpr (t.points_raw_lt hx)) (2*t.p) (fun u _ => t.card_rawSet_le hg u)

/-- One activated label admits at most `2p` values, with no dependence on `s` or hash entropy. -/
theorem card_fixedDigits_le {ε : ℝ} (hg : t.Good ε) (v : ℕ) : (t.fixedDigits v).card≤2*t.p := by
  refine le_trans ?_ (t.card_rawSet_le hg (t.raw (v/t.s/t.s)))
  apply card_le_card_of_injOn t.payload
  · intro x hx; exact t.payload_in_raw (t.tag_parts (mem_filter.mp hx).2).1
  · intro a ha b hb he
    have ea := t.tag_parts (mem_filter.mp ha).2
    have eb := t.tag_parts (mem_filter.mp hb).2
    have va := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)
    have vb := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)
    rw [← va, ← vb, ← t.pack_payload, ← t.pack_payload b, he, ea.2.1, eb.2.1, ea.2.2, eb.2.2]

/-- Read a possibly negative carried target as a physical radix digit. -/
def intDigit (z : ℤ) : ℕ := (z%(t.radix:ℤ)).toNat

private theorem mod_prod_pos : 0<t.p*t.s*(t.p*t.s) :=
  Nat.mul_pos (Nat.mul_pos t.ppos t.spos) (Nat.mul_pos t.ppos t.spos)

private lemma intDigit_val (z : ℤ) [NeZero (t.p*t.s*(t.p*t.s))] :
    t.intDigit z = (z : ZMod (t.p*t.s*(t.p*t.s))).val := by
  simpa only [intDigit,radix,pow_two,Int.toNat_natCast] using congrArg Int.toNat (ZMod.val_intCast (n:=t.p*t.s*(t.p*t.s)) z).symm

@[simp] lemma intDigit_lt (z : ℤ) : t.intDigit z<t.radix := by
  let : NeZero (t.p*t.s*(t.p*t.s)) := ⟨t.mod_prod_pos.ne'⟩
  simpa [intDigit_val,radix,pow_two] using ZMod.val_lt (z : ZMod (t.p*t.s*(t.p*t.s)))

/-- Partial top digit: fixed occupied key on the large side of the addition.
Unlike a square-root bound, `1 + len/(p*s)` is summable from both ends of a dyadic stage. -/
theorem sum_fixed_partial {ε : ℝ} (hg : t.Good ε) (v : ℕ) (c : ℤ) (len : ℕ)
    {f : ℕ→ℝ} (hf : ∀ i ∈ range len,
      f i ≤ if t.wholeTag (t.intDigit (c-i))=some v then 1 else 0) :
    (∑ i ∈ range len, f i) ≤ 4*(1+len/((t.p*t.s : ℕ) : ℝ)) := by
  let : NeZero (t.p*t.s*(t.p*t.s)) := ⟨t.mod_prod_pos.ne'⟩
  have hh := Section7.sum_reflected_le (h:=t.p*t.s) (t.rowCap_fixed hg v) c len (f:=f)
  have H : (∑ i ∈ range len, f i) ≤ (2:ℝ)*(len/((t.p*t.s:ℕ):ℝ)+2) := hh (by
    intro i hi
    simpa only [← t.intDigit_val, fixedDigits, mem_filter, mem_range, intDigit_lt, true_and]
      using hf i hi)
  have hz : (0:ℝ) ≤ (len:ℝ)/((t.p*t.s:ℕ):ℝ) := by positivity
  linarith

/-- Partial top digit: unconditioned/full support on the large side.
The cardinal factor only counts *raw* parameters and guards, never refined palette tags. -/
theorem sum_allowed_partial {ε : ℝ} (hg : t.Good ε) (c : ℤ) {len : ℕ}
    (hsize : len≤4*t.radix) {f : ℕ→ℝ} (hf : ∀ i ∈ range len,
      f i ≤ if (t.wholeTag (t.intDigit (c-i))).isSome then 1 else 0) :
    (∑ i ∈ range len, f i) ≤ 8*t.K*t.s*Real.sqrt len := by
  let : NeZero (t.p*t.s*(t.p*t.s)) := ⟨t.mod_prod_pos.ne'⟩
  have hh := Section7.sum_reflected_le_sqrt (h:=t.p*t.s) (t.rowCap_allowed hg) c hsize (f:=f)
  have H := hh (by
    intro i hi
    simpa only [← t.intDigit_val, allowedDigits, mem_filter, mem_range, intDigit_lt, true_and]
      using hf i hi)
  push_cast at H
  linarith

end Erdos66.Roll.Tile

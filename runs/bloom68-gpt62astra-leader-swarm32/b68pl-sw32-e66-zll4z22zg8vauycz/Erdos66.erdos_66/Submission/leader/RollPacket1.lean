import Submission.RollCell23

/-! Sparse local signatures for a common wall coordinate. Each root contributes two
hues and the two outgoing field carries, for each incoming-carry choice. -/

noncomputable section
open Finset
namespace Erdos66.Roll.Packet

/-- Ordered (choice of enumeration irrelevant) histogram with at most `q` entries. -/
noncomputable def pack {α γ : Type*} (q : ℕ) (s : Finset α) (f : α → γ) :
    Fin q → Option γ := fun j ↦
  if h : j.val < s.card then some (f ((s.equivFin.symm ⟨j.val,h⟩).val)) else none

/-- Equal packets induce a bijective matching of distinct roots, preserving their tags. -/
theorem pack_match {α β γ : Type*} {q : ℕ} {s : Finset α} {t : Finset β}
    {f : α → γ} {g : β → γ} (hs : s.card ≤ q) (ht : t.card ≤ q)
    (h : pack q s f = pack q t g) : ∃ e : s ≃ t, ∀ x, f x.val = g (e x).val := by
  have hj (j : Fin q) : j.val < s.card ↔ j.val < t.card := by
    have hj := congrFun h j
    simp only [pack] at hj
    split_ifs at hj <;> simp_all
    omega
  have eq : s.card = t.card := by
    by_contra! hh
    rcases lt_or_gt_of_ne hh with h'|h'
    · have := hj ⟨s.card, h'.trans_le ht⟩
      simp at this
      omega
    · have := hj ⟨t.card, h'.trans_le hs⟩
      simp at this
      omega
  refine ⟨(s.equivFin.trans (finCongr eq)).trans t.equivFin.symm, fun x ↦ ?_⟩
  let j := s.equivFin x
  have hjs : j.val < s.card := j.isLt
  have hjt : j.val < t.card := eq ▸ hjs
  have he := congrFun h ⟨j.val,hjs.trans_le hs⟩
  have he' : f x.val = g (t.equivFin.symm ⟨j.val,hjt⟩).val := by
    simpa [pack, hjs, hjt, j] using he
  calc
    _ = _ := he'
    _ = _ := congrArg (fun u ↦ g (t.equivFin.symm u).val) (Fin.ext rfl)

/-- Recover one Nat residue of a sum from the first summand and the target. -/
lemma add_complement_mod {p z x : ℕ} (hz : z < p) (hx : x ≤ p) :
    (x + complement p z x) % p = z := by
  rw [complement, Nat.add_mod_mod, show x + (z+p-x) = z+p by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hz]

lemma complement_eq_iff {p z x y : ℕ} (hz : z < p) (hx : x ≤ p) (hy : y < p) :
    y = complement p z x ↔ (x+y)%p = z := by
  have h := add_complement_mod hz hx
  constructor
  · rintro rfl; exact h
  · intro he
    exact (Nat.ModEq.add_left_cancel' x (he.trans h.symm)).eq_of_lt_of_lt hy
      (Nat.mod_lt _ (by omega))

variable (M : Model)

/-- `r=a mod q` labels both endpoints once the target's bottom residue is given. -/
def iLabel (t r : ℕ) : ℕ := r % M.k t

def jLabel (s q n r : ℕ) : ℕ := complement q (n % q) r % M.k s

lemma labels_of_sum {t s q n a b : ℕ} (ht : M.k t ∣ q) (hs : M.k s ∣ q)
    (hq : 0 < q) (he : a+b=n) :
    iLabel M t (a%q) = M.label t a ∧ jLabel M s q n (a%q) = M.label s b := by
  refine ⟨Nat.mod_mod_of_dvd _ ht, ?_⟩
  have hq' := Nat.mod_lt a hq
  have hb : b % q = complement q (n%q) (a%q) :=
    (complement_eq_iff (Nat.mod_lt _ hq) hq'.le (Nat.mod_lt _ hq)).2 (by
      rw [← Nat.add_mod, he])
  rw [jLabel, ← hb, Nat.mod_mod_of_dvd b hs]
  rfl

/-- Field targets after incoming carries. -/
def targetX (c n : ℕ) (d : Fin 2) := complement (M.p c) (M.x c n) d

def targetY (c n : ℕ) (e : Fin 2) := complement (M.p c) (M.y c n) e

def otherX (c n : ℕ) (d : Fin 2) (x : ℕ) := complement (M.p c) (targetX M c n d) x

noncomputable def roots (c n i j : ℕ) (d e : Fin 2) : Finset ℕ := by
  classical exact (range (M.p c)).filter (M.root c i j (targetX M c n d) (targetY M c n e))

@[simp] theorem mem_roots {c n i j x : ℕ} {d e : Fin 2} :
    x ∈ roots M c n i j d e ↔ M.root c i j (targetX M c n d) (targetY M c n e) x := by
  classical simp [roots, Model.root, and_self_left]

abbrev H (P : ℕ) := Fin P × Fin P × Fin 2 × Fin 2

def rootTag (c n i j : ℕ) (d e : Fin 2) (x : ℕ) : H (M.palette c) :=
  let x' := otherX M c n d x
  let y := M.decCoord c i x
  let y' := M.decCoord c j x'
  (⟨M.hue c i x, M.hue_lt ..⟩, ⟨M.hue c j x', M.hue_lt ..⟩,
    ⟨((x+x'+d)/M.p c)%2, by omega⟩, ⟨((y+y'+e)/M.p c)%2, by omega⟩)

/-- All packet data from a common factor. Only `q` (not `q²`) slope indices occur. -/
abbrev CellSig (B P q : ℕ) := Fin B × Fin B × (Fin q × Fin 2 × Fin 2 × Fin 2 → Option (H P))

noncomputable def cellSig (c t s q n : ℕ) : CellSig (M.b c) (M.palette c) q :=
  (⟨M.buf₀ c n, Nat.mod_lt _ (M.b_pos c)⟩, ⟨M.buf₁ c n, Nat.mod_lt _ (M.b_pos c)⟩,
    fun ⟨r,d,e,z⟩ ↦
      let i := iLabel M t r
      let j := jLabel M s q n r
      pack 2 (roots M c n i j d e) (rootTag M c n i j d e) z)

theorem card_cellSig (B P q : ℕ) :
    Fintype.card (CellSig B P q) = B^2 * (4*P^2+1)^(8*q) := by
  simp [CellSig, H, Fintype.card_prod, Fintype.card_option, sq, Nat.mul_comm, Nat.mul_assoc]

/-- Root bound, as supplied by local nonzero slope/discriminant conditions. -/
def Small (c n t s q : ℕ) : Prop := ∀ (r : Fin q) d e,
  (roots M c n (iLabel M t r) (jLabel M s q n r) d e).card ≤ 2

theorem cellSig_buf {c t s q n n' : ℕ} (h : cellSig M c t s q n = cellSig M c t s q n') :
    M.buf₀ c n = M.buf₀ c n' ∧ M.buf₁ c n = M.buf₁ c n' := by
  exact ⟨congrArg (fun z ↦ z.1.val) h, congrArg (fun z ↦ z.2.1.val) h⟩

theorem root_match {c t s q n n' : ℕ} (h : cellSig M c t s q n = cellSig M c t s q n')
    (hn : Small M c n t s q) (hn' : Small M c n' t s q) (r : Fin q) (d e : Fin 2) :
    let i := iLabel M t r
    let j := jLabel M s q n r
    let j' := jLabel M s q n' r
    ∃ f : roots M c n i j d e ≃ roots M c n' i j' d e,
      ∀ x : roots M c n i j d e, rootTag M c n i j d e x.val = rootTag M c n' i j' d e (f x).val := by
  exact pack_match (hn r d e) (hn' r d e)
    (funext (fun z ↦ congrArg (fun w : CellSig (M.b c) (M.palette c) q ↦ w.2.2 (r,d,e,z)) h))

end Erdos66.Roll.Packet

/- Arithmetic of one `[buffer,x,buffer,y]` cell, for recognizing admissible packets. -/

noncomputable section
open Finset
namespace Erdos66.Roll.Packet

abbrev Tag := ℕ × ℕ × ℕ

def word (b p u x v y : ℕ) := u + b*(x + p*(v+b*y))

theorem word_digits (b p z : ℕ) :
    word b p (z%b) (z/b%p) (z/(b*p)%b) (z/(b*p*b)%p) = z%(b*p)^2 := by
  rw [show (b*p)^2=b*(p*(b*p)) by ring]
  conv_rhs => rw [Nat.mod_mul]; rhs; rhs; rw [Nat.mod_mul]; rhs; rhs; rw [Nat.mod_mul]
  simp only [word, Nat.div_div_eq_div_mul]

lemma lt_nested {u b x P : ℕ} (hu : u < b) (hx : x < P) : u+b*x < b*P :=
  calc _ < b*(x+1) := by rw [Nat.mul_succ]; omega
       _ ≤ b*P := Nat.mul_le_mul_left _ hx

theorem word_lt {b p u x v y : ℕ} (hu : u < b) (hx : x < p) (hv : v < b) (hy : y < p) :
    word b p u x v y < (b*p)^2 := by
  simpa only [word, show (b*p)^2=b*(p*(b*p)) by ring] using lt_nested hu (lt_nested hx (lt_nested hv hy))

theorem proj_word {b p u x v y : ℕ} (hu : u < b) (hx : x < p) (hv : v < b) (hy : y < p) :
    let z := word b p u x v y
    z%b = u ∧ z/b%p = x ∧ z/(b*p)%b = v ∧ z/(b*p*b)%p = y := by
  have hb : 0 < b := by omega
  have hp : 0 < p := by omega
  simp [word, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
    Nat.add_mul_div_left _ _ hp, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hv]

private theorem splitColumn {xa xb ra ya yb I xt Yt : ℕ} (hxt : xt < ra) :
    (xa+ra*ya) + (xb+ra*yb) + I = xt+ra*Yt ↔
      ∃ d, xa+xb+I = xt+ra*d ∧ ya+yb+d = Yt := by
  have hra : 0 < ra := by omega
  rw [show (xa+ra*ya)+(xb+ra*yb)+I=(xa+xb+I)+ra*(ya+yb) by ring]
  constructor
  · intro h
    have hm := congrArg (· % ra) h
    have hd := congrArg (· / ra) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxt] at hm
    simp only [Nat.add_mul_div_left _ _ hra, Nat.div_eq_of_lt hxt, zero_add] at hd
    refine ⟨(xa+xb+I)/ra, ?_, by omega⟩
    rw [← hm, Nat.mod_add_div]
  · rintro ⟨d, hd, hy⟩
    rw [hd, ← hy]; ring

theorem word_add_iff {b p u x v y u' x' v' y' I uN xN vN yN O : ℕ}
    (huN : uN < b) (hxN : xN < p) (hvN : vN < b) :
    word b p u x v y + word b p u' x' v' y' + I = word b p uN xN vN yN + (b*p)^2*O ↔
    ∃ d f e : ℕ, u+u'+I=uN+b*d ∧ x+x'+d=xN+p*f ∧
      v+v'+f=vN+b*e ∧ y+y'+e=yN+p*O := by
  unfold word
  rw [show uN + b*(xN+p*(vN+b*yN)) + (b*p)^2*O = uN + b*(xN+p*(vN+b*(yN+p*O))) by ring,
    splitColumn huN]
  constructor
  · rintro ⟨d, hd, hh⟩
    obtain ⟨f, hf, hh'⟩ := (splitColumn hxN).1 hh
    obtain ⟨e, he, hy⟩ := (splitColumn hvN).1 hh'
    exact ⟨d, f, e, hd, hf, he, hy⟩
  · rintro ⟨d,f,e,hd,hf,he,hy⟩
    exact ⟨d,hd,(splitColumn hxN).2 ⟨f,hf,(splitColumn hvN).2 ⟨e,he,hy⟩⟩⟩

theorem carry_bound {b a v I z d : ℕ} (ha : a < b) (hv : v < b) (hi : I < 2)
    (hd : a+v+I=z+b*d) : d<2 := by
  by_contra! hh
  have := Nat.mul_le_mul_left b hh
  omega

/-- Integer-coordinate form of proper decoding. This follows from invertibility of the slope. -/
def Decodes (M : Model) (c i : ℕ) : Prop := ∀ x y : ℕ, x < M.p c → y < M.p c →
    (y * M.slope c i % M.p c = x^2 % M.p c ↔ y = M.decCoord c i x)

variable (M : Model)

theorem decCoord_lt (c i x : ℕ) : M.decCoord c i x < M.p c := Nat.mod_lt _ (M.prime_p c).pos

theorem x_lt (c n : ℕ) : M.x c n < M.p c := Nat.mod_lt _ (M.prime_p c).pos

theorem y_lt (c n : ℕ) : M.y c n < M.p c := Nat.mod_lt _ (M.prime_p c).pos

theorem bx_lt (c n : ℕ) : M.buf₀ c n < M.b c := Nat.mod_lt _ (M.b_pos c)

theorem by_lt (c n : ℕ) : M.buf₁ c n < M.b c := Nat.mod_lt _ (M.b_pos c)

theorem otherX_lt (c n : ℕ) (d : Fin 2) (x : ℕ) : otherX M c n d x < M.p c :=
  Nat.mod_lt _ (M.prime_p c).pos

theorem word_target (c n : ℕ) :
    word (M.b c) (M.p c) (M.buf₀ c n) (M.x c n) (M.buf₁ c n) (M.y c n) = M.dig23 c n :=
  word_digits _ _ _

/-- Digit word from a slope label, raw x digit, and two fixed buffer values. -/
def rawWord (c i : ℕ) (u : Tag) (x : ℕ) :=
  word (M.b c) (M.p c) u.1 x u.2.1 (M.decCoord c i x)

def TagOK (c i : ℕ) (u : Tag) (x : ℕ) : Prop :=
  u.1 < M.b c ∧ u.2.1 < M.b c ∧ M.hue c i x = u.2.2

theorem rawWord_lt {c i x : ℕ} {u : Tag} (h : TagOK M c i u x) (hx : x < M.p c) :
    rawWord M c i u x < M.rad c := word_lt h.1 hx h.2.1 (decCoord_lt M ..)

theorem rawWord_x {c i x : ℕ} {u : Tag} (h : TagOK M c i u x) (hx : x < M.p c) :
    rawWord M c i u x / M.b c % M.p c = x := (proj_word h.1 hx h.2.1 (decCoord_lt M ..)).2.1

theorem rawWord_ok {c i x : ℕ} {u : Tag} (hd : Decodes M c i)
    (h : TagOK M c i u x) (hx : x < M.p c) : M.cellOK23 c i u (rawWord M c i u x) := by
  obtain ⟨lo,xx,mid,yy⟩ := proj_word h.1 hx h.2.1 (decCoord_lt M c i x)
  unfold rawWord Model.cellOK23
  simp only [lo,xx,mid,yy]
  exact ⟨(hd _ _ hx (decCoord_lt M ..)).2 rfl, by rw [h.2.2]⟩

theorem ok_rawWord {c i z : ℕ} {u : Tag} (hd : Decodes M c i) (hz : z < M.rad c)
    (he : M.cellOK23 c i u z) : let x := z / M.b c % M.p c
    TagOK M c i u x ∧ rawWord M c i u x = z := by
  rcases he with ⟨hraw, ht⟩
  let x := z / M.b c % M.p c
  let y := z / (M.b c * M.p c * M.b c) % M.p c
  have hx : x < M.p c := Nat.mod_lt _ (M.prime_p c).pos
  have hy : y < M.p c := Nat.mod_lt _ (M.prime_p c).pos
  have hdec : y = M.decCoord c i x := (hd x y hx hy).1 hraw
  subst u
  exact ⟨⟨Nat.mod_lt _ (M.b_pos c), Nat.mod_lt _ (M.b_pos c), rfl⟩, by
    dsimp only [rawWord]; rw [← hdec, word_digits, ← Model.rad, Nat.mod_eq_of_lt hz]⟩

/-- Incoming carry extraction from (true-sum) value. -/
lemma strip_carry {p z d w : ℕ} (hz : z<p) (hd : d≤p) : (w+d)%p=z ↔ w%p=complement p z d := by
  have hh := complement_eq_iff hz hd (Nat.mod_lt w (by omega))
  simpa [Nat.add_mod_mod, Nat.add_comm d] using hh.symm

/-- Field-signatures and the two outgoing carries. -/
lemma tag_xcarry (c n i j : ℕ) (d e : Fin 2) {x : ℕ} (hx : x < M.p c) :
    ((rootTag M c n i j d e x).2.2.1 : ℕ) = (x + otherX M c n d x + d) / M.p c := by
  dsimp only [rootTag]
  apply Nat.mod_eq_of_lt
  apply (Nat.div_lt_iff_lt_mul (M.prime_p c).pos).2
  have := otherX_lt M c n d x
  have := d.isLt
  omega

lemma tag_ycarry (c n i j : ℕ) (d e : Fin 2) (x : ℕ) :
    ((rootTag M c n i j d e x).2.2.2 : ℕ) =
      (M.decCoord c i x + M.decCoord c j (otherX M c n d x) + e) / M.p c := by
  dsimp only [rootTag]
  apply Nat.mod_eq_of_lt
  apply (Nat.div_lt_iff_lt_mul (M.prime_p c).pos).2
  have := decCoord_lt M c i x
  have := decCoord_lt M c j (otherX M c n d x)
  have := e.isLt
  omega

lemma root_fields {c n i j : ℕ} {d e : Fin 2} {x : ℕ} (h : x ∈ roots M c n i j d e) :
    let x' := otherX M c n d x
    let tag := rootTag M c n i j d e x
    x+x'+d=M.x c n+M.p c*tag.2.2.1 ∧
      M.decCoord c i x + M.decCoord c j x' + e = M.y c n + M.p c*tag.2.2.2 := by
  obtain ⟨hx,hy⟩ := (mem_roots M).1 h
  have pp := (M.prime_p c).two_le
  have hsumX : (x + otherX M c n d x + d)%M.p c = M.x c n :=
    (strip_carry (x_lt M ..) (by have := d.isLt; omega)).2
      (add_complement_mod (Nat.mod_lt _ (M.prime_p c).pos) hx.le)
  have hsumY : (M.decCoord c i x + M.decCoord c j (otherX M c n d x) + e)%M.p c = M.y c n :=
    (strip_carry (y_lt M ..) (by have := e.isLt; omega)).2 hy
  dsimp only
  rw [tag_xcarry M _ _ _ _ _ _ hx, tag_ycarry M, ← hsumX, Nat.mod_add_div, ← hsumY, Nat.mod_add_div]
  simp

end Erdos66.Roll.Packet

/- Equal sparse packet signatures imply equal complete single-place carry kernels. -/

noncomputable section
open Finset
namespace Erdos66.Roll.Packet

/-- An equality predicate on packet tags, involving only the two buffer target digits. -/
structure Test {P : ℕ} (b nlo nmid : ℕ) (u v : Tag) (I O : ℕ) (d e : Fin 2) (h : H P) : Prop where
  ulo : u.1 < b
  uhi : u.2.1 < b
  vlo : v.1 < b
  vhi : v.2.1 < b
  hueL : h.1.val = u.2.2
  hueR : h.2.1.val = v.2.2
  carry0 : u.1 + v.1 + I = nlo + b*d
  carry1 : u.2.1 + v.2.1 + h.2.2.1 = nmid + b*e
  cout : h.2.2.2.val = O

variable (M : Model)

abbrev Witness (c n i j : ℕ) (u v : Tag) (I O : ℕ) :=
  (de : Fin 2 × Fin 2) × {x : roots M c n i j de.1 de.2 //
    Test (M.b c) (M.buf₀ c n) (M.buf₁ c n) u v I O de.1 de.2 (rootTag M c n i j de.1 de.2 x.val)}

noncomputable def phys (c n i j : ℕ) (u v : Tag) (I O : ℕ) : Finset (Fin (M.rad c) × Fin (M.rad c)) := by
  classical exact univ.filter fun z ↦ z.1.val + z.2.val + I = M.dig23 c n + M.rad c*O ∧
    M.cellOK23 c i u z.1.val ∧ M.cellOK23 c j v z.2.val

theorem mem_phys {c n i j I O : ℕ} {u v : Tag} {z : Fin (M.rad c) × Fin (M.rad c)} :
    z ∈ phys M c n i j u v I O ↔ z.1.val+z.2.val+I=M.dig23 c n+M.rad c*O ∧
    M.cellOK23 c i u z.1.val ∧ M.cellOK23 c j v z.2.val := by classical simp [phys]

private theorem wtagL {c n i j I O x : ℕ} {u v : Tag} {d e : Fin 2}
    (h : Test (M.b c) (M.buf₀ c n) (M.buf₁ c n) u v I O d e (rootTag M c n i j d e x)) :
    TagOK M c i u x := ⟨h.ulo,h.uhi,h.hueL⟩

private theorem wtagR {c n i j I O x : ℕ} {u v : Tag} {d e : Fin 2}
    (h : Test (M.b c) (M.buf₀ c n) (M.buf₁ c n) u v I O d e (rootTag M c n i j d e x)) :
    TagOK M c j v (otherX M c n d x) := ⟨h.vlo,h.vhi,h.hueR⟩

private theorem wsum {c n i j I O x : ℕ} {u v : Tag} {d e : Fin 2}
    (hx : x ∈ roots M c n i j d e)
    (h : Test (M.b c) (M.buf₀ c n) (M.buf₁ c n) u v I O d e (rootTag M c n i j d e x)) :
    rawWord M c i u x + rawWord M c j v (otherX M c n d x) + I = M.dig23 c n + M.rad c*O := by
  rw [← word_target M]
  obtain ⟨hX,hY⟩ := root_fields M hx
  unfold rawWord Model.rad
  exact (word_add_iff (bx_lt M c n) (x_lt M c n) (by_lt M c n)).2
    ⟨d, (rootTag M c n i j d e x).2.2.1, e, h.carry0, hX, h.carry1, h.cout ▸ hY⟩

/-- Recover the actual two ordered radix-place residues of any admissible witness. -/
def emit {c n i j I O : ℕ} {u v : Tag} (hi : Decodes M c i) (hj : Decodes M c j) :
    Witness M c n i j u v I O → phys M c n i j u v I O
  | ⟨⟨d, _e⟩, ⟨⟨x,hx⟩,h⟩⟩ =>
    let ht := (mem_roots M).mp hx |>.1
    let ht' := otherX_lt M c n d x
    let tA := wtagL M h
    let tB := wtagR M h
    ⟨(⟨rawWord M c i u x, rawWord_lt M tA ht⟩,
      ⟨rawWord M c j v (otherX M c n d x), rawWord_lt M tB ht'⟩),
      (mem_phys M).2 ⟨wsum M hx h, rawWord_ok M hi tA ht, rawWord_ok M hj tB ht'⟩⟩

private theorem emit_injective {c n i j I O : ℕ} {u v : Tag} (hi : Decodes M c i) (hj : Decodes M c j) :
    Function.Injective (@emit M c n i j I O u v hi hj) := by
  rintro ⟨⟨d,e⟩,⟨⟨x,hx⟩,w⟩⟩ ⟨⟨d',e'⟩,⟨⟨x',hx'⟩,w'⟩⟩ hh
  have h := congrArg (fun z : phys M c n i j u v I O ↦ z.val.1.val / M.b c % M.p c) hh
  change rawWord M c i u x / _ % _ = rawWord M c i u x' / _ % _ at h
  rw [rawWord_x M (wtagL M w) ((mem_roots M).1 hx).1,
    rawWord_x M (wtagL M w') ((mem_roots M).1 hx').1] at h
  change x=x' at h
  subst x'
  have hD : d = d' := Fin.ext (Nat.mul_left_cancel (M.b_pos c) (Nat.add_left_cancel (w.carry0.symm.trans w'.carry0)))
  subst d'
  have hE : e = e' := Fin.ext (Nat.mul_left_cancel (M.b_pos c) (Nat.add_left_cancel (w.carry1.symm.trans w'.carry1)))
  subst e'; rfl

/-- Every actual digit pair has an admissible witness, including its two incoming field carries. -/
private theorem emit_surjective {c n i j I O : ℕ} {u v : Tag} (hi : Decodes M c i) (hj : Decodes M c j)
    (hI : I < 2) : Function.Surjective (@emit M c n i j I O u v hi hj) := by
  rintro ⟨⟨a,b⟩,hab⟩
  obtain ⟨hSum,hA,hB⟩ := (mem_phys M).1 hab
  let x := a.val/M.b c%M.p c
  let x' := b.val/M.b c%M.p c
  have hx : x<M.p c := Nat.mod_lt _ (M.prime_p c).pos
  have hx' : x'<M.p c := Nat.mod_lt _ (M.prime_p c).pos
  obtain ⟨tA,eqA⟩ := ok_rawWord M hi a.isLt hA
  obtain ⟨tB,eqB⟩ := ok_rawWord M hj b.isLt hB
  change TagOK M c i u x at tA
  change TagOK M c j v x' at tB
  change rawWord M c i u x = a.val at eqA
  change rawWord M c j v x' = b.val at eqB
  change a.val+b.val+I=M.dig23 c n+M.rad c*O at hSum
  rw [← eqA, ← eqB, ← word_target M] at hSum
  obtain ⟨d,f,e,hd,hf,he,hg⟩ := (word_add_iff (bx_lt M c n) (x_lt M c n) (by_lt M c n)).1 hSum
  have hD : d < 2 := carry_bound tA.1 tB.1 hI hd
  have hF : f < 2 := carry_bound hx hx' hD hf
  have hE : e < 2 := carry_bound tA.2.1 tB.2.1 hF he
  let D : Fin 2 := ⟨d,hD⟩
  let E : Fin 2 := ⟨e,hE⟩
  have p2 := (M.prime_p c).two_le
  have hXX : x' = otherX M c n D x := by
    apply (complement_eq_iff (Nat.mod_lt _ (M.prime_p c).pos) hx.le hx').2
    apply (strip_carry (x_lt M c n) (d:=d) (by omega)).1
    rw [hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x_lt M ..)]
  have hroot : x ∈ roots M c n i j D E := by
    apply (mem_roots M).2
    refine ⟨hx, ?_⟩
    change (M.decCoord c i x+M.decCoord c j (otherX M c n D x))%M.p c = _
    rw [← hXX]
    apply (strip_carry (y_lt M c n) (d:=e) (by omega)).1
    rw [hg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (y_lt M ..)]
  have hC : (rootTag M c n i j D E x).2.2.1.val = f := by
    rw [tag_xcarry M _ _ _ _ _ _ hx, ← hXX]
    change (x+x'+d)/M.p c=f
    rw [hf, Nat.add_mul_div_left _ _ (M.prime_p c).pos, Nat.div_eq_of_lt (x_lt M ..), zero_add]
  have hO : (rootTag M c n i j D E x).2.2.2.val = O := by
    rw [tag_ycarry M, ← hXX]
    change (M.decCoord c i x + M.decCoord c j x' + e)/M.p c=O
    rw [hg, Nat.add_mul_div_left _ _ (M.prime_p c).pos, Nat.div_eq_of_lt (y_lt M ..), zero_add]
  have test : Test (M.b c) (M.buf₀ c n) (M.buf₁ c n) u v I O D E (rootTag M c n i j D E x) := by
    exact ⟨tA.1,tA.2.1,tB.1,tB.2.1,tA.2.2,by change M.hue c j (otherX M c n D x) = _; rw [← hXX]; exact tB.2.2,hd,hC.symm ▸ he,hO⟩
  refine ⟨⟨⟨D,E⟩,⟨⟨x,hroot⟩,test⟩⟩, Subtype.ext (Prod.ext (Fin.ext eqA) (Fin.ext ?_))⟩
  change rawWord M c j v (otherX M c n D x) = b.val
  rw [← hXX, eqB]

def witnessEquiv {c n i j I O : ℕ} {u v : Tag} (hi : Decodes M c i) (hj : Decodes M c j)
    (hI : I < 2) : Witness M c n i j u v I O ≃ phys M c n i j u v I O :=
  Equiv.ofBijective (emit M hi hj) ⟨emit_injective M hi hj, emit_surjective M hi hj hI⟩

/-- All exact local carry-channel counts are determined by the sparse profile.
    No restriction on `u,v`; malformed tags automatically count as zero. -/
theorem kern23_eq {c t s q n n' : ℕ} (h : cellSig M c t s q n = cellSig M c t s q n')
    (hn : Small M c n t s q) (hn' : Small M c n' t s q) (r : Fin q)
    (u v : Tag) {I O : ℕ} (hI : I<2)
    (hi : Decodes M c (iLabel M t r)) (hj : Decodes M c (jLabel M s q n r))
    (hj' : Decodes M c (jLabel M s q n' r)) :
    M.kern23 c n (iLabel M t r) (jLabel M s q n r) u v I O =
    M.kern23 c n' (iLabel M t r) (jLabel M s q n' r) u v I O := by
  classical
  let i := iLabel M t r
  let j := jLabel M s q n r
  let j' := jLabel M s q n' r
  let W := Witness M c n i j u v I O
  let W' := Witness M c n' i j' u v I O
  obtain ⟨nb₀,nb₁⟩ := cellSig_buf M h
  have hw : Nonempty (W ≃ W') := by
    constructor
    refine Equiv.sigmaCongrRight fun de ↦ ?_
    let ff := (root_match M h hn hn' r de.1 de.2).choose
    have htag := (root_match M h hn hn' r de.1 de.2).choose_spec
    apply Equiv.subtypeEquiv ff
    intro xr
    rw [nb₀,nb₁]
    exact congrArg (fun hh ↦ Test (M.b c) (M.buf₀ c n') (M.buf₁ c n') u v I O de.1 de.2 hh) (htag xr) |>.to_iff
  let eqv := ((witnessEquiv M hi hj hI (n:=n) (u:=u) (v:=v) (O:=O)).symm.trans hw.some).trans
    (witnessEquiv M hi hj' hI)
  change (phys M c n i j u v I O).card = (phys M c n' i j' u v I O).card
  simpa using Fintype.card_congr eqv

private theorem coll_iff_roots (c n i j : ℕ) (d e : Fin 2) :
    M.collision c i j (targetX M c n d) (targetY M c n e) ↔
    ∃ a b : roots M c n i j d e, a ≠ b ∧
      (rootTag M c n i j d e a.val).1 = (rootTag M c n i j d e b.val).1 := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,hue⟩
    exact ⟨⟨a,(mem_roots M).2 ha⟩,⟨b,(mem_roots M).2 hb⟩,fun h ↦ hab (congrArg Subtype.val h),Fin.ext hue⟩
  · rintro ⟨a,b,hab,hue⟩
    exact ⟨a.val,b.val,(mem_roots M).1 a.property,(mem_roots M).1 b.property,
      fun h ↦ hab (Subtype.ext h),congrArg Fin.val hue⟩

/-- The same signature decides the original model's left-endpoint collision predicate. -/
theorem collision_iff {c t s q n n' : ℕ} (h : cellSig M c t s q n = cellSig M c t s q n')
    (hn : Small M c n t s q) (hn' : Small M c n' t s q) (r : Fin q) (d e : Fin 2) :
    M.collision c (iLabel M t r) (jLabel M s q n r) (targetX M c n d) (targetY M c n e) ↔
    M.collision c (iLabel M t r) (jLabel M s q n' r) (targetX M c n' d) (targetY M c n' e) := by
  rw [coll_iff_roots, coll_iff_roots]
  obtain ⟨f,hf⟩ := root_match M h hn hn' r d e
  constructor
  · rintro ⟨a,b,hab,ht⟩
    exact ⟨f a,f b,f.injective.ne hab,by rw [← hf a, ← hf b]; exact ht⟩
  · rintro ⟨a,b,hab,ht⟩
    refine ⟨f.symm a, f.symm b, f.symm.injective.ne hab, ?_⟩
    rw [hf, hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ht

/-- Whole common field wall signature, excluding the elementary outside slot data. -/
abbrev WallSig (D : Finset ℕ) (q : ℕ) :=
  (c : D) → CellSig (M.b c) (M.palette c) q

def wallSig (t s q n : ℕ) (D : Finset ℕ) : WallSig M D q :=
  fun c ↦ cellSig M c t s q n

theorem card_wallSig (D : Finset ℕ) (q : ℕ) :
    Fintype.card (WallSig M D q) = ∏ c ∈ D, (M.b c)^2 * (4*(M.palette c)^2+1)^(8*q) := by
  classical
  unfold WallSig
  rw [Fintype.card_pi]
  simp_rw [card_cellSig]
  exact Finset.prod_attach D (fun c ↦ (M.b c)^2 * (4*(M.palette c)^2+1)^(8*q))

end Erdos66.Roll.Packet

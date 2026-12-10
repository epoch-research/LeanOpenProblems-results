import Submission.StreamCore

/-! # Multiplicities of ordered key fibres in a mixed-radix window

Fix an integer sum and both of its selector keys. At every digit, *all*
representations then have exactly the same ordinary digit sum, provided the
local hue pins the carry on shared masked slots. Outside the shared band even
the two digits themselves are fixed. Thus an ordered key-pair fibre injects
into a product of small local fibres, and on a nonsingleton fibre every point
has a marked (ambiguous) digit in that band. -/

namespace Erdos66.Stream.Multiplicity
open Finset

/-- Slots actively constrained at both ends. -/
def shared (C : Configuration) (i j : ℕ) : Finset ℕ :=
  Ico (C.lo i) (C.hi i) ∩ Ico (C.lo j) (C.hi j)

/-- Both physical digits of a representation. -/
def digs (C : Configuration) (r : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  (atDigit C.B z.1 r,atDigit C.B z.2 r)

/-- Two local representations in the same two colors having congruent sums
must have equal ordinary sums (uniqueness of the outgoing carry). -/
def Pinned (S : Finset ℕ) (hue : ℕ → ℕ) (B : ℕ) : Prop :=
  ∀ a ∈ S ×ˢ S, ∀ b ∈ S ×ˢ S, hue a.1 = hue b.1 → hue a.2 = hue b.2 →
    a.1+a.2 ≡ b.1+b.2 [MOD B] → a.1+a.2 = b.1+b.2

/-- It suffices, for instance, that a hue specify the coarse bin of its digit. -/
theorem pinned_of_bin {S : Finset ℕ} {hue : ℕ → ℕ} {B : ℕ} (hp : 0 < B)
    (hbin : ∀ a ∈ S, ∀ b ∈ S, hue a = hue b → (4*a)/B = (4*b)/B) : Pinned S hue B := by
  have hw {u v : ℕ} (hb : 4*u/B = 4*v/B) : 4*u < 4*v+B := by
    have hu := Nat.mod_add_div (4*u) B
    have hv := Nat.mod_add_div (4*v) B
    have hm := Nat.mod_lt (4*u) hp
    rw [hb] at hu
    omega
  intro a ha b hb hl hr hm
  rcases mem_product.mp ha with ⟨h1,h2⟩
  rcases mem_product.mp hb with ⟨h3,h4⟩
  have hx := hbin _ h1 _ h3 hl
  have hy := hbin _ h2 _ h4 hr
  rcases lt_trichotomy (a.1+a.2) (b.1+b.2) with hab|hab|hab
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hm.dvd'
    have := hw hx.symm
    have := hw hy.symm
    omega
  · exact hab
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hm.symm.dvd'
    have := hw hx
    have := hw hy
    omega

/-- Ordered local fibre once the ordinary sum and both hues are fixed. -/
def localFiber (S : Finset ℕ) (hue : ℕ → ℕ) (a : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun b => b.1+b.2=a.1+a.2 ∧ hue b.1=hue a.1 ∧ hue b.2=hue a.2

/-- A digit pair admits another solution with the same sum and two hues. -/
def Ambiguous (S : Finset ℕ) (hue : ℕ → ℕ) (a : ℕ × ℕ) : Prop :=
  ∃ b ∈ localFiber S hue a, b ≠ a

/-- Actual integral key-pair fibre. -/
noncomputable def fiber (C : Configuration) (i j n : ℕ) (K : Key × Key) : Finset (ℕ × ℕ) :=
  (C.rawPairs i j n).filter fun z => C.pairKey i j z=K

private lemma place_succ (B : ℕ → ℕ) (r : ℕ) : place B (r+1) = place B r * B r :=
  prod_range_succ ..

private lemma place_dvd (B : ℕ → ℕ) {r s : ℕ} (h : r ≤ s) : place B r ∣ place B s :=
  prod_dvd_prod_of_subset _ _ _ (range_mono h)

private lemma place_pos {B : ℕ → ℕ} (h : ∀ r, 0 < B r) (r : ℕ) : 0 < place B r :=
  prod_pos fun j _ => h j

private lemma mod_succ (B : ℕ → ℕ) (x r : ℕ) :
    x % place B (r+1) = x % place B r + place B r * atDigit B x r := by
  rw [place_succ,Nat.mod_mul,atDigit]

theorem hue_eq_of_key_eq {C : Configuration} {i x y r : ℕ}
    (h : C.key i x = C.key i y) (hr : r ∈ Ico (C.lo i) (C.hi i)) :
    C.color r (atDigit C.B x r) = C.color r (atDigit C.B y r) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hr
  have hi : r-C.lo i < C.hi i-C.lo i := by omega
  have lo : C.lo i+(r-C.lo i)=r := by omega
  have hh := congrArg (fun k : Key => k.hues[r-C.lo i]?) h
  simpa [Configuration.key,List.getElem?_map,List.getElem?_range hi,lo] using hh

theorem raw_eq_of_key_eq {C : Configuration} {i x y r : ℕ}
    (h : C.key i x = C.key i y) (hr : r ∉ Ico (C.lo i) (C.hi i)) :
    atDigit C.B x r = atDigit C.B y r := by
  by_cases hr' : r < C.lo i
  · have hd := place_dvd C.B (show r+1 ≤ C.lo i by omega)
    have hl := congrArg (fun k : Key => k.low % place C.B (r+1)) h
    change x % place C.B (C.lo i) % _ = y % place C.B (C.lo i) % _ at hl
    rw [Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd,place_succ] at hl
    simpa [atDigit,Nat.mod_mul_right_div_self] using congrArg (· / place C.B r) hl
  · have hr'' : C.hi i ≤ r := by simp only [mem_Ico,not_and] at hr; exact le_of_not_gt (hr (by omega))
    obtain ⟨k,hk⟩ := place_dvd C.B hr''
    have hh : x / place C.B (C.hi i) = y / place C.B (C.hi i) := congrArg Key.high h
    simp only [atDigit,hk,←Nat.div_div_eq_div_mul,hh]

private lemma modSum_digit {B : ℕ → ℕ} (hB : ∀ r, 0 < B r) {z w : ℕ×ℕ} {r : ℕ}
    (hs : z.1+z.2=w.1+w.2)
    (hp : z.1%place B r+z.2%place B r=w.1%place B r+w.2%place B r) :
    atDigit B z.1 r + atDigit B z.2 r ≡ atDigit B w.1 r + atDigit B w.2 r [MOD B r] := by
  let q := place B r
  have regroup (x y : ℕ) : x % q + y % q + q * (x/q+y/q) = x+y := calc
    _ = (x%q+q*(x/q))+(y%q+q*(y/q)) := by ring
    _ = x+y := by rw [Nat.mod_add_div,Nat.mod_add_div]
  have hd : z.1/q + z.2/q = w.1/q + w.2/q := by
    apply Nat.mul_left_cancel (place_pos hB r)
    apply Nat.add_left_cancel (n := w.1%q+w.2%q)
    dsimp [q] at *
    rw [←hp,regroup,hs,hp,regroup]
  simpa [Nat.ModEq,atDigit,Nat.add_mod, q] using congrArg (· % B r) hd

private lemma dig_le {C : Configuration} (hB : ∀ r, 0 < C.B r) (x r : ℕ) :
    atDigit C.B x r < C.B r := Nat.mod_lt _ (hB r)

private lemma digSum_step {C : Configuration} {i j n : ℕ} {z w : ℕ × ℕ}
    (hB : ∀ r, 0 < C.B r)
    (hpin : ∀ r ∈ shared C i j, Pinned (C.S r) (C.color r) (C.B r))
    (hz : z ∈ C.rawPairs i j n) (hw : w ∈ C.rawPairs i j n)
    (hl : C.key i z.1 = C.key i w.1) (hr : C.key j z.2 = C.key j w.2) (r : ℕ)
    (hp : z.1%place C.B r+z.2%place C.B r=w.1%place C.B r+w.2%place C.B r) :
    (digs C r z).1+(digs C r z).2=(digs C r w).1+(digs C r w).2 ∧
      (r ∉ shared C i j → digs C r z = digs C r w) := by
  rcases C.mem_rawPairs.mp hz with ⟨hs,hL,hR⟩
  rcases C.mem_rawPairs.mp hw with ⟨ht,hL',hR'⟩
  have hmod := modSum_digit hB (hs.trans ht.symm) hp
  by_cases hsh : r ∈ shared C i j
  · rcases mem_inter.mp hsh with ⟨hu,hv⟩
    have he := hpin r hsh (digs C r z) (mem_product.mpr ⟨hL.2 r hu,hR.2 r hv⟩)
      (digs C r w) (mem_product.mpr ⟨hL'.2 r hu,hR'.2 r hv⟩)
      (hue_eq_of_key_eq hl hu) (hue_eq_of_key_eq hr hv) hmod
    exact ⟨he,fun h => (h hsh).elim⟩
  · suffices he : digs C r z = digs C r w by simp [he]
    by_cases hu : r ∉ Ico (C.lo i) (C.hi i)
    · have h1 := raw_eq_of_key_eq hl hu
      rw [h1] at hmod
      have h2 := (Nat.ModEq.add_left_cancel .rfl hmod).eq_of_lt_of_lt (dig_le hB ..) (dig_le hB ..)
      exact Prod.ext h1 h2
    · have hv : r ∉ Ico (C.lo j) (C.hi j) := fun hh => hsh (mem_inter.mpr ⟨not_not.mp hu,hh⟩)
      have h2 := raw_eq_of_key_eq hr hv
      rw [h2] at hmod
      have h1 := (Nat.ModEq.add_right_cancel .rfl hmod).eq_of_lt_of_lt (dig_le hB ..) (dig_le hB ..)
      exact Prod.ext h1 h2

/-- A whole key-pair fibre has one ordinary sum in every slot, and a single
ordered digit pair in every nonshared slot. No boundary-collar deletion. -/
theorem digits_pinned {C : Configuration} {i j n : ℕ} {z w : ℕ × ℕ}
    (hB : ∀ r, 0 < C.B r)
    (hpin : ∀ r ∈ shared C i j, Pinned (C.S r) (C.color r) (C.B r))
    (hz : z ∈ C.rawPairs i j n) (hw : w ∈ C.rawPairs i j n)
    (he : C.pairKey i j z = C.pairKey i j w) (r : ℕ) :
    (digs C r z).1+(digs C r z).2=(digs C r w).1+(digs C r w).2 ∧
      (r ∉ shared C i j → digs C r z = digs C r w) := by
  have hl : C.key i z.1 = C.key i w.1 := congrArg Prod.fst he
  have hr : C.key j z.2 = C.key j w.2 := congrArg Prod.snd he
  have hp (s : ℕ) : z.1%place C.B s+z.2%place C.B s=w.1%place C.B s+w.2%place C.B s := by
    induction s with
    | zero => simp [place,Nat.mod_one]
    | succ s ih =>
      have hd := (digSum_step hB hpin hz hw hl hr s ih).1
      change atDigit C.B z.1 s + atDigit C.B z.2 s = atDigit C.B w.1 s + atDigit C.B w.2 s at hd
      simp only [mod_succ]
      linear_combination ih + place C.B s * hd
  exact digSum_step hB hpin hz hw hl hr r (hp r)

private lemma eq_of_shared_eq {C : Configuration} {i j n : ℕ} {z w : ℕ × ℕ}
    (hB : ∀ r, 0 < C.B r)
    (hpin : ∀ r ∈ shared C i j, Pinned (C.S r) (C.color r) (C.B r))
    (hz : z ∈ C.rawPairs i j n) (hw : w ∈ C.rawPairs i j n)
    (he : C.pairKey i j z = C.pairKey i j w)
    (hd : ∀ r ∈ shared C i j, digs C r z = digs C r w) : z = w := by
  have hf (r : ℕ) : digs C r z = digs C r w := by
    by_cases h : r ∈ shared C i j
    · exact hd r h
    · exact (digits_pinned hB hpin hz hw he r).2 h
  have hp (s : ℕ) : z.1 % place C.B s = w.1 % place C.B s := by
    induction s with
    | zero => simp [place,Nat.mod_one]
    | succ s ih =>
      have h' : atDigit C.B z.1 s = atDigit C.B w.1 s := congrArg Prod.fst (hf s)
      rw [mod_succ,mod_succ,ih,h']
  have hh : z.1 / place C.B (C.hi i) = w.1 / place C.B (C.hi i) :=
    congrArg (fun p : Key × Key => p.1.high) he
  have hi : z.1 = w.1 := calc
    _ = z.1 % place C.B (C.hi i) + place C.B (C.hi i) * (z.1 / place C.B (C.hi i)) := (Nat.mod_add_div ..).symm
    _ = w.1 := by rw [hp,hh,Nat.mod_add_div]
  have s1 := (C.mem_rawPairs.mp hz).1
  have s2 := (C.mem_rawPairs.mp hw).1
  exact Prod.ext hi (by omega)

private lemma digs_mem_localFiber {C : Configuration} {i j n r : ℕ} {z w : ℕ × ℕ}
    (hB : ∀ r, 0 < C.B r)
    (hpin : ∀ r ∈ shared C i j, Pinned (C.S r) (C.color r) (C.B r))
    (hz : z ∈ C.rawPairs i j n) (hw : w ∈ C.rawPairs i j n)
    (he : C.pairKey i j z = C.pairKey i j w) (hr : r ∈ shared C i j) :
    digs C r z ∈ localFiber (C.S r) (C.color r) (digs C r w) := by
  rcases C.mem_rawPairs.mp hz with ⟨_,hL,hR⟩
  rcases mem_inter.mp hr with ⟨hu,hv⟩
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hL.2 r hu,hR.2 r hv⟩, (digits_pinned hB hpin hz hw he r).1,?_,?_⟩
  · exact hue_eq_of_key_eq (congrArg Prod.fst he) hu
  · exact hue_eq_of_key_eq (congrArg Prod.snd he) hv

/-- An ordered-key fibre injects into the product of the local ordered-key
fibres on its shared slots. Thus every ambiguous slot costs at most its own
local multiplicity; raw slots have no cost at all. -/
theorem card_fiber_le {C : Configuration} {i j n : ℕ}
    (hB : ∀ r, 0 < C.B r)
    (hpin : ∀ r ∈ shared C i j, Pinned (C.S r) (C.color r) (C.B r))
    {W : ℕ → ℕ} (hW : ∀ r ∈ shared C i j, ∀ a ∈ C.S r ×ˢ C.S r,
      (localFiber (C.S r) (C.color r) a).card ≤ W r) (K : Key × Key) :
    (fiber C i j n K).card ≤ ∏ r ∈ shared C i j, W r := by
  classical
  let F := fiber C i j n K
  change F.card ≤ _
  rcases F.eq_empty_or_nonempty with hu|⟨w,hw⟩
  · simp [hu]
  let J := shared C i j
  let G (r : J) := localFiber (C.S r) (C.color r) (digs C r w)
  have hr {z : ℕ × ℕ} (hz : z ∈ F) : z ∈ C.rawPairs i j n := (mem_filter.mp hz).1
  have he {z v : ℕ × ℕ} (hz : z ∈ F) (hv : v ∈ F) : C.pairKey i j z = C.pairKey i j v :=
    (mem_filter.mp hz).2.trans (mem_filter.mp hv).2.symm
  let encode (z : F) (r : J) : G r :=
    ⟨digs C r z,digs_mem_localFiber hB hpin (hr z.property) (hr hw) (he z.property hw) r.property⟩
  have hinj : Function.Injective encode := by
    intro z v h
    apply Subtype.ext
    apply eq_of_shared_eq hB hpin (hr z.property) (hr v.property) (he z.property v.property)
    intro r hs
    exact congrArg Subtype.val (congrFun h ⟨r,hs⟩)
  have h₀ := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_coe,Fintype.card_pi] at h₀
  apply h₀.trans
  rw [← prod_attach J W]
  apply prod_le_prod' (fun r _ => ?_)
  apply hW r r.property
  have hh := C.mem_rawPairs.mp (hr hw)
  exact mem_product.mpr ⟨hh.2.1.2 r (mem_inter.mp r.property).1,hh.2.2.2 r (mem_inter.mp r.property).2⟩

/-- Two roots per active chart pair cost at most a factor `2` per shared slot. -/
theorem card_fiber_le_pow {C : Configuration} {i j n : ℕ}
    (hB : ∀ r, 0 < C.B r)
    (hpin : ∀ r ∈ shared C i j, Pinned (C.S r) (C.color r) (C.B r))
    (hW : ∀ r ∈ shared C i j, ∀ a ∈ C.S r ×ˢ C.S r,
      (localFiber (C.S r) (C.color r) a).card ≤ 2) (K : Key × Key) :
    (fiber C i j n K).card ≤ 2 ^ (shared C i j).card := by
  simpa using card_fiber_le (n:=n) hB hpin (W:=fun _ => 2) hW K

/-- Every point of a multiple fibre has a genuinely ambiguous shared slot. -/
theorem exists_ambiguous {C : Configuration} {i j n : ℕ} {z : ℕ × ℕ} {K : Key × Key}
    (hB : ∀ r, 0 < C.B r)
    (hpin : ∀ r ∈ shared C i j, Pinned (C.S r) (C.color r) (C.B r))
    (hz : z ∈ fiber C i j n K) (hm : 1 < (fiber C i j n K).card) :
    ∃ r ∈ shared C i j, Ambiguous (C.S r) (C.color r) (digs C r z) := by
  classical
  obtain ⟨v,hv,u,hu,hne⟩ := one_lt_card.mp hm
  obtain ⟨w,hw,hwz⟩ : ∃ w ∈ fiber C i j n K, w ≠ z := by
    by_cases he : v=z
    · exact ⟨u,hu,he ▸ hne.symm⟩
    · exact ⟨v,hv,he⟩
  rcases mem_filter.mp hz with ⟨hrz,hkz⟩
  rcases mem_filter.mp hw with ⟨hrw,hkw⟩
  have hk := hkw.trans hkz.symm
  by_contra! hc
  apply hwz
  apply eq_of_shared_eq hB hpin hrw hrz hk
  intro r hs
  by_contra hdiff
  exact hc r hs ⟨_,digs_mem_localFiber hB hpin hrw hrz hk hs,hdiff⟩

end Erdos66.Stream.Multiplicity

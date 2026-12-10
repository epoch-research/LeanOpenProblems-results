import Submission.LocalField16
import Submission.RollCore

/-! # Recovering mixed-radix summands in a pair of fixed key cells

A fixed buffer on each side of a column of an integer sum pins the carry out of
that column. This leaves at most one root on each common prime-field chart when
the target is good, and at most two in all cases.
-/

namespace Erdos66.Roll.Brick31
open Finset

/-- The carry into the digit at scale `q`. -/
def carry (q a b : ℕ) : Fin 2 := if q ≤ a % q + b % q then 1 else 0

theorem carry_spec {a b q n : ℕ} (hn : a+b=n) (hq : 0 < q) :
    n/q = a/q + b/q + (carry q a b).val := by
  rw [← hn, Nat.add_div hq, carry]
  split <;> rfl

/-- Conservation of the incoming and outgoing carries of one digit. -/
theorem digit_sum {a b n q m : ℕ} (hn : a+b=n) (hq : 0 < q) (hm : 0 < m) :
    a / q % m + b / q % m + (carry q a b).val = n / q % m + m*(carry (q*m) a b).val := by
  have h1 := carry_spec hn hq
  have h2 := carry_spec hn (Nat.mul_pos hq hm)
  simp only [← Nat.div_div_eq_div_mul] at h2
  nlinarith only [h1, congrArg (m*·) h2, Nat.div_add_mod (a/q) m,
    Nat.div_add_mod (b/q) m, Nat.div_add_mod (n/q) m]

/-- If a buffer radix is at least two, fixing its digits on both sides pins
its outgoing carry at fixed target, regardless of all lower positions. -/
theorem pinned_carry {a b a' b' n q m : ℕ} (hn : a+b=n) (hn' : a'+b'=n)
    (hq : 0 < q) (hm : 2 ≤ m) (ha : a / q % m=a' / q % m) (hb : b / q % m=b' / q % m) :
    carry (q*m) a b = carry (q*m) a' b' := by
  have h := digit_sum hn hq (by omega : 0 < m)
  have h' := digit_sum hn' hq (by omega : 0 < m)
  rw [ha,hb] at h
  have eq_cin : carry q a b = carry q a' b' := by
    apply Fin.ext
    apply Nat.ModEq.eq_of_lt_of_lt (m := m)
    · apply Nat.ModEq.add_left_cancel' (a' / q % m+b' / q % m)
      rw [h,h']
      simp [Nat.ModEq]
    · exact (carry q a b).isLt.trans_le hm
    · exact (carry q a' b').isLt.trans_le hm
  rw [eq_cin] at h
  apply Fin.ext
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
  omega

/-- Convert a sum congruence to the canonical complementary residue. -/
theorem complement_eq {p z a b : ℕ} (ha : a ≤ p) (h : b+a ≡ z [MOD p]) :
    b ≡ complement p z a [MOD p] := by
  have had : a ≤ z+p := by omega
  apply Nat.ModEq.trans _ (Nat.mod_modEq (z+p-a) p).symm
  apply Nat.ModEq.add_right_cancel' a
  rw [Nat.sub_add_cancel had]
  exact h.trans Nat.add_modEq_right.symm

/-- Cyclic targets at a field column, after accounting for the carry bit. -/
theorem digit_target {a b n q p : ℕ} (hn : a+b=n) (hq : 0 < q) (hp : 2 ≤ p) :
    a / q % p + b / q % p ≡ complement p (n / q % p) (carry q a b).val [MOD p] := by
  apply complement_eq (by have := (carry q a b).isLt; omega)
  rw [digit_sum hn hq (by omega : 0 < p)]
  simp [Nat.ModEq]

variable {M : Model}

def xCarry (M : Model) (c a b : ℕ) : Fin 2 := carry (M.U c * M.b c) a b

def yCarry (M : Model) (c a b : ℕ) : Fin 2 := carry (M.U c * (M.b c * M.p c) * M.b c) a b

def targetX (M : Model) (c n a b : ℕ) : ℕ :=
  complement (M.p c) (M.x c n) (xCarry M c a b).val

def targetY (M : Model) (c n a b : ℕ) : ℕ :=
  complement (M.p c) (M.y c n) (yCarry M c a b).val

lemma x_modEq {c a b n : ℕ} (hn : a+b=n) :
    M.x c a + M.x c b ≡ targetX M c n a b [MOD M.p c] := by
  simpa [Model.x, Model.block, targetX, xCarry, Nat.div_div_eq_div_mul] using
    (digit_target hn (Nat.mul_pos (M.U_pos c) (M.b_pos c)) (M.prime_p c).two_le)

lemma y_modEq {c a b n : ℕ} (hn : a+b=n) :
    M.y c a + M.y c b ≡ targetY M c n a b [MOD M.p c] := by
  simpa [Model.y, Model.block, targetY, yCarry, Nat.div_div_eq_div_mul, Nat.mul_assoc] using
    (digit_target hn (Nat.mul_pos (Nat.mul_pos (M.U_pos c) (Nat.mul_pos (M.b_pos c) (M.p_pos c)))
      (M.b_pos c)) (M.prime_p c).two_le)

lemma x_complement {c a b n : ℕ} (hn : a+b=n) :
    M.x c b = complement (M.p c) (targetX M c n a b) (M.x c a) := by
  apply Nat.ModEq.eq_of_lt_of_lt _ (M.x_lt c b) (Nat.mod_lt _ (M.p_pos c))
  apply complement_eq (M.x_lt c a).le
  rw [add_comm]
  exact x_modEq hn

lemma key_tags {t a a' c : ℕ} (hk : M.key t a = M.key t a') (hc : c ∈ M.wall t) :
    M.tag t c a = M.tag t c a' := by
  apply (List.map_inj_left.mp (congrArg Key.tags hk)) c
  apply List.mem_range'.mpr
  rcases mem_Ico.mp hc with ⟨h1,h2⟩
  exact ⟨c-M.left t, by omega, by simp; omega⟩

lemma key_label {t a a' : ℕ} (hk : M.key t a = M.key t a') (hkL : M.k t ∣ M.L t) :
    M.label t a = M.label t a' :=
  Nat.ModEq.of_dvd hkL (show a ≡ a' [MOD M.L t] from congrArg Key.lo hk)

lemma targetX_pinned {c t s n a b a' b' : ℕ} (hn : a+b=n) (hn' : a'+b'=n)
    (ha : M.key t a = M.key t a') (hb : M.key s b = M.key s b')
    (hc : c ∈ M.wall t ∩ M.wall s) (hb2 : 2 ≤ M.b c) :
    targetX M c n a b = targetX M c n a' b' := by
  unfold targetX xCarry
  rw [pinned_carry hn hn' (M.U_pos c) hb2
      (congrArg Prod.fst (key_tags ha (mem_inter.mp hc).1))
      (congrArg Prod.fst (key_tags hb (mem_inter.mp hc).2))]

lemma targetY_pinned {c t s n a b a' b' : ℕ} (hn : a+b=n) (hn' : a'+b'=n)
    (ha : M.key t a = M.key t a') (hb : M.key s b = M.key s b')
    (hc : c ∈ M.wall t ∩ M.wall s) (hb2 : 2 ≤ M.b c) :
    targetY M c n a b = targetY M c n a' b' := by
  unfold targetY yCarry
  have hqa := congrArg (fun v : ℕ × ℕ × ℕ => v.2.1) (key_tags ha (mem_inter.mp hc).1)
  have hqb := congrArg (fun v : ℕ × ℕ × ℕ => v.2.1) (key_tags hb (mem_inter.mp hc).2)
  change M.buf₁ c a = M.buf₁ c a' at hqa
  change M.buf₁ c b = M.buf₁ c b' at hqb
  simp only [Model.buf₁, Model.block, Nat.div_div_eq_div_mul] at hqa hqb
  rw [pinned_carry hn hn' (Nat.mul_pos (M.U_pos c) (Nat.mul_pos (M.b_pos c) (M.p_pos c)))
      hb2 hqa hqb]

lemma y_eq_decCoord {t a c : ℕ} (hra : M.raw t a) (hc : c ∈ M.wall t)
    (hs : (M.slope c (M.label t a) : ZMod (M.p c)) ≠ 0) :
    M.y c a = M.decCoord c (M.label t a) (M.x c a) :=
  (M.eq_decCoord_iff _ _ _ _ (M.y_lt c a) hs).mpr (hra c hc)

lemma root_of_pair {t s a b n c : ℕ} (hn : a+b=n) (hc : c ∈ M.wall t ∩ M.wall s)
    (hra : M.raw t a) (hrb : M.raw s b)
    (hsa : (M.slope c (M.label t a) : ZMod (M.p c)) ≠ 0)
    (hsb : (M.slope c (M.label s b) : ZMod (M.p c)) ≠ 0) :
    M.root c (M.label t a) (M.label s b) (targetX M c n a b) (targetY M c n a b) (M.x c a) := by
  refine ⟨M.x_lt _ _, ?_⟩
  rw [← x_complement hn, ← y_eq_decCoord hra (mem_inter.mp hc).1 hsa,
    ← y_eq_decCoord hrb (mem_inter.mp hc).2 hsb]
  exact (show M.y c a + M.y c b ≡ targetY M c n a b [MOD M.p c] from y_modEq hn).trans
    (Nat.mod_eq_of_lt (Nat.mod_lt _ (M.p_pos c)))

/-- Arithmetic hypotheses on active slopes in a pair of chart windows. -/
def ValidSlope (M : Model) (t s : ℕ) : Prop :=
  ∀ c ∈ M.wall t ∩ M.wall s, ∀ i < M.k t, ∀ j < M.k s,
    (M.slope c i : ZMod (M.p c)) ≠ 0 ∧ (M.slope c j : ZMod (M.p c)) ≠ 0

def ValidSlopeSum (M : Model) (t s : ℕ) : Prop :=
  ∀ c ∈ M.wall t ∩ M.wall s, ∀ i < M.k t, ∀ j < M.k s,
    (M.slope c i : ZMod (M.p c)) + M.slope c j ≠ 0

private lemma label_lt' (M : Model) (t a : ℕ) : M.label t a < M.k t :=
  Nat.mod_lt _ (M.k_pos t)

/-- Elementary reconstruction of a single mixed-radix block from its four digits. -/
lemma block_digits (M : Model) (c a : ℕ) :
    M.block c a % M.rad c = M.buf₀ c a + M.b c * M.x c a +
      M.b c * M.p c * M.buf₁ c a + M.b c * M.p c * M.b c * M.y c a := by
  have hr : M.rad c = (M.b c*M.p c*M.b c)*M.p c := by unfold Model.rad; ring
  rw [hr, Nat.mod_mul, Nat.mod_mul (a:=M.b c*M.p c) (b:=M.b c),
    Nat.mod_mul (a:=M.b c) (b:=M.p c)]
  rfl

/-- Two solutions with the same endpoint keys and the same first abscissa at
every shared prime factor have identical endpoints. This also handles disjoint
windows: below the overlap, a key fixes the low residue of one endpoint, and
above it a key fixes a quotient, on possibly opposite sides. -/
theorem ext_of_commonX {t s n a b a' b' : ℕ} (hn : a+b=n) (hn' : a'+b'=n)
    (ha : M.key t a = M.key t a') (hb : M.key s b = M.key s b')
    (hk : M.k t ∣ M.L t) (Hs : ValidSlope M t s) (hra : M.raw t a) (hra' : M.raw t a')
    (hX : ∀ c ∈ M.wall t ∩ M.wall s, M.x c a = M.x c a') :
    (a,b)=(a',b') := by
  have hmod {q : ℕ} : a+b ≡ a'+b' [MOD q] := by rw [hn,hn']
  have hlt : a ≡ a' [MOD M.U (M.left t)] := congrArg Key.lo ha
  have hls : a ≡ a' [MOD M.U (M.left s)] :=
    (show b ≡ b' [MOD M.L s] from congrArg Key.lo hb).add_right_cancel hmod
  have hk' := key_label ha hk
  have bEq (c : ℕ) (hc : c ∈ M.wall t ∩ M.wall s) :
      M.block c a % M.rad c = M.block c a' % M.rad c := by
    have ht := key_tags ha (mem_inter.mp hc).1
    have h0 : M.buf₀ c a = M.buf₀ c a' := congrArg Prod.fst ht
    have h1 : M.buf₁ c a = M.buf₁ c a' := congrArg (fun T : ℕ × ℕ × ℕ => T.2.1) ht
    have hs := (Hs c hc _ (label_lt' M t a) _ (label_lt' M s b)).1
    have hy : M.y c a = M.y c a' := by
      rw [y_eq_decCoord hra (mem_inter.mp hc).1 hs,
        y_eq_decCoord hra' (mem_inter.mp hc).1 (hk' ▸ hs), hk', hX c hc]
    rw [block_digits, block_digits, h0,h1,hX c hc,hy]
  have step (d : ℕ) (hd : d ≤ min t s) : a ≡ a' [MOD M.U d] := by
    induction d with
    | zero => exact hlt.of_dvd (M.U_dvd_U (Nat.zero_le _))
    | succ d ih =>
      by_cases ht : d+1 ≤ M.left t
      · exact hlt.of_dvd (M.U_dvd_U ht)
      by_cases hs : d+1 ≤ M.left s
      · exact hls.of_dvd (M.U_dvd_U hs)
      have hc : d ∈ M.wall t ∩ M.wall s := mem_inter.mpr
        ⟨mem_Ico.mpr ⟨by omega,by omega⟩,mem_Ico.mpr ⟨by omega,by omega⟩⟩
      have hq := bEq d hc
      change a / M.U d % M.rad d = a' / M.U d % M.rad d at hq
      rw [M.U_succ, Nat.ModEq, Nat.mod_mul, Nat.mod_mul, ih (by omega), hq]
  rcases le_total t s with hts|hst
  · have hl : a ≡ a' [MOD M.U t] := step t (by omega)
    have hu : a / M.U t = a' / M.U t := congrArg Key.hi ha
    have h := Nat.div_add_mod a (M.U t)
    rw [hu,hl] at h
    have := Nat.div_add_mod a' (M.U t)
    exact Prod.ext (by omega) (by omega)
  · have hl : b ≡ b' [MOD M.U s] := (step s (by omega)).add_left_cancel hmod
    have hu : b / M.U s = b' / M.U s := congrArg Key.hi hb
    have h := Nat.div_add_mod b (M.U s)
    rw [hu,hl] at h
    have := Nat.div_add_mod b' (M.U s)
    exact Prod.ext (by omega) (by omega)

/-- Geometric data supplied by membership in an edge fiber. -/
structure Endpoint (M : Model) (n t s : ℕ) (i j : Key) (e : ℕ × ℕ) : Prop where
  total : e.1+e.2=n
  rawA : M.raw t e.1
  rawB : M.raw s e.2
  keyA : M.key t e.1 = i
  keyB : M.key s e.2 = j

variable {t s n : ℕ} {i j : Key} {e f : ℕ × ℕ}

theorem root_at_anchor (he : Endpoint M n t s i j e) (hf : Endpoint M n t s i j f)
    (hkt : M.k t ∣ M.L t) (hks : M.k s ∣ M.L s) (Hs : ValidSlope M t s)
    {c : ℕ} (hc : c ∈ M.wall t ∩ M.wall s) (hb : 2 ≤ M.b c) :
    M.root c (M.label t e.1) (M.label s e.2) (targetX M c n e.1 e.2) (targetY M c n e.1 e.2)
      (M.x c f.1) := by
  have ha := he.keyA.trans hf.keyA.symm
  have hb' := he.keyB.trans hf.keyB.symm
  rw [key_label ha hkt, key_label hb' hks,
    targetX_pinned he.total hf.total ha hb' hc hb,
    targetY_pinned he.total hf.total ha hb' hc hb]
  rcases Hs c hc _ (label_lt' M t f.1) _ (label_lt' M s f.2) with ⟨hu,hv⟩
  exact root_of_pair hf.total hc hf.rawA hf.rawB hu hv

theorem eq_of_good (he : Endpoint M n t s i j e) (hf : Endpoint M n t s i j f)
    (hkt : M.k t ∣ M.L t) (hks : M.k s ∣ M.L s) (Hs : ValidSlope M t s)
    (hb : ∀ c ∈ M.wall t ∩ M.wall s, 2 ≤ M.b c) (hg : ¬ M.bad n t s e.1 e.2) : e=f := by
  have ha := he.keyA.trans hf.keyA.symm
  apply ext_of_commonX he.total hf.total ha (he.keyB.trans hf.keyB.symm) hkt Hs he.rawA hf.rawA
  intro c hc
  by_contra hne
  apply hg ⟨c,hc,xCarry M c e.1 e.2,yCarry M c e.1 e.2, M.x c e.1, M.x c f.1,
    root_at_anchor he he hkt hks Hs hc (hb c hc), root_at_anchor he hf hkt hks Hs hc (hb c hc),
    hne, ?_⟩
  have ht := congrArg (fun T : ℕ × ℕ × ℕ => T.2.2) (key_tags ha (mem_inter.mp hc).1)
  change M.hue c (M.label t e.1) (M.x c e.1) = M.hue c (M.label t f.1) (M.x c f.1) at ht
  simpa only [← key_label ha hkt] using ht

noncomputable def fiber (M : Model) (n t s : ℕ) (keep : ℕ → ℕ → Prop) (i j : Key) :
    Finset (ℕ × ℕ) := by
  classical
  exact (M.pairs n t s keep).filter (fun e => M.key t e.1 = i ∧ M.key s e.2 = j)

lemma fiber_mem {keep : ℕ → ℕ → Prop} (h : e ∈ fiber M n t s keep i j) :
    e ∈ M.pairs n t s keep ∧ Endpoint M n t s i j e := by
  classical
  obtain ⟨hp,ht,hs⟩ := mem_filter.mp h
  refine ⟨hp,?_⟩
  obtain ⟨han,_,_,_,_,hra,hrb,_⟩ := mem_filter.mp hp
  exact ⟨by simpa using han,hra,hrb,ht,hs⟩

end Erdos66.Roll.Brick31

namespace Erdos66.Roll.Model
open Finset Brick31

variable (M : Model) (n t s : ℕ) (keep : ℕ → ℕ → Prop) (i j : Key)

/-- Every pair of good key cells has at most one representation, regardless of
which additional restrictions are placed on the ordered pairs. -/
theorem edges_le_one_of_good (hkt : M.k t ∣ M.L t) (hks : M.k s ∣ M.L s)
    (hbuf : ∀ c ∈ M.wall t ∩ M.wall s, 2 ≤ M.b c)
    (Hs : ValidSlope M t s)
    (hgood : ∀ e ∈ M.pairs n t s keep, ¬ M.bad n t s e.1 e.2) :
    M.edges t s (M.pairs n t s keep) i j ≤ 1 := by
  classical
  change (fiber M n t s keep i j).card ≤ 1
  apply card_le_one.mpr
  intro e he f hf
  exact eq_of_good (fiber_mem he).2 (fiber_mem hf).2 hkt hks Hs hbuf (hgood e (fiber_mem he).1)

/-- Any pair of key cells has at most two abscissa choices per shared chart.
No cost is incurred at the portions belonging to just one wall. -/
theorem edges_le_two_pow (hkt : M.k t ∣ M.L t) (hks : M.k s ∣ M.L s)
    (hbuf : ∀ c ∈ M.wall t ∩ M.wall s, 2 ≤ M.b c)
    (Hs : ValidSlope M t s) (Hsum : ValidSlopeSum M t s) :
    M.edges t s (M.pairs n t s keep) i j ≤ 2 ^ (M.wall t ∩ M.wall s).card := by
  classical
  let F := fiber M n t s keep i j
  let Q := M.wall t ∩ M.wall s
  change F.card ≤ 2 ^ Q.card
  by_cases hF : F.Nonempty
  · obtain ⟨e,he⟩ := hF
    have he' := (fiber_mem he).2
    let R (c : ↥Q) := M.rootFinset c (M.label t e.1) (M.label s e.2)
      (targetX M c n e.1 e.2) (targetY M c n e.1 e.2)
    let code (v : ↥F) (c : ↥Q) : ↥(R c) := ⟨M.x c v.1.1,
      M.mem_rootFinset.mpr (root_at_anchor he' (fiber_mem v.2).2 hkt hks Hs c.2 (hbuf c c.2))⟩
    have hinj : Function.Injective code := by
      intro v w hvw
      have hv := (fiber_mem v.2).2
      have hw := (fiber_mem w.2).2
      apply Subtype.ext
      apply ext_of_commonX hv.total hw.total (hv.keyA.trans hw.keyA.symm) (hv.keyB.trans hw.keyB.symm)
        hkt Hs hv.rawA hw.rawA
      intro c hc
      exact congrArg Subtype.val (congrFun hvw (⟨c,hc⟩ : ↥Q))
    calc
      F.card = Fintype.card ↥F := (Fintype.card_coe F).symm
      _ ≤ Fintype.card ((c : ↥Q) → ↥(R c)) := Fintype.card_le_of_injective code hinj
      _ = ∏ c, (R c).card := by simp [Fintype.card_pi]
      _ ≤ ∏ _c : ↥Q, 2 := by
        apply Finset.prod_le_prod (by simp)
        intro c _
        have ht : M.label t e.1 < M.k t := Nat.mod_lt _ (M.k_pos t)
        have hs : M.label s e.2 < M.k s := Nat.mod_lt _ (M.k_pos s)
        have hH := Hs c c.2 _ ht _ hs
        exact M.card_rootFinset_le_two _ _ _ _ _ hH.1 hH.2
          (Hsum c c.2 _ ht _ hs)
      _ = 2 ^ Q.card := by simp
  · simp [not_nonempty_iff_eq_empty.mp hF]

end Erdos66.Roll.Model

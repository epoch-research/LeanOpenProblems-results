import Submission.Play

/-!
# Realizing the projection pattern from two simple trajectories

`stamp` counts steps in a block starting at zero; `place` does the same
inside a letter. Only strictly positive step counts give new positions.
In particular, the boundary at zero is the previous boundary (or the
common start). `tilePos` numbers the points of each letter in its own
forward direction, undoing the reversal of the odd occurrences.
-/

namespace EP713
noncomputable section
variable {X V : Type} {G : SimpleGraph V} {k : ℕ} [NeZero k]

namespace Realize

def lastStep (k : ℕ) [NeZero k] : Fin (6*k) :=
  ⟨6*k-1, by have := NeZero.pos k; omega⟩

lemma lastStep_succ (k : ℕ) [NeZero k] : (lastStep k).val + 1 = 6*k := by
  exact Nat.sub_add_cancel (by have := NeZero.pos k; omega)

def stamp (k : ℕ) [NeZero k] (l : Bool × Fin 5) (r : ℕ) : Pos (6*k) :=
  if r = 0 then
    if l.2 ≠ 0 then some (l.1, l.2-1, lastStep k) else none
  else if hr : r ≤ 6*k then
    some (l.1, l.2, ⟨r-1, by have := NeZero.pos k; omega⟩)
  else none

lemma stamp_pos (l : Bool × Fin 5) {r : ℕ} (hr : 0 < r) (hu : r ≤ 6*k) :
    stamp k l r = some (l.1, l.2, ⟨r-1, by omega⟩) := by
  simp only [stamp, if_neg hr.ne', dif_pos hu]

def place (k : ℕ) [NeZero k] (l : Bool × Fin 5) (j : Fin 6) (r : ℕ) : Pos (6*k) :=
  stamp k l (j.val*k + r)

omit [NeZero k] in
lemma place_bound (j : Fin 6) {r : ℕ} (hr : r ≤ k) : j.val*k + r ≤ 6*k := by
  have h := Nat.mul_le_mul_right k j.isLt
  rw [Nat.succ_mul] at h
  omega

lemma place_ne_none (l : Bool × Fin 5) (j : Fin 6) {r : ℕ} (hr : 0 < r) (hu : r ≤ k) :
    place k l j r ≠ none := by
  rw [place, stamp_pos l (by omega) (place_bound j hu)]
  nofun

lemma place_inj {l l' : Bool × Fin 5} {j j' : Fin 6} {r r' : ℕ}
    (hr : 0 < r) (hu : r ≤ k) (hr' : 0 < r') (hu' : r' ≤ k)
    (h : place k l j r = place k l' j' r') : l = l' ∧ j = j' ∧ r = r' := by
  rw [place, place, stamp_pos l (by omega) (place_bound j hu),
    stamp_pos l' (by omega) (place_bound j' hu')] at h
  simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  refine ⟨Prod.ext h.1 h.2.1, ?_⟩
  rcases lt_trichotomy j.val j'.val with hlt | heq | hgt
  · have := Nat.mul_le_mul_right k hlt
    rw [Nat.succ_mul] at this
    omega
  · have hj := Fin.ext heq
    subst j'
    exact ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_right k hgt
    rw [Nat.succ_mul] at this
    omega

/-- The positions just after letters, including the common start. -/
def jointPos (k : ℕ) [NeZero k] : Joint → Pos (6*k)
  | none => none
  | some (w,i,j) => place k (w,i) j k

lemma jointPos_inj (k : ℕ) [NeZero k] : Function.Injective (jointPos k) := by
  have hk := NeZero.pos k
  rintro (_ | ⟨w,i,j⟩) (_ | ⟨w',i',j'⟩) h
  · rfl
  · exact (place_ne_none (w',i') j' hk le_rfl h.symm).elim
  · exact (place_ne_none (w,i) j hk le_rfl h).elim
  · obtain ⟨hl, hj, _⟩ := place_inj (l := (w,i)) (j := j) (l' := (w',i')) (j' := j')
      hk le_rfl hk le_rfl h
    simp only [Prod.mk.injEq] at hl
    rw [hl.1, hl.2, hj]

lemma place_zero (k : ℕ) [NeZero k] (l : Bool × Fin 5) (j : Fin 6) :
    place k l j 0 = jointPos k (prior l.1 l.2 j) := by
  by_cases hj : j = 0
  · subst j
    by_cases hi : l.2 = 0
    · simp [place, stamp, prior, jointPos, hi]
    have hf : (5 : Fin 6).val*k + k = 6*k := by rw [← Nat.succ_mul]; rfl
    simp only [prior, ne_eq, not_true_eq_false, if_false, if_pos hi, jointPos,
      place, Fin.val_zero, zero_mul, zero_add, hf]
    rw [stamp_pos _ (by have := NeZero.pos k; omega) le_rfl]
    simp only [stamp, if_true, if_pos hi, lastStep]
  · have hj' : 1 ≤ j.val := by omega
    simp only [prior, if_pos hj, jointPos, place, Nat.add_zero]
    rw [← Nat.succ_mul, Fin.val_sub_one_of_ne_zero hj, Nat.succ_eq_add_one, Nat.sub_add_cancel hj']

lemma location_inj : ∀ a b : Fin 5, ∀ i j, location a i = location b j → a = b ∧ i = j := by
  decide

lemma offset_inj : ∀ a b : Fin 3, ∀ i j, offset a i = offset b j → a = b ∧ i = j := by
  decide

def stride (k : ℕ) (j : Fin 6) (m : ℕ) := if j.val % 2 = 0 then m else k-m

def tilePos (k : ℕ) [NeZero k] (a : Letter) (m : ℕ) (o : Occ) : Pos (6*k) :=
  place k (location a.1 o.1) (offset a.2 o.2) (stride k (offset a.2 o.2) m)

lemma tilePos_start (k : ℕ) [NeZero k] (a : Letter) (o : Occ) :
    tilePos k a 0 o = jointPos k (port a false o) := by
  by_cases he : (offset a.2 o.2).val % 2 = 0
  · simp [tilePos, stride, port, he, place_zero]
  · have ho : (offset a.2 o.2).val % 2 = 1 := by omega
    simp [tilePos, stride, port, ho, jointPos]

lemma tilePos_finish (k : ℕ) [NeZero k] (a : Letter) (o : Occ) :
    tilePos k a k o = jointPos k (port a true o) := by
  by_cases he : (offset a.2 o.2).val % 2 = 0
  · simp [tilePos, stride, port, he, jointPos]
  · have ho : (offset a.2 o.2).val % 2 = 1 := by omega
    simp [tilePos, stride, port, ho, place_zero]

omit [NeZero k] in
lemma stride_inner (j : Fin 6) {m : ℕ} (hm : 0 < m) (hu : m < k) :
    0 < stride k j m ∧ stride k j m < k := by
  unfold stride
  split <;> omega

lemma tilePos_ne_joint (a : Letter) {m : ℕ} (hm : 0 < m) (hu : m < k) (o : Occ) (v : Joint) :
    tilePos k a m o ≠ jointPos k v := by
  obtain ⟨hl, hh⟩ := stride_inner (offset a.2 o.2) hm hu
  rcases v with _ | ⟨w,i,j⟩
  · exact place_ne_none _ _ hl hh.le
  · simp only [tilePos, jointPos]
    intro he
    exact hh.ne (place_inj hl hh.le (NeZero.pos k) le_rfl he).2.2

lemma tilePos_inner_inj {a b : Letter} {m n : ℕ} {o r : Occ}
    (hm : 0 < m) (hu : m < k) (hn : 0 < n) (hv : n < k)
    (h : tilePos k a m o = tilePos k b n r) : a = b ∧ m = n ∧ o = r := by
  obtain ⟨hl, hh⟩ := stride_inner (offset a.2 o.2) hm hu
  obtain ⟨hl', hh'⟩ := stride_inner (offset b.2 r.2) hn hv
  unfold tilePos at h
  obtain ⟨h₁, h₂, h₃⟩ := place_inj hl hh.le hl' hh'.le h
  obtain ⟨ha, ho⟩ := location_inj _ _ _ _ h₁
  obtain ⟨hb, hr⟩ := offset_inj _ _ _ _ h₂
  refine ⟨Prod.ext ha hb, ?_, Prod.ext ho hr⟩
  rw [h₂] at h₃
  unfold stride at h₃
  split at h₃ <;> omega

/-- For a fixed letter, the prescribed end ports are distinct as well. -/
lemma tilePos_inj (a : Letter) {m n : ℕ} {o r : Occ} (hm : m ≤ k) (hn : n ≤ k)
    (h : tilePos k a m o = tilePos k a n r) : m = n ∧ o = r := by
  have classify (t : ℕ) (ht : t ≤ k) (u : Occ) :
      (0 < t ∧ t < k) ∨ ∃ b : Bool, t = (if b then k else 0) ∧
        tilePos k a t u = jointPos k (port a b u) := by
    by_cases h₀ : t = 0
    · subst t; exact .inr ⟨false, rfl, tilePos_start _ _ _⟩
    by_cases h₁ : t = k
    · subst t; exact .inr ⟨true, rfl, tilePos_finish _ _ _⟩
    exact .inl (by omega)
  rcases classify m hm o with ⟨hm₁, hm₂⟩ | ⟨b, hb, hb'⟩ <;>
    rcases classify n hn r with ⟨hn₁, hn₂⟩ | ⟨c, hc, hc'⟩
  · exact (tilePos_inner_inj hm₁ hm₂ hn₁ hn₂ h).2
  · exact (tilePos_ne_joint a hm₁ hm₂ o _ (h.trans hc')).elim
  · exact (tilePos_ne_joint a hn₁ hn₂ r _ (h.symm.trans hb')).elim
  · have hp : (b, o) = (c, r) := port_injective a (jointPos_inj k (hb'.symm.trans (h.trans hc')))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨hb.trans hc.symm, rfl⟩

/-! Evaluating the permutations at the positions above. -/

lemma showAt_terminal (p : Chart G X) (s : Deal k V) (x : X) (w : Bool)
    (i : Fin (6*k)) (hi : i.val+1 = 6*k) :
    showAt p s x (some (w,4,i)) = wingPerm (run (k := k) p.F (6*k)) w s x := by
  simp only [showAt, visit, hi]
  cases w <;> rfl

lemma showAt_inj {p : Chart G X} {s : Deal k V} {x : X} (h : Sound p s x)
    (hne : wingPerm (run (k:=k) p.F (6*k)) false s x ≠ wingPerm (run (k:=k) p.F (6*k)) true s x) :
    Function.Injective (showAt p s x) := by
  intro z u heq
  by_contra hz
  have ht : Terminal z ∧ Terminal u := by
    by_contra hn
    exact h.apart z u hz hn heq
  obtain ⟨⟨w, i, hi, rfl⟩, ⟨v, j, hj, rfl⟩⟩ := ht
  rw [showAt_terminal p s x w i hi, showAt_terminal p s x v j hj] at heq
  have hw : w = v := by
    cases w <;> cases v
    · rfl
    · exact (hne heq).elim
    · exact (hne heq.symm).elim
    · rfl
  have hij : i = j := Fin.ext (by omega)
  exact hz (by rw [hw, hij])

lemma showAt_stamp_zero (p : Chart G X) (s : Deal k V) (x : X) (w : Bool) (i : Fin 5) :
    showAt p s x (stamp k (w,i) 0) = before (run p.F (6*k)) s w i x := by
  simp only [showAt, stamp, if_true]
  split
  · simp only [visit, lastStep_succ]
    fin_cases i <;> cases w <;> first | rfl | contradiction
  · next h =>
    have : i = 0 := by simpa using h
    subst i
    rfl

lemma showAt_stamp (p : Chart G X) (s : Deal k V) (x : X) (l : Bool × Fin 5)
    {r : ℕ} (hr : r ≤ 6*k) :
    showAt p s x (stamp k l r) =
      run p.F r (fiveGet s (slot l.1 l.2)) (before (run p.F (6*k)) s l.1 l.2 x) := by
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · exact showAt_stamp_zero p s x l.1 l.2
  · rw [stamp_pos l hpos hr]
    simp only [showAt, visit, Nat.sub_add_cancel hpos, Equiv.Perm.mul_apply]

def row (j : Fin 6) : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩

lemma slot_location : ∀ (a : Fin 5) (i : Bool), slot (location a i).1 (location a i).2 = a := by
  decide

lemma row_offset : ∀ (b : Fin 3) (i : Bool), row (offset b i) = b := by decide

lemma read_stride (a : Codes k V) (j : Fin 6) {t : ℕ} (ht : t < k) :
    readCenter a (j.val*k+t) =
      a (row j) (if j.val%2 = 0 then ⟨t,ht⟩ else ⟨k-1-t, by omega⟩) := by
  simp only [readCenter, row, Nat.mul_comm j.val k, Nat.mul_add_div (NeZero.pos k),
    Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-- In either traversal direction, a step numbered in the letter's own
order acts by the same projection. -/
lemma run_stride (F : V → Equiv.Perm X) (he : k%2 = 0) (a : Codes k V)
    (j : Fin 6) {i : ℕ} (hi : i < k) :
    run F (j.val*k + stride k j (i+1)) a =
      project F i (a (row j) ⟨i,hi⟩) * run F (j.val*k + stride k j i) a := by
  unfold stride
  by_cases hj : j.val%2 = 0
  · have hp : (j.val*k+i)%2 = i%2 := by
      rw [Nat.add_mod, Nat.mul_mod j.val k, he]
      simp
    rw [if_pos hj, if_pos hj, Nat.add_succ, run, read_stride _ _ hi, if_pos hj]
    simp only [project, hp]
  · have hr : k-1-i < k := by omega
    have hread : readCenter a (j.val*k+(k-1-i)) = a (row j) ⟨i,hi⟩ := by
      rw [read_stride a j hr, if_neg hj]
      congr 1
      exact Fin.ext (by simp only; omega)
    have hp (c : V) : project F (j.val*k+(k-1-i)) c = (project F i c)⁻¹ := by
      have hp' : (j.val*k+(k-1-i))%2 = 0 ↔ i%2 ≠ 0 := by
        rw [Nat.add_mod, Nat.mul_mod j.val k, he, mul_zero]
        omega
      by_cases hi' : i%2 = 0 <;> simp [project, hp', hi']
    rw [if_neg hj, if_neg hj, show k-(i+1) = k-1-i by omega,
      show k-i = k-1-i+1 by omega, Nat.add_succ, run, hread, hp, mul_inv_cancel_left]

def code (k : ℕ) [NeZero k] (a : Letter) (i : ℕ) : Key k :=
  (a, ⟨i%k, Nat.mod_lt _ (NeZero.pos k)⟩)

def idx (p : Chart G X) (s : Deal k V) (x : X) (a : Letter) (i : ℕ) (o : Occ) : X :=
  showAt p s x (tilePos k a i o)

lemma idx_next (p : Chart G X) (he : k%2 = 0) (s : Deal k V) (x : X)
    (a : Letter) {i : ℕ} (hi : i < k) (o : Occ) :
    idx p s x a (i+1) o = project p.F i (keyVal s (code k a i)) (idx p s x a i o) := by
  have hb (j : Fin 6) {t : ℕ} (ht : t ≤ k) : j.val*k + stride k j t ≤ 6*k := by
    apply place_bound
    unfold stride
    split <;> omega
  unfold idx tilePos place
  rw [showAt_stamp p s x _ (hb _ hi), showAt_stamp p s x _ (hb _ hi.le),
    run_stride p.F he _ _ hi, Equiv.Perm.mul_apply, slot_location, row_offset]
  simp only [keyVal, code, Nat.mod_eq_of_lt hi]

/-- The respective endpoints of a step on the `f` and `g` carriers. -/
def onF (i : ℕ) := if i%2 = 0 then i else i+1
def onG (i : ℕ) := if i%2 = 0 then i+1 else i

lemma idx_step (p : Chart G X) (he : k%2 = 0) (s : Deal k V) (x : X)
    (a : Letter) {i : ℕ} (hi : i < k) (o : Occ) :
    p.F (keyVal s (code k a i)) (idx p s x a (onF i) o) = idx p s x a (onG i) o := by
  have hn := idx_next p he s x a hi o
  by_cases h : i%2 = 0
  · simpa only [onF, onG, project, if_pos h] using hn.symm
  · simp only [onF, onG, project, if_neg h] at hn ⊢
    rw [hn]
    exact Equiv.apply_symm_apply _ _

/-! The vertices of the witness. Each transversal is specified by its
center and its endpoint on `f`. -/

def joints (p : Chart G X) (s : Deal k V) (x : X) (v : Joint) :=
  p.f (showAt p s x (jointPos k v))

def tile (p : Chart G X) (s : Deal k V) (x : X) (a : Letter) : Tile V where
  p i o := if i%2 = 0 then p.f (idx p s x a i o) else p.g (idx p s x a i o)
  t i o := p.t (keyVal s (code k a i)) (idx p s x a (onF i) o)
  c i := keyVal s (code k a i)

structure Ready (p : Chart G X) (s : Deal k V) (x : X) : Prop where
  even : k%2 = 0
  safe : Safe p s
  ok : Allowed p s x
  inj : Function.Injective (showAt p s x)

namespace Ready
variable {p : Chart G X} {s : Deal k V} {x : X} (h : Ready p s x)
include h

lemma on_l (z : Pos (6*k)) : G.Adj p.L (p.f (showAt p s x z)) :=
  (p.left _ _ (h.ok ((0,0),0) z)).1

lemma step_ok (a : Letter) (i : ℕ) (o : Occ) :
    p.ok (keyVal s (code k a i)) (idx p s x a (onF i) o) :=
  h.ok _ (tilePos k a (onF i) o)

lemma on_g (a : Letter) {i : ℕ} (hi : i < k) (o : Occ) :
    G.Adj p.M (p.g (idx p s x a (onG i) o)) ∧
      G.Adj ((tile p s x a).t i o) (p.g (idx p s x a (onG i) o)) := by
  have hr := p.right _ _ (h.step_ok a i o)
  rw [idx_step p h.even s x a hi o] at hr
  exact hr

lemma on_car (a : Letter) {i : ℕ} (hi : i ≤ k) (o : Occ) :
    G.Adj (carrier p.L p.M i) ((tile p s x a).p i o) := by
  by_cases he : i%2 = 0
  · simp only [tile, carrier, if_pos he]
    exact h.on_l (tilePos k a i o)
  · have hi' : i < k := by have := h.even; omega
    simpa only [tile, carrier, onG, if_neg he] using (h.on_g a hi' o).1

lemma edges (a : Letter) {i : ℕ} (hi : i < k) (o : Occ) :
    G.Adj ((tile p s x a).t i o) ((tile p s x a).p i o) ∧
      G.Adj ((tile p s x a).t i o) ((tile p s x a).p (i+1) o) := by
  have hf := (p.left _ _ (h.step_ok a i o)).2
  have hg := (h.on_g a hi o).2
  by_cases he : i%2 = 0
  · have he' : (i+1)%2 ≠ 0 := by omega
    simpa only [tile, onF, onG, if_pos he, if_neg he'] using And.intro hf hg
  · have he' : (i+1)%2 = 0 := by omega
    simpa only [tile, onF, onG, if_neg he, if_pos he'] using And.intro hg hf

lemma pp_pos {a b : Letter} {i j : ℕ} {o r : Occ}
    (e : (tile p s x a).p i o = (tile p s x b).p j r) :
    tilePos k a i o = tilePos k b j r := by
  apply h.inj
  simp only [tile] at e
  split_ifs at e
  · exact p.fi e
  · exact (p.fg _ _ e).elim
  · exact (p.fg _ _ e.symm).elim
  · exact p.gi e

/-- Since `k` is even, every `g` endpoint lies strictly inside its letter.
Thus the `g` endpoint determines the letter and occurrence; the `f` endpoint
then distinguishes the two steps incident to that `g` endpoint. -/
lemma tt {a b : Letter} {i j : ℕ} {o r : Occ} (hi : i < k) (hj : j < k)
    (e : (tile p s x a).t i o = (tile p s x b).t j r) : a = b ∧ i = j ∧ o = r := by
  obtain ⟨hef, heg⟩ := p.uniq _ _ _ _ (h.step_ok a i o) (h.step_ok b j r) e
  rw [idx_step p h.even s x a hi o, idx_step p h.even s x b hj r] at heg
  have bounds {m : ℕ} (hm : m < k) : onF m ≤ k ∧ 0 < onG m ∧ onG m < k := by
    have := h.even
    unfold onF onG
    split <;> omega
  obtain ⟨hi₁, hi₂, hi₃⟩ := bounds hi
  obtain ⟨hj₁, hj₂, hj₃⟩ := bounds hj
  unfold idx at hef heg
  obtain ⟨rfl, hg, rfl⟩ := tilePos_inner_inj hi₂ hi₃ hj₂ hj₃ (h.inj heg)
  have hf := (tilePos_inj a hi₁ hj₁ (h.inj hef)).1
  refine ⟨rfl, ?_, rfl⟩
  unfold onF at hf
  unfold onG at hg
  split_ifs at hf hg <;> omega

lemma cc {a b : Letter} {i j : ℕ} (hi : i < k) (hj : j < k)
    (e : (tile p s x a).c i = (tile p s x b).c j) : a = b ∧ i = j := by
  change keyVal s (code k a i) = keyVal s (code k b j) at e
  simpa only [code, Prod.mk.injEq, Fin.mk.injEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
    using h.safe.inj e

lemma pt (a b : Letter) (i j : ℕ) (o r : Occ) :
    (tile p s x a).p i o ≠ (tile p s x b).t j r := by
  simp only [tile]
  split
  · exact (p.tf _ _ (h.step_ok b j r) _).symm
  · exact (p.tg _ _ (h.step_ok b j r) _).symm

lemma pc (a b : Letter) (i j : ℕ) (o : Occ) :
    (tile p s x a).p i o ≠ (tile p s x b).c j := by
  simp only [tile]
  split
  · exact (h.safe.lf _ _).symm
  · exact (h.safe.rg _ _).symm

lemma tc (a b : Letter) (i j : ℕ) (o : Occ) :
    (tile p s x a).t i o ≠ (tile p s x b).c j := by
  by_cases he : code k a i = code k b j
  · simp only [tile, ← he]
    exact (p.center _ _ (h.step_ok a i o)).ne
  · exact (h.safe.lt _ _ (Ne.symm he) _).symm

lemma valid (a : Letter) : (tile p s x a).Valid G p.L p.M k where
  on_car _ hi o := h.on_car a hi o
  left _ hi o := (h.edges a hi o).1
  right _ hi o := (h.edges a hi o).2
  center i _ o := p.center _ _ (h.step_ok a i o)
  pp _ _ hi hj _ _ e := tilePos_inj a hi hj (h.pp_pos e)
  tt _ _ hi hj _ _ e := (h.tt hi hj e).2
  cc _ _ hi hj e := (h.cc hi hj e).2
  pt i j _ _ o r := h.pt a a i j o r
  pc i j _ _ o := h.pc a a i j o
  tc i j _ _ o := h.tc a a i j o
  p_car i _ o := by
    simp only [tile]
    split
    · exact p.fcar _
    · exact p.gcar _
  t_car i _ o := p.tcar _ _ (h.step_ok a i o)
  c_car i _ := h.safe.car (code k a i)

lemma separate (a : Letter) (z : V) (hz : (tile p s x a).Inner k z) (v : Joint) :
    z ≠ joints p s x v := by
  rcases hz with ⟨i, _, rfl⟩ | ⟨i, o, _, rfl⟩ | ⟨i, o, hi, hu, rfl⟩
  · exact h.safe.lf (code k a i) _
  · exact p.tf _ _ (h.step_ok a i o) _
  · simp only [tile, joints]
    split
    · intro he
      exact tilePos_ne_joint a hi hu o v (h.inj (p.fi he))
    · exact (p.fg _ _).symm

lemma apart (a b : Letter) (hne : a ≠ b) (z : V) (ha : (tile p s x a).Inner k z) :
    ¬ (tile p s x b).Inner k z := by
  intro hb
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, o, hi, rfl⟩ | ⟨i, o, hi₀, hi, rfl⟩ <;>
    rcases hb with ⟨j, hj, e⟩ | ⟨j, r, hj, e⟩ | ⟨j, r, hj₀, hj, e⟩
  · exact hne (h.cc hi hj e.symm).1
  · exact h.tc b a j i r e
  · exact h.pc b a j i r e
  · exact h.tc a b i j o e.symm
  · exact hne (h.tt hi hj e.symm).1
  · exact h.pt b a j i r o e
  · exact h.pc a b i j o e.symm
  · exact h.pt a b i j o r e.symm
  · exact hne (tilePos_inner_inj hi₀ hi hj₀ hj (h.pp_pos e.symm)).1

lemma realizes : Realizes G k p.L p.M (joints p s x) (tile p s x) where
  lm := p.lm
  distinct := p.fi.comp (h.inj.comp (jointPos_inj k))
  car _ := p.fcar _
  on_l v := h.on_l (jointPos k v)
  valid := h.valid
  start a o := by simp [tile, idx, joints, tilePos_start]
  finish a o := by simp [tile, idx, joints, h.even, tilePos_finish]
  separate := h.separate
  apart := h.apart

end Ready
end Realize

theorem sound_realizes (p : Chart G X) (he : k%2=0) (s : Deal k V) (x : X) (h : Sound p s x)
    (hne : wingPerm (run (k:=k) p.F (6*k)) false s x ≠ wingPerm (run (k:=k) p.F (6*k)) true s x) :
    Contains G k := by
  have hr : Realize.Ready p s x := ⟨he, h.safe, h.ok, Realize.showAt_inj h hne⟩
  exact ⟨p.L, p.M, Realize.joints p s x, Realize.tile p s x, hr.realizes⟩

end
end EP713

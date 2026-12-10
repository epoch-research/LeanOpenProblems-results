import Submission.Frame
import Submission.Fiber

/-!
# Address recursion and the triangle test

At each layer we keep rows of vertices with an address word. To survive at a later
layer, the intervening letters must be the successive block labels of the head of
the row. All words are installed at birth *after* thinning the incoming color
tables. This makes it possible to use a single vertex with prescribed letters at
every intervening layer, including at limits.
-/

namespace E595

universe u

namespace Fusion

/-- `p` enumerates homogeneous twins; `e` selects blocks with the same spectra. -/
structure Stage (I X T V : Type u) where
  e : X ↪ Blocks I X T
  p : Blocks I X T → Twins I X T → V
  s : Blocks I X T → V → ℕ

variable {I X T V : Type u} [LinearOrder I]

abbrev Hist (I X T V : Type u) [LinearOrder I] (k : I) :=
  (j : I) → j < k → Stage I X T V

/-- An entry of the new row belongs to the block selected by its tail. -/
def birth (S : Stage I X T V) (l : T → X) (t : T) (z : Words I X T) : V :=
  S.p (S.e (l t)) (t,z)

def Live {k : I} (h : Hist I X T V k) (r : T → X) (i : I) (t : T) (z : Words I X T) : Prop :=
  ∀ j, i < j → ∀ hj : j < k, z j = (h j hj).e (r t)

/-- Port `(i,t,z)` at block `b`: old, still live, and carrying `b` at this layer. -/
noncomputable def trace {k : I} (h : Hist I X T V k) (l r : T → X)
    (b : Blocks I X T) (q : Ports I X T) : Option V := by
  classical
  exact if hi : q.1 < k then
    if Live h r q.1 q.2.1 q.2.2 ∧ q.2.2 k = b then
      some (birth (h _ hi) l q.2.1 q.2.2) else none
    else none

theorem in_trace {k : I} {h : Hist I X T V k} {l r : T → X} {b : Blocks I X T} {v : V} :
    InList (trace h l r b) v ↔ ∃ (i : I) (hi : i < k) (t : T) (z : Words I X T),
      Live h r i t z ∧ z k = b ∧ birth (h i hi) l t z = v := by
  classical
  constructor
  · rintro ⟨⟨i,t,z⟩, he⟩
    dsimp only [trace] at he
    split at he
    next hi =>
      split at he
      next hz => exact ⟨i, hi, t, z, hz.1, hz.2, Option.some.inj he⟩
      next _ => contradiction
    next _ => contradiction
  · rintro ⟨i, hi, t, z, hz, hb, rfl⟩
    exact ⟨⟨i,t,z⟩, by simp [trace, hi, hz, hb]⟩

/-- The test records a set of actual colors, not a coherent choice of one
representative of each virtual side. -/
def spectrum {k : I} (h : Hist I X T V k) (l r : T → X)
    (s : Blocks I X T → V → ℕ) (b : Blocks I X T) (t : T) (i : I) : Set ℕ :=
  {n | ∃ (hi : i < k) (z : Words I X T), Live h r i t z ∧ z k = b ∧
    s b (birth (h i hi) l t z) = n}

abbrev Frame (I X T V : Type u) [LinearOrder I] :=
  Host I (Blocks I X T) (Ports I X T) (Twins I X T) V

structure LegalAt {k : I} (H : Frame I X T V) (h : Hist I X T V k) (l r : T → X) : Prop where
  older : ∀ b v, InList (trace h l r b) v → H.layer v < k
  free : ∀ b v w x, InList (trace h l r b) v → InList (trace h l r b) w →
    InList (trace h l r b) x → H.G.Adj v w → H.G.Adj v x → H.G.Adj w x → False

structure GoodAt {k : I} (H : Frame I X T V) (c : V → V → ℕ) (h : Hist I X T V k)
    (l r : T → X) (S : Stage I X T V) : Prop where
  inj : Function.Injective (fun q : Blocks I X T × Twins I X T => S.p q.1 q.2)
  lvl : ∀ b a, H.layer (S.p b a) = k
  adj : ∀ b a v, H.layer v < k → (H.G.Adj v (S.p b a) ↔ InList (trace h l r b) v)
  color : ∀ b a v, InList (trace h l r b) v → c v (S.p b a) = S.s b v
  agree : ∀ (t : T) (i : I) (x y : X), spectrum h l r S.s (S.e x) t i =
    spectrum h l r S.s (S.e y) t i

set_option linter.style.existsImplication false in
/-- The fallback on an empty trace only makes the choice operation total.
On the recursively constructed history the trace is always legal. -/
theorem nextStage [Nonempty X] {k : I} (H : Frame I X T V) (c : V → V → ℕ)
    (h : Hist I X T V k) (l r : T → X) :
    ∃ S, LegalAt H h l r → GoodAt H c h l r S := by
  classical
  let A := if LegalAt H h l r then trace h l r else fun _ _ => none
  have old : ∀ b v, InList (A b) v → H.layer v < k := by
    by_cases ho : LegalAt H h l r
    · simpa [A, ho] using ho.older
    · simp [A, ho, InList]
  have free : ∀ b v w x, InList (A b) v → InList (A b) w → InList (A b) x →
      H.G.Adj v w → H.G.Adj v x → H.G.Adj w x → False := by
    by_cases ho : LegalAt H h l r
    · simpa [A, ho] using ho.free
    · simp [A, ho, InList]
  obtain ⟨p,s,hinj,hlvl,hadj,hcolor⟩ := H.extend c k A old free
  obtain ⟨e, he⟩ := large_fiber (T → I → Set ℕ) X (spectrum h l r s)
  refine ⟨⟨e,p,s⟩, fun ho => ⟨hinj, hlvl, ?_, ?_, ?_⟩⟩
  · simpa only [A, if_pos ho] using hadj
  · simpa only [A, if_pos ho] using hcolor
  · exact fun t i x y => congrFun (congrFun (he x y) t) i

abbrev past (d : I → Stage I X T V) (k : I) : Hist I X T V k := fun i _ => d i

/- All later uses of a history are restrictions of the same global sequence `d`;
this makes the equality of physical births in two different traces explicit. -/
section Success
variable {H : Frame I X T V} {c : V → V → ℕ} {l r : T → X} {d : I → Stage I X T V}
variable {k : I} (ih : ∀ j, j < k → GoodAt H c (past d j) l r (d j))

include ih in
theorem layer_birth {i : I} (hi : i < k) (t : T) (z : Words I X T) :
    H.layer (birth (d i) l t z) = i := (ih i hi).lvl _ _

include ih in
/-- An active older row can reach a younger row only if its head is the
latter's tail. Injectivity of the enumeration rules out a second port name. -/
theorem forced_shift {i j : I} (hij : i < j) (hjk : j < k) {t a : T}
    {z w : Words I X T} (hz : Live (past d k) r i t z)
    (hadj : H.G.Adj (birth (d i) l t z) (birth (d j) l a w)) : r t = l a := by
  have hi := hij.trans hjk
  have hold : H.layer (birth (d i) l t z) < j := by rw [layer_birth ih hi t z]; exact hij
  have hin := ((ih j hjk).adj ((d j).e (l a)) (a,w) _ hold).1 hadj
  obtain ⟨i', hi', t', z', _, hblk, heq⟩ := in_trace.mp hin
  have h₁ := layer_birth ih (hi'.trans hjk) t' z'
  have h₂ := layer_birth ih hi t z
  have hei : i' = i := h₁.symm.trans ((congrArg H.layer heq).trans h₂)
  subst i'
  have ep := (ih i hi).inj (a₁ := ((d i).e (l t'), t', z'))
    (a₂ := ((d i).e (l t), t, z)) heq
  have ez : z' = z := congrArg (fun q => q.2.2) ep
  subst z'
  exact (d j).e.injective ((hz j hij hjk).symm.trans hblk)

include ih in
theorem shift_cases {i j : I} (hi : i < k) (hj : j < k) {t a : T} {z w : Words I X T}
    (hz : Live (past d k) r i t z) (hw : Live (past d k) r j a w)
    (hadj : H.G.Adj (birth (d i) l t z) (birth (d j) l a w)) :
    (i < j ∧ r t = l a) ∨ (j < i ∧ r a = l t) := by
  rcases lt_trichotomy i j with hij | heq | hji
  · exact Or.inl ⟨hij, forced_shift ih hij hj hz hadj⟩
  · exact (H.same ((layer_birth ih hi t z).trans (heq.trans (layer_birth ih hj a w).symm)) hadj).elim
  · exact Or.inr ⟨hji, forced_shift ih hji hi hw hadj.symm⟩

include ih in
theorem traces_legal (nl : ∀ t, l t ≠ r t) : LegalAt H (past d k) l r := by
  constructor
  · intro b v hv
    obtain ⟨i, hi, t, z, _, _, rfl⟩ := in_trace.mp hv
    change H.layer (birth (d i) l t z) < k
    rw [layer_birth ih hi t z]
    exact hi
  · intro b v w x hv hw hx avw avx awx
    obtain ⟨i, hi, t, z, hz, _, rfl⟩ := in_trace.mp hv
    obtain ⟨j, hj, a, y, hy, _, rfl⟩ := in_trace.mp hw
    obtain ⟨m, hm, q, w, hw, _, rfl⟩ := in_trace.mp hx
    have h₁ := shift_cases ih hi hj hz hy avw
    have h₂ := shift_cases ih hi hm hz hw avx
    have h₃ := shift_cases ih hj hm hy hw awx
    have nt := nl t
    have na := nl a
    have nq := nl q
    rcases h₁ with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases h₂ with ⟨_,_⟩ | ⟨_,_⟩ <;>
      rcases h₃ with ⟨_,_⟩ | ⟨_,_⟩ <;> grind

end Success

/-- The well-founded recursion; no claim about arbitrary intersections of
large cells is used at limit stages. -/
theorem stages_exist [Nonempty X] [WellFoundedLT I] (H : Frame I X T V) (c : V → V → ℕ)
    (l r : T → X) (nl : ∀ t, l t ≠ r t) :
    ∃ d : I → Stage I X T V, ∀ k, GoodAt H c (past d k) l r (d k) := by
  classical
  let step (k : I) (h : Hist I X T V k) := (nextStage H c h l r).choose
  let d : I → Stage I X T V := wellFounded_lt.fix step
  have fix_eq (k : I) : d k = step k (past d k) := wellFounded_lt.fix_eq step k
  use d
  intro k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have hl := traces_legal ih nl
    exact (fix_eq k).symm ▸ (nextStage H c (past d k) l r).choose_spec hl

end Fusion

open Fusion in
/-- In every painting the unary block spectra and the marked words together
realize a triangle: transport its younger base vertex to the block of the
older mark, keeping both the base color and the color at the terminal apex. -/
theorem host_arrow {I X T V : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [Nonempty X] [Nonempty T] (l r : T → X) (nl : ∀ t, l t ≠ r t)
    (match_rows : ∀ f : T → I → I → ℕ, ∃ t a, r t = l a ∧ f t = f a)
    (index_tri : ∀ f : I → I → ℕ, ∃ i j k, i < j ∧ j < k ∧ f i j = f i k ∧ f i j = f j k)
    (H : Host I (Blocks I X T) (Ports I X T) (Twins I X T) V) (c : V → V → ℕ) :
    ∃ v w p, H.G.Adj v w ∧ H.G.Adj v p ∧ H.G.Adj w p ∧ c v w = c v p ∧ c v w = c w p := by
  classical
  obtain ⟨d, gd⟩ := stages_exist H c l r nl
  let word (t : T) : Words I X T := fun j => (d j).e (r t)
  let mark (t : T) (i : I) := birth (d i) l t (word t)
  have alive (t : T) (i k : I) : Live (past d k) r i t (word t) := fun _ _ _ => rfl
  let F (t : T) (i k : I) := (d k).s ((d k).e (r t)) (mark t i)
  -- A mark lies in its own block at every later layer.
  have seen {i k : I} (hi : i < k) (t : T) :
      F t i k ∈ spectrum (past d k) l r (d k).s ((d k).e (r t)) t i :=
    ⟨hi, word t, alive t i k, rfl, rfl⟩
  -- An individual realization refers to exactly one old end and one actual twin.
  have realize {i k : I} (hi : i < k) (t : T) (z : Words I X T) (b : Blocks I X T)
      (a : Twins I X T) (hl : Live (past d k) r i t z) (hb : z k = b) :
      H.G.Adj (birth (d i) l t z) ((d k).p b a) ∧
        c (birth (d i) l t z) ((d k).p b a) = (d k).s b (birth (d i) l t z) := by
    have hin : InList (trace (past d k) l r b) (birth (d i) l t z) :=
      in_trace.mpr ⟨i,hi,t,z,hl,hb,rfl⟩
    have hv : H.layer (birth (d i) l t z) < k := by
      rw [birth, (gd i).lvl]; exact hi
    exact ⟨((gd k).adj b a _ hv).2 hin, (gd k).color b a _ hin⟩
  obtain ⟨t, a, hta, same⟩ := match_rows F
  obtain ⟨i, j, k, hij, hjk, eq₁, eq₂⟩ := index_tri (F t)
  let b := (d k).e (r t)
  let p := (d k).p b (t,word t)
  have hom : F a j k ∈ spectrum (past d k) l r (d k).s b a j := by
    rw [← (gd k).agree a j (r a) (r t)]
    exact seen hjk a
  obtain ⟨_, y, hy, hyb, hn⟩ := hom
  let w := birth (d j) l a y
  have wp : H.G.Adj w p ∧ c w p = F a j k := by
    obtain ⟨h, h'⟩ := realize hjk a y b (t,word t) hy hyb
    exact ⟨h, h'.trans hn⟩
  have vp : H.G.Adj (mark t i) p ∧ c (mark t i) p = F t i k :=
    realize (hij.trans hjk) t (word t) b (t,word t) (alive t i k) rfl
  have vw : H.G.Adj (mark t i) w ∧ c (mark t i) w = F t i j := by
    have h := realize hij t (word t) ((d j).e (r t)) (a,y) (alive t i j) rfl
    simpa only [w, birth, mark, F, hta] using h
  have eq₃ : F t j k = F a j k := congrFun (congrFun same j) k
  exact ⟨mark t i, w, p, vw.1, vp.1, wp.1, vw.2.trans (eq₁.trans vp.2.symm),
    vw.2.trans (eq₂.trans (eq₃.trans wp.2.symm))⟩

end E595

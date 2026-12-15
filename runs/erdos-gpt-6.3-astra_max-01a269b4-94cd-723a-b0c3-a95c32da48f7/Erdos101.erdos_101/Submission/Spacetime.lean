import Submission.GridLimits

/-!
# Compact scenes of marked meetings

Each integer cell has room for one event. An incident wire has a velocity, countably
many bounded labels, an intercept, and a key specifying which events belong to it.
The key matters: two distinct wires may have coincident trajectories in a limit.
Closed finite approximability keeps the information about realizability and the
exclusion of five-fold meetings. The action translates the origin to a lattice site.
-/

/- A compact encoding of countably many marked intersections. The Boolean
key of each incident line records identity separately from geometry.
Consequently two columns can have identical limiting coordinates without
being identified in the incidence system. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

abbrev I1 := Set.Icc (-1:ℝ) 1
abbrev I0 := Set.Icc (0:ℝ) 1
abbrev Tags := ℕ → I1
abbrev Hue := Slot × I1 × Tags
abbrev Wire := Hue × ℝ × (Z → Bool)
abbrev Port := Z × Slot

namespace Hue
abbrev k (s : Hue) := s.1
abbrev v (s : Hue) : ℝ := s.2.1
abbrev tag (s : Hue) := s.2.2
theorem bound (s : Hue) : |s.v| ≤ 1 := abs_le.mpr s.2.1.property
end Hue

namespace Wire
abbrev hue (l : Wire) := l.1
abbrev k (l : Wire) := l.hue.k
abbrev v (l : Wire) : ℝ := l.hue.v
abbrev tag (l : Wire) := l.hue.tag
abbrev b (l : Wire) := l.2.1
abbrev key (l : Wire) := l.2.2
abbrev pt (l : Wire) : P := (l.v,l.b)
def off (l : Wire) (y : P) : ℝ := l.b + y.1*l.v - y.2
def move (j : Z) (l : Wire) : Wire := (l.hue, l.off (up j), fun i => l.key (i+j))
def tint (l : Wire) (c : Tags) : Wire := ((l.k,l.hue.2.1,c),l.b,l.key)
@[simp] lemma move_zero (l : Wire) : l.move 0 = l := by simp [move, off, hue, b, key]
@[simp] lemma move_move (l : Wire) (i j : Z) : (l.move i).move j = l.move (j+i) := by
  unfold move off
  simp only [up_add, Prod.fst_add, Prod.snd_add]
  congr 2
  swap
  · exact funext fun a => congrArg l.key (add_assoc a j i)
  change l.b + (up i).1 * l.v - (up i).2 + (up j).1 * l.v - (up j).2 = _
  ring
lemma move_inj (j : Z) : Function.Injective (Wire.move j) :=
  Function.LeftInverse.injective (g := Wire.move (-j)) (fun l => by simp)
end Wire

/-- A planar realization with no five collinear and all velocities distinct. -/
def Plain {ι κ : Type} (e : κ → Slot → ι) (w : ι → P) :=
  Function.Injective (fun i => (w i).1) ∧
  (∀ a, ∃ p, ∀ k, Hits (w (e a k)) p) ∧
  ∀ h : Fin 5 → ι, Function.Injective h → ¬ ∃ p, ∀ i, Hits (w (h i)) p

abbrev Reel := Z → Bool × (I0 × I0) × (Slot → (I1 × Tags) × (Z → Bool))
namespace Reel
variable (x : Reel)
abbrev onAt (i : Z) := (x i).1
abbrev active (i : Z) : Prop := x.onAt i = true
abbrev loc (i : Z) : P := ((x i).2.1.1,(x i).2.1.2)
def pos (i : Z) := up i + x.loc i
abbrev paint (i : Z) (k : Slot) : Hue := (k, ((x i).2.2 k).1)
abbrev flag (i : Z) (k : Slot) : Z → Bool := ((x i).2.2 k).2

def line (i : Z) (k : Slot) : Wire :=
  (x.paint i k, (x.pos i).2 - (x.pos i).1 * (x.paint i k).v, x.flag i k)

def linked (a b : Port) : Prop := a.2 = b.2 ∧ x.flag a.1 a.2 b.1 = true

def Pattern {ι κ : Type} (e : κ → Slot → ι) (h : ι → Port) (c : κ → Z) :=
  (∀ i, x.active (h i).1) ∧ (∀ i j, x.linked (h i) (h j) → i = j) ∧
  (∀ a, x.active (c a)) ∧ ∀ a k, x.linked (h (e a k)) (c a,k)

def Approx := ∀ (ι κ : Type) [Finite ι] [Finite κ] (e : κ → Slot → ι) (h : ι → Port) (c : κ → Z),
  x.Pattern e h c → (fun i => (x.line (h i).1 (h i).2).pt) ∈ closure {w | Plain e w}

structure Good (g : ℝ) : Prop where
  refl : ∀ i, x.active i → ∀ k, x.flag i k i = true
  same : ∀ i, x.active i → ∀ j, x.active j → ∀ k, x.flag i k j = true → x.line i k = x.line j k
  sep : ∀ i, x.active i → ∀ j, x.active j → i ≠ j → 3 ≤ ‖x.pos i - x.pos j‖
  gap : ∀ i, x.active i → ∀ j, x.active j → ∀ k m, k < m → (x.paint i k).v + g ≤ (x.paint j m).v
  approx : x.Approx

def roll (j : Z) (i : Z) : Bool × (I0 × I0) × (Slot → (I1 × Tags) × (Z → Bool)) :=
  (x.onAt (i+j), (x (i+j)).2.1, fun k => ((x (i+j)).2.2 k |>.1, fun a => x.flag (i+j) k (a+j)))
end Reel

def Scene (g : ℝ) := ↥{x : Reel | x.Good g}
namespace Scene
variable {g : ℝ}
instance : TopologicalSpace (Scene g) := by unfold Scene; infer_instance
instance : T2Space (Scene g) := by unfold Scene; infer_instance
instance : SecondCountableTopology (Scene g) := inferInstanceAs (SecondCountableTopology ↥{x : Reel | x.Good g})
instance : MeasurableSpace (Scene g) := borel _
instance : BorelSpace (Scene g) := ⟨rfl⟩
variable (x : Scene g)
abbrev raw : Reel := x.1
lemma good : x.raw.Good g := x.2
abbrev live := x.raw.active
abbrev pos := x.raw.pos
abbrev line := x.raw.line

def event : ℝ := if x.live 0 then 1 else 0
def lines : Set Wire := {l | ∃ i, x.live i ∧ ∃ k, x.line i k = l}
open scoped Classical in
def patch (s : Finset Z) : Finset Wire :=
  (s.filter x.live).biUnion fun i => univ.image (x.line i)
lemma mem_patch {s : Finset Z} {l : Wire} : l ∈ x.patch s ↔ ∃ i ∈ s, x.live i ∧ ∃ k, x.line i k = l := by
  simp [patch, and_assoc]
lemma patch_sub (s : Finset Z) : ↑(x.patch s) ⊆ x.lines := by
  intro l h
  obtain ⟨i,_,hi,r⟩ := x.mem_patch.mp h
  exact ⟨i,hi,r⟩
lemma patch_mono : Monotone x.patch := by
  intro s t h l hl
  obtain ⟨i,hi,r⟩ := x.mem_patch.mp hl
  exact x.mem_patch.mpr ⟨i,h hi,r⟩
lemma line_mem {i : Z} (hi : x.live i) (k : Slot) : x.line i k ∈ x.lines := ⟨i,hi,k,rfl⟩
lemma bound (i : Z) : ‖x.pos i - up i‖ ≤ 1 := by
  rw [pos, Reel.pos, add_sub_cancel_left, Prod.norm_def]
  refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs]
  · exact (abs_of_nonneg (x.raw i).2.1.1.property.1).trans_le (x.raw i).2.1.1.property.2
  · exact (abs_of_nonneg (x.raw i).2.1.2.property.1).trans_le (x.raw i).2.1.2.property.2
lemma hits (i : Z) (k : Slot) : Hits (x.line i k).pt (x.pos i) := by
  change (x.pos i).2 = (x.pos i).2 - (x.pos i).1 * (x.raw.paint i k).v + (x.pos i).1 * (x.raw.paint i k).v
  ring
lemma gap {l m : Wire} (hl : l ∈ x.lines) (hm : m ∈ x.lines) (hk : l.k < m.k) : l.v + g ≤ m.v := by
  obtain ⟨i,hi,k,rfl⟩ := hl
  obtain ⟨j,hj,t,rfl⟩ := hm
  exact x.good.gap i hi j hj k t hk
lemma linked_iff {a b : Port} (ha : x.live a.1) (hb : x.live b.1) :
    x.raw.linked a b ↔ x.line a.1 a.2 = x.line b.1 b.2 := by
  rcases a with ⟨i,k⟩; rcases b with ⟨j,m⟩
  change (k = m ∧ _) ↔ x.line i k = x.line j m
  constructor
  · rintro ⟨rfl,h⟩; exact x.good.same i ha j hb k h
  · intro h
    exact ⟨congrArg Wire.k h, (congrArg (fun l : Wire => l.key j) h).trans (x.good.refl j hb m)⟩
end Scene

namespace Scene
variable {g : ℝ}
@[fun_prop] theorem cont_raw : Continuous (raw (g := g)) := continuous_subtype_val
@[fun_prop] theorem cont_raw_apply (i : Z) : Continuous (fun x : Scene g => x.raw i) :=
  (continuous_apply i).comp cont_raw
@[fun_prop] theorem cont_raw_k (i : Z) (k : Slot) :
    Continuous (fun x : Scene g => (x.raw i).2.2 k) :=
  (continuous_apply k).comp (cont_raw_apply i).snd.snd
@[fun_prop] theorem cont_flag (i : Z) (k : Slot) (j : Z) :
    Continuous (fun x : Scene g => x.raw.flag i k j) :=
  (continuous_apply j).comp (cont_raw_k i k).snd
@[fun_prop] theorem cont_onAt (i : Z) : Continuous (fun x : Scene g => x.raw.onAt i) :=
  (cont_raw_apply i).fst
@[fun_prop] theorem cont_pos (i : Z) : Continuous (fun x : Scene g => x.pos i) :=
  continuous_const.add ((continuous_subtype_val.comp (cont_raw_apply i).snd.fst.fst).prodMk
    (continuous_subtype_val.comp (cont_raw_apply i).snd.fst.snd))
@[fun_prop] theorem cont_line (i : Z) (k : Slot) : Continuous (fun x : Scene g => x.line i k) :=
  (continuous_const.prodMk (cont_raw_k i k).fst).prodMk
    (((cont_pos i).snd.sub ((cont_pos i).fst.mul
       (continuous_subtype_val.comp (cont_raw_k i k).fst.fst))).prodMk (cont_raw_k i k).snd)
lemma clopen_live (i : Z) : IsClopen {x : Scene g | x.live i} :=
  (isClopen_discrete {true}).preimage (cont_onAt i)
@[fun_prop] lemma cont_event : Continuous (event (g := g)) := by
  unfold event live Reel.active
  exact (show Continuous (fun b : Bool => if b = true then (1:ℝ) else 0) from
    continuous_of_discreteTopology).comp (cont_onAt 0)
end Scene

end
end Four

/- Closedness of the incidence and finite-approximation constraints on reels. -/
namespace Four
noncomputable section
namespace Reel

private lemma cont_apply (i : Z) : Continuous (fun x : Reel => x i) := continuous_apply i

private lemma cont_slot (i : Z) (k : Slot) : Continuous (fun x : Reel => (x i).2.2 k) :=
  (continuous_apply k).comp (cont_apply i).snd.snd

private lemma cont_flag (i : Z) (k : Slot) (j : Z) :
    Continuous (fun x : Reel => x.flag i k j) :=
  (continuous_apply j).comp (cont_slot i k).snd

private lemma cont_pos (i : Z) : Continuous (fun x : Reel => x.pos i) :=
  continuous_const.add ((continuous_subtype_val.comp (cont_apply i).snd.fst.fst).prodMk
    (continuous_subtype_val.comp (cont_apply i).snd.fst.snd))

private lemma cont_v (i : Z) (k : Slot) : Continuous (fun x : Reel => (x.paint i k).v) :=
  continuous_subtype_val.comp (cont_slot i k).fst.fst

private lemma cont_line (i : Z) (k : Slot) : Continuous (fun x : Reel => x.line i k) :=
  (continuous_const.prodMk (cont_slot i k).fst).prodMk
    (((cont_pos i).snd.sub ((cont_pos i).fst.mul (cont_v i k))).prodMk (cont_slot i k).snd)

private lemma clopen_active (i : Z) : IsClopen {x : Reel | x.active i} :=
  (isClopen_discrete {true}).preimage (cont_apply i).fst

private lemma clopen_flag (i : Z) (k : Slot) (j : Z) :
    IsClopen {x : Reel | x.flag i k j = true} :=
  (isClopen_discrete {true}).preimage (cont_flag i k j)

-- Each test on a link, positive or negative, uses just one Boolean coordinate.
private lemma clopen_link_test (a b : Port) (q : Prop → Prop) :
    IsClopen {x : Reel | q (x.linked a b)} :=
  (isClopen_discrete {v : Bool | q (a.2 = b.2 ∧ v = true)}).preimage (cont_flag a.1 a.2 b.1)

private lemma clopen_pattern {ι κ : Type} [Finite ι] [Finite κ]
    (e : κ → Slot → ι) (h : ι → Port) (c : κ → Z) :
    IsClopen {x : Reel | x.Pattern e h c} := by
  simp only [Pattern, Set.ofPred_and, Set.ofPred_forall]
  refine IsClopen.inter (isClopen_iInter_of_finite fun i => clopen_active (h i).1) ?_
  refine IsClopen.inter ?_ (IsClopen.inter (isClopen_iInter_of_finite fun a => clopen_active (c a)) ?_)
  · exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
      clopen_link_test (h i) (h j) (fun p => p → i = j)
  · exact isClopen_iInter_of_finite fun a => isClopen_iInter_of_finite fun k =>
      clopen_link_test (h (e a k)) (c a, k) id

theorem closed_good (g : ℝ) : IsClosed {x : Reel | x.Good g} := by
  apply isClosed_of_closure_subset
  intro x hx
  -- A rule with open hypothesis and closed conclusion passes to the closure.
  have pass {p q : Reel → Prop} (hp : IsOpen {y | p y}) (hq : IsClosed {y | q y})
      (hpx : p x) (rule : ∀ y : Reel, y.Good g → p y → q y) : q x :=
    closure_minimal (fun y hy => rule y hy) (isClosed_imp hp hq) hx hpx
  constructor
  · intro i hi k
    exact pass (clopen_active i).isOpen (clopen_flag i k i).isClosed hi
      (fun y hy ha => hy.refl i ha k)
  · intro i hi j hj k hk
    refine pass ((clopen_active i).isOpen.and
      ((clopen_active j).isOpen.and (clopen_flag i k j).isOpen))
      (isClosed_eq (cont_line i k) (cont_line j k)) ⟨hi, hj, hk⟩ ?_
    exact fun y hy ha => hy.same i ha.1 j ha.2.1 k ha.2.2
  · intro i hi j hj hij
    refine pass ((clopen_active i).isOpen.and (clopen_active j).isOpen)
      (isClosed_le continuous_const ((cont_pos i).sub (cont_pos j)).norm) ⟨hi, hj⟩ ?_
    exact fun y hy ha => hy.sep i ha.1 j ha.2 hij
  · intro i hi j hj k m hkm
    refine pass ((clopen_active i).isOpen.and (clopen_active j).isOpen)
      (isClosed_le ((cont_v i k).add continuous_const) (cont_v j m)) ⟨hi, hj⟩ ?_
    exact fun y hy ha => hy.gap i ha.1 j ha.2 k m hkm
  · intro ι κ _ _ e h c hp
    have hc : Continuous (fun y : Reel => fun i => (y.line (h i).1 (h i).2).pt) :=
      continuous_pi fun i => (cont_v (h i).1 (h i).2).prodMk (cont_line (h i).1 (h i).2).snd.fst
    exact pass (clopen_pattern e h c).isOpen
      ((isClosed_closure (s := {w | Plain e w})).preimage hc) hp
      (fun y hy => hy.approx ι κ e h c)

end Reel

instance Scene.compact {g : ℝ} : CompactSpace (Scene g) :=
  isCompact_iff_compactSpace.mp (Reel.closed_good g).isCompact

end
end Four

/- Lattice translations of scenes. The indices shift by `+j` and points in
an incidence realization shift by `-up j`. -/
namespace Four
noncomputable section

namespace Reel

private lemma pos_roll (x : Reel) (j i : Z) :
    pos (x.roll j) i = x.pos (i+j) - up j := by
  change up i + x.loc (i+j) = up (i+j) + x.loc (i+j) - up j
  rw [up_add]
  abel

private lemma line_roll (x : Reel) (j i : Z) (k : Slot) :
    line (x.roll j) i k = (x.line (i+j) k).move j := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change (pos (x.roll j) i).2 - (pos (x.roll j) i).1 * (x.paint (i+j) k).v =
    (x.pos (i+j)).2 - (x.pos (i+j)).1 * (x.paint (i+j) k).v +
      (up j).1 * (x.paint (i+j) k).v - (up j).2
  rw [pos_roll, Prod.snd_sub, Prod.fst_sub]
  ring

-- Change of line coordinates induced by translating all points by `-t`.
private def translate (t l : P) : P := (l.1, l.2 + t.1*l.1 - t.2)

private lemma hits_translate (t l p : P) : Hits (translate t l) p ↔ Hits l (p+t) := by
  simp only [Hits, translate, Prod.fst_add, Prod.snd_add, add_mul]
  constructor <;> intro h <;> linarith

private lemma plain_translate {ι κ : Type} (t : P) (e : κ → Slot → ι) :
    Set.MapsTo (fun w : ι → P => fun i => translate t (w i)) {w | Plain e w} {w | Plain e w} := by
  rintro w ⟨hv, hp, hn⟩
  refine ⟨hv, ?_, ?_⟩
  · intro a
    obtain ⟨p, h⟩ := hp a
    refine ⟨p-t, fun k => (hits_translate _ _ _).mpr ?_⟩
    rw [sub_add_cancel]
    exact h k
  · rintro f hf ⟨p, h⟩
    exact hn f hf ⟨p+t, fun i => (hits_translate _ _ _).mp (h i)⟩

private lemma approx_roll {x : Reel} (ha : x.Approx) (j : Z) : Approx (x.roll j) := by
  intro ι κ _ _ e h c hp
  -- Both endpoints of each link, as well as the activity tests, reindex by `+j`.
  have hw := ha ι κ e (fun i => ((h i).1+j, (h i).2)) (fun a => c a+j) hp
  have ht : Continuous (translate (up j)) :=
    continuous_fst.prodMk ((continuous_snd.add (continuous_const.mul continuous_fst)).sub
      continuous_const)
  simp only [line_roll]
  exact (plain_translate (up j) e).closure (continuous_pi fun i => ht.comp (continuous_apply i)) hw

theorem Good.roll {g : ℝ} {x : Reel} (h : x.Good g) (j : Z) : Good (x.roll j) g where
  refl i hi k := h.refl (i+j) hi k
  same i hi a ha k hf := by
    rw [line_roll, line_roll, h.same (i+j) hi (a+j) ha k hf]
  sep i hi a ha hia := by
    rw [pos_roll, pos_roll, sub_sub_sub_cancel_right]
    exact h.sep (i+j) hi (a+j) ha (fun he => hia (add_right_cancel he))
  gap i hi a ha k m hkm := h.gap (i+j) hi (a+j) ha k m hkm
  approx := approx_roll h.approx j

private lemma roll_zero (x : Reel) : x.roll 0 = x := by
  funext i
  simp [roll, onAt, flag]

private lemma roll_add (x : Reel) (i j : Z) : x.roll (i+j) = roll (x.roll j) i := by
  funext a
  simp [roll, onAt, flag, add_assoc]

end Reel

namespace Scene
variable {g : ℝ}

private lemma cont_roll (j : Z) : Continuous (fun x : Scene g => x.raw.roll j) :=
  continuous_pi fun i => (cont_onAt (i+j)).prodMk <|
    (cont_raw_apply (i+j)).snd.fst.prodMk <| continuous_pi fun k =>
      (cont_raw_k (i+j) k).fst.prodMk <| continuous_pi fun a => cont_flag (i+j) k (a+j)

/-- The action moving the origin of a scene to the specified lattice point. -/
def act (g : ℝ) : Act (Scene g) where
  shift j x := ⟨x.raw.roll j, x.good.roll j⟩
  cont j := (cont_roll (g := g) j).subtype_mk fun x => x.good.roll j
  zero x := Subtype.ext (Reel.roll_zero x.raw)
  add i j x := Subtype.ext (Reel.roll_add x.raw i j)

@[simp] lemma live_shift (j : Z) (x : Scene g) (i : Z) :
    ((act g).shift j x).live i ↔ x.live (i+j) := Iff.rfl

@[simp] lemma pos_shift (j : Z) (x : Scene g) (i : Z) :
    ((act g).shift j x).pos i = x.pos (i+j) - up j := Reel.pos_roll x.raw j i

@[simp] lemma line_shift (j : Z) (x : Scene g) (i : Z) (k : Slot) :
    ((act g).shift j x).line i k = (x.line (i+j) k).move j := Reel.line_roll x.raw j i k

lemma lines_shift (j : Z) (x : Scene g) : ((act g).shift j x).lines = Wire.move j '' x.lines := by
  ext l
  constructor
  · rintro ⟨i, hi, k, rfl⟩
    exact ⟨_, x.line_mem ((live_shift j x i).mp hi) k, (line_shift j x i k).symm⟩
  · rintro ⟨_, ⟨i, hi, k, rfl⟩, rfl⟩
    refine ⟨i-j, ?_, k, ?_⟩
    · simpa only [live_shift, sub_add_cancel] using hi
    · rw [line_shift, sub_add_cancel]

open scoped Classical in
lemma patch_shift (j : Z) (x : Scene g) (s : Finset Z) :
    ((act g).shift j x).patch s = (x.patch (s.map (Equiv.addRight j).toEmbedding)).image
      (Wire.move j) := by
  ext l
  rw [mem_patch, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, ha, k, rfl⟩
    refine ⟨x.line (i+j) k, x.mem_patch.mpr ⟨i+j, ?_, (live_shift j x i).mp ha, k, rfl⟩,
      (line_shift j x i k).symm⟩
    exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨i, hi, ha, k, rfl⟩ := x.mem_patch.mp hl
    obtain ⟨a, h, rfl⟩ := Finset.mem_map.mp hi
    exact ⟨a, h, (live_shift j x a).mpr ha, k, line_shift j x a k⟩

end Scene
end
end Four

/- Deleting events and changing line tags without changing the incidence keys. -/
namespace Four.Scene
noncomputable section

variable {g : ℝ}

private lemma cont_of_raw {α : Type*} [TopologicalSpace α] {F : α → Scene g}
    (h : Continuous (fun a => (F a).raw)) : Continuous F :=
  h.subtype_mk (p := fun r : Reel => r.Good g) (fun a => (F a).good)

private def keepRaw (r : Reel) (d : Z → Bool) : Reel := fun i =>
  (r.onAt i && d i, (r i).2)

private lemma keepRaw_active (r : Reel) (d : Z → Bool) (i : Z) :
    (keepRaw r d).active i ↔ r.active i ∧ d i = true := by
  simp [keepRaw, Reel.active, Reel.onAt]

/-- Retain precisely the live events selected by `d`, leaving all port data in place. -/
def keep (x : Scene g) (d : Z → Bool) : Scene g := by
  refine ⟨keepRaw x.raw d, ?_⟩
  have old {i : Z} (hi : (keepRaw x.raw d).active i) : x.live i :=
    ((keepRaw_active _ _ _).mp hi).1
  refine ⟨fun i hi => x.good.refl i (old hi),
    fun i hi j hj => x.good.same i (old hi) j (old hj),
    fun i hi j hj => x.good.sep i (old hi) j (old hj),
    fun i hi j hj => x.good.gap i (old hi) j (old hj), ?_⟩
  intro ι κ _ _ e h c hp
  obtain ⟨hh, hs, hc, hl⟩ := hp
  exact x.good.approx ι κ e h c ⟨fun i => old (hh i), hs, fun a => old (hc a), hl⟩

@[simp] lemma keep_live (x : Scene g) (d : Z → Bool) (i : Z) :
    (x.keep d).live i ↔ x.live i ∧ d i = true := keepRaw_active x.raw d i

@[simp] lemma keep_line (x : Scene g) (d : Z → Bool) (i : Z) (k : Slot) :
    (x.keep d).line i k = x.line i k := rfl

@[simp] lemma keep_pos (x : Scene g) (d : Z → Bool) (i : Z) :
    (x.keep d).pos i = x.pos i := rfl

lemma keep_roll {x y : Scene g} (j : Z) (h : y.raw = x.raw.roll j) (d : Z → Bool) :
    (y.keep (fun i => d (i+j))).raw = (x.keep d).raw.roll j := by
  change keepRaw y.raw (fun i => d (i+j)) = _
  rw [h]
  rfl

@[fun_prop] lemma cont_keep : Continuous (fun p : Scene g × (Z → Bool) => p.1.keep p.2) := by
  apply cont_of_raw
  apply continuous_pi
  intro i
  have hand : Continuous (fun b : Bool × Bool => b.1 && b.2) := continuous_of_discreteTopology
  exact (hand.comp (((cont_onAt i).comp continuous_fst).prodMk
    ((continuous_apply i).comp continuous_snd))).prodMk ((cont_raw_apply i).snd.comp continuous_fst)

private def dyeRaw (r : Reel) (f : Wire → Tags) : Reel := fun i =>
  (r.onAt i, (r i).2.1, fun k => ((((r i).2.2 k).1.1, f (r.line i k)), r.flag i k))

/-- Retag every port using its full original wire, including ports at inactive events. -/
def dye (x : Scene g) (f : Wire → Tags) : Scene g :=
  ⟨dyeRaw x.raw f, x.good.refl,
    fun i hi j hj k h => congrArg (fun l : Wire => l.tint (f l)) (x.good.same i hi j hj k h),
    x.good.sep, x.good.gap, x.good.approx⟩

@[simp] lemma dye_live (x : Scene g) (f : Wire → Tags) (i : Z) :
    (x.dye f).live i ↔ x.live i := Iff.rfl

@[simp] lemma dye_line (x : Scene g) (f : Wire → Tags) (i : Z) (k : Slot) :
    (x.dye f).line i k = (x.line i k).tint (f (x.line i k)) := rfl

@[simp] lemma dye_pos (x : Scene g) (f : Wire → Tags) (i : Z) :
    (x.dye f).pos i = x.pos i := rfl

private lemma roll_line_raw (r : Reel) (j i : Z) (k : Slot) :
    Reel.line (r.roll j) i k = (r.line (i+j) k).move j := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change (up i + r.loc (i+j)).2 - (up i + r.loc (i+j)).1 * (r.paint (i+j) k).v =
    (r.pos (i+j)).2 - (r.pos (i+j)).1 * (r.paint (i+j) k).v +
      (up j).1 * (r.paint (i+j) k).v - (up j).2
  simp only [Reel.pos, up_add, Prod.fst_add, Prod.snd_add]
  ring

lemma dye_roll {x y : Scene g} (j : Z) (h : y.raw = x.raw.roll j) (f : Wire → Tags) :
    (y.dye (fun l => f (l.move (-j)))).raw = (x.dye f).raw.roll j := by
  change dyeRaw y.raw (fun l => f (l.move (-j))) = (dyeRaw x.raw f).roll j
  rw [h]
  funext i
  refine Prod.ext rfl (Prod.ext rfl (funext fun k => Prod.ext (Prod.ext rfl ?_) rfl))
  change f ((Reel.line (x.raw.roll j) i k).move (-j)) = f (x.raw.line (i+j) k)
  rw [roll_line_raw, Wire.move_move, neg_add_cancel, Wire.move_zero]

lemma cont_dye {f : Wire → Tags} (h : Continuous f) : Continuous (fun x : Scene g => x.dye f) := by
  apply cont_of_raw
  apply continuous_pi
  intro i
  exact (cont_onAt i).prodMk ((cont_raw_apply i).snd.fst.prodMk (continuous_pi fun k =>
    ((cont_raw_k i k).fst.fst.prodMk (h.comp (cont_line i k))).prodMk (cont_raw_k i k).snd))

/-- On live wires, the slot and incidence key already determine the entire wire. -/
lemma tint_inj (x : Scene g) (f : Wire → Tags) : Set.InjOn (fun l => l.tint (f l)) x.lines := by
  rintro _ ⟨i,hi,k,rfl⟩ _ ⟨j,hj,m,rfl⟩ h
  apply (x.linked_iff (a := (i,k)) (b := (j,m)) hi hj).mp
  exact ⟨congrArg Wire.k h, (congrArg (fun l : Wire => l.key j) h).trans (x.good.refl j hj m)⟩

lemma lines_dye (x : Scene g) (f : Wire → Tags) :
    (x.dye f).lines = (fun l => l.tint (f l)) '' x.lines := by
  ext l
  constructor
  · rintro ⟨i,hi,k,rfl⟩
    exact ⟨x.line i k, x.line_mem hi k, rfl⟩
  · rintro ⟨_,⟨i,hi,k,rfl⟩,rfl⟩
    exact (x.dye f).line_mem hi k

end
end Four.Scene

/- # Continuity of sums over finite patches of a scene -/

open Filter Topology Finset

namespace Four.Scene

private lemma stable_bool {X : Type} [TopologicalSpace X] {f : X → Bool}
    (hf : Continuous f) (a : X) : ∀ᶠ b in 𝓝 a, f b = f a := by
  simpa only [ContinuousAt, nhds_discrete Bool, tendsto_pure] using hf.continuousAt (x := a)

open scoped Classical in
/-- A single set of representative ports enumerates the patch without repetitions
throughout a neighborhood of the given scene. -/
private lemma patch_representatives {g : ℝ} (x : Scene g) (s : Finset Z) :
    ∃ t : Finset Port, ∀ᶠ y in 𝓝 x,
      Set.InjOn (fun p : Port => y.line p.1 p.2) ↑t ∧
      t.image (fun p => y.line p.1 p.2) = y.patch s := by
  let S : Set Port := {p | p.1 ∈ s ∧ x.live p.1}
  have hs : Set.SurjOn (fun p : Port => x.line p.1 p.2) S ↑(x.patch s) := by
    intro l hl
    obtain ⟨i, hi, hxi, k, rfl⟩ := x.mem_patch.mp hl
    exact ⟨(i, k), ⟨hi, hxi⟩, rfl⟩
  obtain ⟨t, ht, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  refine ⟨t, ?_⟩
  have hon : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, y.raw.onAt i = x.raw.onAt i := by
    exact (eventually_all_finset s).2 fun i _ => stable_bool (cont_onAt i) x
  have hflags : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ∀ k : Slot, ∀ j ∈ s,
      y.raw.flag i k j = x.raw.flag i k j := by
    refine (eventually_all_finset s).2 fun i _ => eventually_all.2 fun k => ?_
    exact (eventually_all_finset s).2 fun j _ => stable_bool (cont_flag i k j) x
  filter_upwards [hon, hflags] with y hy hf
  have hlive (i : Z) (hi : i ∈ s) : y.live i ↔ x.live i := by
    unfold live Reel.active
    rw [hy i hi]
  have heq (p q : Port) (hp : p ∈ S) (hq : q ∈ S) :
      y.line p.1 p.2 = y.line q.1 q.2 ↔ x.line p.1 p.2 = x.line q.1 q.2 := by
    rw [← y.linked_iff (a := p) (b := q) ((hlive _ hp.1).mpr hp.2) ((hlive _ hq.1).mpr hq.2),
        ← x.linked_iff (a := p) (b := q) hp.2 hq.2]
    unfold Reel.linked
    rw [hf p.1 hp.1 p.2 q.1 hq.1]
  constructor
  · intro p hp q hq h
    exact hinj hp hq ((heq p q (ht hp) (ht hq)).mp h)
  · apply Finset.Subset.antisymm
    · refine image_subset_iff.mpr fun p hp => ?_
      exact y.mem_patch.mpr ⟨p.1, (ht hp).1, (hlive _ (ht hp).1).mpr (ht hp).2, p.2, rfl⟩
    · intro l hl
      obtain ⟨i, hi, hyi, k, rfl⟩ := y.mem_patch.mp hl
      have hxi := (hlive i hi).mp hyi
      have hm : x.line i k ∈ t.image (fun p => x.line p.1 p.2) := by
        rw [himg]
        exact x.mem_patch.mpr ⟨i, hi, hxi, k, rfl⟩
      obtain ⟨p, hp, h⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨p, hp, (heq p (i, k) (ht hp) ⟨hi, hxi⟩).mpr h⟩

/-- A sum over the distinct wires in a finite patch is continuous when the scene
varies continuously and the summand is jointly continuous in the parameter and wire. -/
theorem continuous_patch_sum {g : ℝ} {X : Type} [TopologicalSpace X] (s : Finset Z)
    {x : X → Scene g} (hx : Continuous x) {F : X → Wire → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun a => ∑ l ∈ (x a).patch s, F a l) := by
  classical
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨t, ht⟩ := patch_representatives (x a) s
  have hc : Continuous (fun b => ∑ p ∈ t, F b ((x b).line p.1 p.2)) := by
    refine continuous_finsetSum t fun p _ => ?_
    exact hF.comp (continuous_id.prodMk ((cont_line p.1 p.2).comp hx))
  refine hc.continuousAt.congr ?_
  filter_upwards [hx.continuousAt.eventually ht] with b hb
  rw [← hb.2, sum_image hb.1]

end Four.Scene

/- A spaced table as a finite scene. Each occupied unit cell carries one event;
the keys of its wires record equality of the actual lines in the table. -/
namespace Four
noncomputable section
open Finset

namespace TableEmbed

private def cell (p : P) : Z := (⌊p.1⌋, ⌊p.2⌋)

private def frac (a : ℝ) : I0 := ⟨Int.fract a, Int.fract_nonneg a, (Int.fract_lt_one a).le⟩

private lemma recover (p : P) :
    up (cell p) + ((frac p.1 : ℝ), (frac p.2 : ℝ)) = p :=
  Prod.ext (Int.floor_add_fract p.1) (Int.floor_add_fract p.2)

private lemma floor_bounds {n : ℕ} {a : ℝ} (ha : ‖a‖ ≤ (n : ℝ)) :
    -(n : ℤ) ≤ ⌊a⌋ ∧ ⌊a⌋ ≤ n := by
  rw [Real.norm_eq_abs, abs_le] at ha
  constructor
  · rw [Int.le_floor]
    simpa using ha.1
  · simpa only [Int.floor_natCast] using Int.floor_le_floor ha.2

private lemma cell_mem {n : ℕ} {p : P} (hp : ‖p‖ ≤ (n : ℝ)) : cell p ∈ sq n := by
  rw [Prod.norm_def, max_le_iff] at hp
  obtain ⟨a,b⟩ := floor_bounds hp.1
  obtain ⟨c,d⟩ := floor_bounds hp.2
  exact mem_Icc.mpr ⟨⟨a,c⟩,b,d⟩

private lemma floor_close (a b : ℝ) (hab : ⌊a⌋ = ⌊b⌋) : ‖a - b‖ ≤ 1 := by
  have h := Int.floor_le a
  have h' := Int.lt_floor_add_one a
  rw [hab] at h h'
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Int.floor_le b, Int.lt_floor_add_one b]

private lemma cell_inj {T : Table} {n : ℕ} (hs : T.Spaced n) : Set.InjOn cell ↑T.E := by
  intro p hp q hq h
  by_contra hne
  have hd : ‖p - q‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨floor_close p.1 q.1 (congrArg Prod.fst h), floor_close p.2 q.2 (congrArg Prod.snd h)⟩
  exact (by norm_num : ¬ (3 : ℝ) ≤ 1) ((hs.2 p hp q hq hne).trans hd)

private lemma slot_eq {T : Table} {k m : Slot} {u v : P}
    (hu : u ∈ T.F k) (hv : v ∈ T.F m) (e : u = v) : k = m := by
  subst v
  rcases lt_trichotomy k m with h | h | h
  · exact (lt_irrefl _ (T.ordered k m h u hu u hv)).elim
  · exact h
  · exact (lt_irrefl _ (T.ordered m k h u hv u hu)).elim

/-- The incidence data retained by the reel, before passing to the scene. -/
private structure Realizes (T : Table) (r : Reel) : Prop where
  active : ∀ i, r.active i ↔ i ∈ T.E.image cell
  event : ∀ i, r.active i → r.pos i ∈ T.E ∧ cell (r.pos i) = i
  mem : ∀ i, r.active i → ∀ k, (r.line i k).pt ∈ T.F k
  link : ∀ a b : Port, r.active a.1 → r.active b.1 →
    (r.linked a b ↔ (r.line a.1 a.2).pt = (r.line b.1 b.2).pt)
  same : ∀ i, r.active i → ∀ j, r.active j → ∀ k,
    r.flag i k j = true → r.line i k = r.line j k

private def encode (s : Finset Z) (p : Z → P) (l : Z → Slot → P)
    (hb : ∀ i k, |(l i k).1| ≤ 1) : Reel :=
  fun i => (decide (i ∈ s), (frac (p i).1, frac (p i).2), fun k =>
    ((⟨(l i k).1, abs_le.mp (hb i k)⟩, fun _ => ⟨0, by norm_num [Set.mem_Icc]⟩),
      fun j => decide (l i k = l j k)))

private lemma realize (T : Table) {g : ℝ} (hg : T.Bands g) : ∃ r, Realizes T r := by
  let s := T.E.image cell
  have pick (i : Z) (hi : i ∈ s) : ∃ a ∈ T.E, cell a = i := mem_image.mp hi
  choose! p hp hc using pick
  have incident (i : Z) (k : Slot) :
      ∃ u : P, |u.1| ≤ 1 ∧ (i ∈ s → u ∈ T.F k ∧ Hits u (p i)) := by
    by_cases hi : i ∈ s
    · obtain ⟨u, hu, hit⟩ := T.hit _ (hp i hi) k
      exact ⟨u, hg.1 k u hu, fun _ => ⟨hu, hit⟩⟩
    · exact ⟨0, by simp, fun hi' => (hi hi').elim⟩
  choose l hb hl using incident
  let r := encode s p l hb
  have ha (i : Z) : r.active i ↔ i ∈ s := decide_eq_true_iff
  have hpos (i : Z) (hi : r.active i) : r.pos i = p i := by
    have h := recover (p i)
    rw [hc i ((ha i).mp hi)] at h
    exact h
  have hpt (i : Z) (hi : r.active i) (k : Slot) : (r.line i k).pt = l i k := by
    refine Prod.ext rfl ?_
    change (r.pos i).2 - (r.pos i).1 * (l i k).1 = (l i k).2
    rw [hpos i hi, sub_eq_iff_eq_add]
    exact (hl i k ((ha i).mp hi)).2
  have hflag (i : Z) (k : Slot) (j : Z) : r.flag i k j = true ↔ l i k = l j k :=
    decide_eq_true_iff
  refine ⟨r, ha, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hpos i hi]
    exact ⟨hp i ((ha i).mp hi), hc i ((ha i).mp hi)⟩
  · intro i hi k
    rw [hpt i hi]
    exact (hl i k ((ha i).mp hi)).1
  · rintro ⟨i,k⟩ ⟨j,m⟩ hi hj
    change k = m ∧ r.flag i k j = true ↔ (r.line i k).pt = (r.line j m).pt
    rw [hpt i hi, hpt j hj, hflag]
    constructor
    · rintro ⟨rfl,h⟩
      exact h
    · intro h
      have e := slot_eq (hl i k ((ha i).mp hi)).1 (hl j m ((ha j).mp hj)).1 h
      subst m
      exact ⟨rfl, h⟩
  · intro i hi j hj k hij
    have he := (hflag i k j).mp hij
    have e := (hpt i hi k).trans (he.trans (hpt j hj k).symm)
    refine Prod.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)) (Prod.ext ?_ ?_)
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd e
    · exact congrArg (fun u : P => fun a => decide (u = l a k)) he

/-- The actual coordinates already realize every finite linked pattern. -/
private lemma approx {T : Table} {r : Reel} (hr : Realizes T r) : r.Approx := by
  classical
  intro ι κ _ _ e f c hpat
  refine subset_closure ?_
  let w : ι → P := fun i => (r.line (f i).1 (f i).2).pt
  change Plain e w
  have hmem (i : ι) : w i ∈ univ.biUnion T.F :=
    mem_biUnion.mpr ⟨(f i).2, mem_univ _, hr.mem _ (hpat.1 i) _⟩
  have hinj : Function.Injective (fun i => (w i).1) := by
    intro i j hij
    have he : w i = w j := T.clean.1 (hmem i) (hmem j) hij
    exact hpat.2.1 i j ((hr.link (f i) (f j) (hpat.1 i) (hpat.1 j)).mpr he)
  refine ⟨hinj, ?_, ?_⟩
  · intro a
    refine ⟨r.pos (c a), fun k => ?_⟩
    have he : w (e a k) = (r.line (c a) k).pt :=
      (hr.link (f (e a k)) (c a,k) (hpat.1 _) (hpat.2.2.1 a)).mp (hpat.2.2.2 a k)
    rw [he]
    exact (sub_add_cancel (r.pos (c a)).2 ((r.pos (c a)).1 * (r.paint (c a) k).v)).symm
  · rintro u hu ⟨p,hp⟩
    have hc : (univ : Finset (Fin 5)).card ≤ ((univ.biUnion T.F).filter (Hits · p)).card := by
      apply card_le_card_of_injOn (fun i => w (u i))
      · exact fun i _ => mem_filter.mpr ⟨hmem (u i), hp i⟩
      · intro i _ j _ h
        exact hu (hinj (congrArg Prod.fst h))
    have h := hc.trans (T.clean.2 p)
    simp at h

private lemma good {T : Table} {r : Reel} {g : ℝ} {n : ℕ}
    (hr : Realizes T r) (hg : T.Bands g) (hs : T.Spaced n) : r.Good g := by
  refine ⟨?_, hr.same, ?_, ?_, approx hr⟩
  · intro i hi k
    exact ((hr.link (i,k) (i,k) hi hi).mpr rfl).2
  · intro i hi j hj hne
    obtain ⟨pi,ci⟩ := hr.event i hi
    obtain ⟨pj,cj⟩ := hr.event j hj
    exact hs.2 _ pi _ pj (fun h => hne (ci.symm.trans ((congrArg cell h).trans cj)))
  · intro i hi j hj k m hkm
    exact hg.2 k m hkm _ (hr.mem i hi k) _ (hr.mem j hj m)

private lemma patch_bound {δ g : ℝ} {n : ℕ} {T : Table} (hb : T.Big δ n)
    (x : Scene g) (hr : Realizes T x.raw) (s : Finset Z) : (x.patch s).card ≤ 4 * n := by
  calc
    _ ≤ (univ.biUnion T.F).card := by
      apply card_le_card_of_injOn Wire.pt
      · intro l hl
        obtain ⟨i, _, hi, k, rfl⟩ := x.mem_patch.mp hl
        exact mem_biUnion.mpr ⟨k, mem_univ _, hr.mem i hi k⟩
      · intro l hl m hm he
        obtain ⟨i, _, hi, k, rfl⟩ := x.mem_patch.mp hl
        obtain ⟨j, _, hj, t, rfl⟩ := x.mem_patch.mp hm
        exact (x.linked_iff (a := (i,k)) (b := (j,t)) hi hj).mp
          ((hr.link (i,k) (j,t) hi hj).mpr he)
    _ ≤ ∑ k, (T.F k).card := card_biUnion_le
    _ ≤ ∑ _k : Slot, n := sum_le_sum fun k _ => hb.1 k
    _ = 4 * n := by simp [Slot]

end TableEmbed

open TableEmbed in
/-- Encode all events of a spaced table, with no extra lines, in a scene. -/
theorem embed {δ g : ℝ} {n : ℕ} (T : Table) (hb : T.Big δ n) (hg : T.Bands g)
    (hs : T.Spaced n) : ∃ (x : Scene g) (L : Finset Wire), x.lines = (L : Set Wire) ∧
    L.card ≤ 4*n ∧ T.E.card ≤ ((sq n).filter x.live).card := by
  obtain ⟨r, hr⟩ := realize T hg
  let x : Scene g := ⟨r, good hr hg hs⟩
  refine ⟨x, x.patch (T.E.image cell), ?_, patch_bound hb x hr _, ?_⟩
  · refine Set.Subset.antisymm ?_ (x.patch_sub _)
    rintro _ ⟨i,hi,k,rfl⟩
    exact x.mem_patch.mpr ⟨i, (hr.active i).mp hi, hi, k, rfl⟩
  · refine card_le_card_of_injOn cell ?_ (cell_inj hs)
    intro p hp
    exact mem_filter.mpr ⟨cell_mem (hs.1 p hp), (hr.active _).mpr (mem_image_of_mem cell hp)⟩

end
end Four

/- Cost and density of invariant configurations. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

def tent (b : ℝ) := max 0 (1 - |b|)
@[fun_prop] lemma cont_tent : Continuous tent := by unfold tent; fun_prop
lemma tent_nn (b : ℝ) : 0 ≤ tent b := le_max_left ..
lemma tent_le (b : ℝ) : tent b ≤ 1 := max_le zero_le_one (sub_le_self _ (abs_nonneg _))
lemma tent_eq_zero {b : ℝ} (h : 1 ≤ |b|) : tent b = 0 := max_eq_left (sub_nonpos.mpr h)

namespace Scene
abbrev Law (g : ℝ) := ProbabilityMeasure (Scene g)
variable {g : ℝ}

def bill (n : ℕ) (x : Scene g) : ℝ := ∑ l ∈ x.patch (sq n), tent l.b
@[fun_prop] lemma cont_bill (n : ℕ) : Continuous (bill (g := g) n) :=
  continuous_patch_sum (sq n) (x := id) continuous_id (F := fun _ l => tent l.b)
    (cont_tent.comp continuous_snd.snd.fst)
lemma bill_nn (x : Scene g) (n : ℕ) : 0 ≤ bill n x := Finset.sum_nonneg fun _ _ => tent_nn _
lemma bill_mono (x : Scene g) : Monotone (fun n => bill n x) := by
  intro n m h
  have hsub : sq n ⊆ sq m := fun i hi => mem_sq.mpr ((mem_sq.mp hi).trans (by exact_mod_cast h))
  exact sum_le_sum_of_subset_of_nonneg (x.patch_mono hsub) fun _ _ _ => tent_nn _

def Fine (x : Scene g) := ∀ j : Z, BddAbove (Set.range (fun n => bill n ((act g).shift j x)))

def window (x : Scene g) (R : ℝ) := {l ∈ x.lines | |l.b| ≤ R}
open scoped Classical in
def win (x : Scene g) (R : ℝ) : Finset Wire := if h : (x.window R).Finite then h.toFinset else ∅

open scoped Classical in
def read (f : Hue → ℝ) (x : Scene g) : ℝ :=
  if x.Fine then ∑ l ∈ x.win 1, tent l.b * f l.hue else 0

def density (μ : Law g) := ∫ x, x.event ∂(μ : Measure (Scene g))
def charge (μ : Law g) (n : ℕ) := ∫ x, bill n x ∂(μ : Measure (Scene g))
def Spend (μ : Law g) (a : ℝ) := ∀ n, charge μ n ≤ a
def Invar (g : ℝ) := (act g).Inv

theorem cont_density : Continuous (density (g := g)) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨event,cont_event⟩ : C(Scene g, ℝ))
theorem cont_charge (n : ℕ) : Continuous (fun μ : Law g => charge μ n) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨bill n,cont_bill n⟩ : C(Scene g, ℝ))
theorem charge_nn (μ : Law g) (n : ℕ) : 0 ≤ charge μ n := integral_nonneg (fun x => x.bill_nn n)
theorem charge_mono (μ : Law g) : Monotone (charge μ) := fun i j h =>
  integral_mono ((cont_bill i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cont_bill j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => x.bill_mono h)
theorem density_le_one (μ : Law g) : density μ ≤ 1 := by
  have h : event ≤ fun _ : Scene g => (1:ℝ) := fun x => by unfold event; split <;> simp
  simpa [density] using (integral_mono (μ := (μ : Measure (Scene g)))
    (cont_event.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const _) h)

/-- `μ` has optimal event-to-line ratio `r`. -/
structure Best (μ : Law g) (r : ℝ) : Prop where
  ext : Extremal (Invar g) μ
  pos : 0 < density μ
  spend : Spend μ (density μ / r)

structure Price (g r : ℝ) : Prop where
  pos : 0 < r
  bound : ∀ ν ∈ Invar g, ∀ a : ℝ, Spend ν a → density ν ≤ r*a

structure Chosen (μ : Law g) (r : ℝ) : Prop extends Best μ r where
  small : ∀ ν : Law g, Best ν r → density μ < 2 * density ν

def StartLemma := DenseSpaced → ∃ g : ℝ, 0 < g ∧ ∃ μ ∈ Invar g, 0 < density μ ∧ Spend μ 10

def QuadLemma := ∀ g : ℝ, 0 < g → ∃ C : ℝ, 0 < C ∧
  ∀ μ : Law g, Extremal (Invar g) μ → ∀ a : ℝ, Spend μ a → density μ ≤ C*a^2

def PriceLemma := DenseSpaced → ∃ g r : ℝ, 0 < g ∧ Price g r ∧ ∃ μ : Law g, Chosen μ r
end Scene

end
end Four

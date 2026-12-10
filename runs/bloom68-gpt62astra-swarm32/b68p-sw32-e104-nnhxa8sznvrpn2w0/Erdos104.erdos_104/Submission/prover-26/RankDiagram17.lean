import Submission.RankBits17
import Submission.ExactPlane104

/-!
# The exact planar diagram of a rank code

`RankDiagram.compact` draws one fixed `Code` in the hyperreal plane, from real drawings
on arbitrary finite windows and avoidance of finite lists of nonzero rational polynomials.
The restrictions apply only to marked sites and active slots. No bounds on coordinates,
coherence of the finite drawings, or properties of `Same` are assumed.

`RankDiagram.finitelyRealizable_of_samples` selects a single matching rooted sample for
each window and polynomial list. `RankDiagram.compact_of_samples` combines this transfer
with compactness. The finite sample geometry itself is supplied through `SampleWindows`.
-/

namespace Erdos104.Stationary.RankDiagram

open Erdos104.ExactCompact.Plane

abbrev Point (K : Type*) := K × K

/-- The finite tests on `W`. Only restrictions of the coordinate maps to `W` and its
three roles are used; the maps may be extended arbitrarily elsewhere. -/
structure WindowModel {K : Type*} [Field K] [CharZero K] (x : Code)
    (W : Finset Grid) (P : Finset (Polynomial ℚ)) (q : Grid → Point K) (p : Slot → Point K) : Prop where
  site_inj : Set.InjOn q {u | u ∈ W ∧ Marked x u}
  slot_eq_iff : ∀ {s t : Slot}, s.1 ∈ W → t.1 ∈ W → Active x s → Active x t →
    (p s = p t ↔ Same x s t)
  unit : ∀ {s : Slot}, s.1 ∈ W → Active x s → distSq (p s) (q s.1) = 1
  avoids : ∀ {u : Grid}, u ∈ W → Marked x u → ∀ {i j : Role}, i ≠ j →
    ∀ f ∈ P, f ≠ 0 → Polynomial.aeval (distSq (p (u, i)) (p (u, j))) f ≠ 0

/-- One common real drawing for a window and an entire polynomial list. -/
def HasWindow (x : Code) (W : Finset Grid) (P : Finset (Polynomial ℚ)) : Prop :=
  ∃ (q : Grid → Point ℝ) (p : Slot → Point ℝ), WindowModel x W P q p

def FinitelyRealizable (x : Code) : Prop := ∀ W P, HasWindow x W P

/-- The infinite diagram on the *same* two coordinate maps. -/
structure Realizes {K : Type*} [Field K] [CharZero K] (x : Code)
    (q : Grid → Point K) (p : Slot → Point K) : Prop where
  site_inj : Set.InjOn q (Marked x)
  slot_eq_iff : ∀ {s t : Slot}, Active x s → Active x t → (p s = p t ↔ Same x s t)
  unit : ∀ {s : Slot}, Active x s → distSq (p s) (q s.1) = 1
  transcendental : ∀ {u : Grid}, Marked x u → ∀ {i j : Role}, i ≠ j →
    Transcendental ℚ (distSq (p (u, i)) (p (u, j)))

/-- Proper roles at a marked site are distinct: the nonzero test polynomial `X`
already rules out coincident endpoints. No separation estimate is needed. -/
theorem Realizes.role_injective {K : Type*} [Field K] [CharZero K] {x : Code}
    {q : Grid → Point K} {p : Slot → Point K} (h : Realizes x q p) {u : Grid}
    (hu : Marked x u) : Function.Injective (fun i : Role => p (u, i)) := by
  intro i j he
  by_contra hij
  have hn := (transcendental_iff_avoids p (u, i) (u, j)).1 (h.transcendental hu hij)
    Polynomial.X Polynomial.X_ne_zero
  change p (u, i) = p (u, j) at he
  simp [Req.Holds, he, distSq] at hn

theorem Realizes.not_same_of_ne {K : Type*} [Field K] [CharZero K] {x : Code}
    {q : Grid → Point K} {p : Slot → Point K} (h : Realizes x q p) {u : Grid}
    (hu : Marked x u) {i j : Role} (hij : i ≠ j) : ¬ Same x (u, i) (u, j) :=
  fun hs => hij (h.role_injective hu ((h.slot_eq_iff (s := (u, i)) (t := (u, j)) hu hu).2 hs))

/- Internally the site labels and the slot labels are disjoint. One ordinary test uses
at most two grid sites. The transcendence tests are separately indexed by proper pairs. -/

private abbrev Label := Grid ⊕ Slot

private inductive Test where
  | sites (u v : Grid)
  | slots (s t : Slot)
  | unit (s : Slot)
  deriving Encodable

private def Test.live (x : Code) : Test → Prop
  | .sites u v => Marked x u ∧ Marked x v ∧ u ≠ v
  | .slots s t => Active x s ∧ Active x t
  | .unit s => Active x s

private def Test.sitesUsed : Test → Finset Grid
  | .sites u v => {u, v}
  | .slots s t => {s.1, t.1}
  | .unit s => {s.1}

private noncomputable def Test.req (x : Code) : Test → Req Label
  | .sites u v => .apart (.inl u) (.inl v)
  | .slots s t => by
    classical
    exact if Same x s t then .same (.inr s) (.inr t) else .apart (.inr s) (.inr t)
  | .unit s => .unit (.inr s) (.inl s.1)

private theorem slots_holds_iff {K : Type*} [Field K] [CharZero K] (x : Code) (s t : Slot)
    (z : Label → Point K) : ((Test.slots s t).req x).Holds z ↔
      (z (.inr s) = z (.inr t) ↔ Same x s t) := by
  by_cases h : Same x s t <;> simp [Test.req, h, Req.Holds]

private abbrev ProperPair (x : Code) :=
  {e : Grid × Role × Role // Marked x e.1 ∧ e.2.1 ≠ e.2.2}

private def endpoints {x : Code} (e : ProperPair x) : Label × Label :=
  (.inr (e.val.1, e.val.2.1), .inr (e.val.1, e.val.2.2))

/-- Finite real realizability implies simultaneous hyperreal realization. In particular
negative `Same` bits are preserved as exact *disequalities*, even if some real distances
tend to zero. -/
theorem compact {x : Code} (h : FinitelyRealizable x) :
    ∃ (q : Grid → Point Hyperreal) (p : Slot → Point Hyperreal), Realizes x q p := by
  classical
  obtain ⟨z, hz, he⟩ := compact_with_transcendentals
    (fun t : {t : Test // t.live x} => t.val.req x) (@endpoints x) fun J A P => by
      let W := (J.biUnion fun t => t.val.sitesUsed) ∪ (A.image fun e => e.val.1)
      obtain ⟨q, p, hw⟩ := h W P
      refine ⟨Sum.elim q p, ?_, ?_⟩
      · rintro ⟨t, ht⟩ hJ
        have hs : t.sitesUsed ⊆ W := fun _ hu =>
          Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨⟨t, ht⟩, hJ, hu⟩)
        cases t with
        | sites u v =>
          obtain ⟨hu, hv, hne⟩ := ht
          exact fun heq => hne (hw.site_inj ⟨hs (by simp [Test.sitesUsed]), hu⟩
            ⟨hs (by simp [Test.sitesUsed]), hv⟩ heq)
        | slots s t =>
          exact (slots_holds_iff x s t _).2 (hw.slot_eq_iff (hs (by simp [Test.sitesUsed]))
            (hs (by simp [Test.sitesUsed])) ht.1 ht.2)
        | unit s => exact hw.unit (hs (by simp [Test.sitesUsed])) ht
      · intro e hA f hf hn
        exact hw.avoids (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hA))
          e.property.1 e.property.2 f hf hn
  refine ⟨fun u => z (.inl u), fun s => z (.inr s), ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    by_contra hne
    exact hz ⟨.sites u v, hu, hv, hne⟩ huv
  · intro s t hs ht
    exact (slots_holds_iff x s t z).1 (hz ⟨.slots s t, hs, ht⟩)
  · intro s hs
    exact hz ⟨.unit s, hs⟩
  · intro u hu i j hij
    exact he ⟨(u, i, j), hu, hij⟩

/-- Shrink a window and its polynomial list. The zero polynomial is never tested. -/
theorem WindowModel.restrict {K : Type*} [Field K] [CharZero K] {x : Code}
    {W W' : Finset Grid} {P P' : Finset (Polynomial ℚ)} {q : Grid → Point K} {p : Slot → Point K}
    (hw : WindowModel x W' P' q p) (hW : W ⊆ W') (hP : ∀ f ∈ P, f ≠ 0 → f ∈ P') :
    WindowModel x W P q p where
  site_inj := fun _ hu _ hv => hw.site_inj ⟨hW hu.1, hu.2⟩ ⟨hW hv.1, hv.2⟩
  slot_eq_iff := fun hs ht => hw.slot_eq_iff (hW hs) (hW ht)
  unit := fun hs => hw.unit (hW hs)
  avoids := fun {_} hu hm {_ _} hij f hf hn => hw.avoids (hW hu) hm hij f (hP f hf hn) hn

/-- Coordinates of the product of discrete bits, as used by finite cylinders. -/
abbrev Bit := Grid × Key

def markBit (u : Grid) : Bit := (u, .mark)

def sameBit (s t : Slot) : Bit := (s.1, .same s.2 (t.1 - s.1) t.2)

/-- All bits needed on `W`, including *ordered* slot pairs and false bits. No `next` bit
is used. In particular the displacement in a test is the actual signed grid difference. -/
def windowBits (W : Finset Grid) : Finset Bit :=
  let S : Finset Slot := W ×ˢ Finset.univ
  W.image markBit ∪ (S ×ˢ S).image (fun st => sameBit st.1 st.2)

theorem markBit_mem {W : Finset Grid} {u : Grid} (hu : u ∈ W) : markBit u ∈ windowBits W :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)

theorem sameBit_mem {W : Finset Grid} {s t : Slot} (hs : s.1 ∈ W) (ht : t.1 ∈ W) :
    sameBit s t ∈ windowBits W := by
  apply Finset.mem_union_right
  exact Finset.mem_image_of_mem (fun st : Slot × Slot => sameBit st.1 st.2)
    (Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hs, Finset.mem_univ _⟩,
      Finset.mem_product.2 ⟨ht, Finset.mem_univ _⟩⟩ : (s, t) ∈ _)

def AgreesOn (B : Finset Bit) (x y : Code) : Prop := ∀ b ∈ B, x b.1 b.2 = y b.1 b.2

theorem AgreesOn.symm {B : Finset Bit} {x y : Code} (h : AgreesOn B x y) : AgreesOn B y x :=
  fun b hb => (h b hb).symm

theorem AgreesOn.marked {W : Finset Grid} {x y : Code} (h : AgreesOn (windowBits W) x y)
    {u : Grid} (hu : u ∈ W) : Marked x u ↔ Marked y u := by
  unfold Marked
  rw [show x u .mark = y u .mark from h _ (markBit_mem hu)]

theorem AgreesOn.same {W : Finset Grid} {x y : Code} (h : AgreesOn (windowBits W) x y)
    {s t : Slot} (hs : s.1 ∈ W) (ht : t.1 ∈ W) : Same x s t ↔ Same y s t := by
  unfold Same
  rw [show x s.1 (.same s.2 (t.1 - s.1) t.2) = y s.1 (.same s.2 (t.1 - s.1) t.2) from
    h _ (sameBit_mem hs ht)]

/-- Finite test selection: the *same real coordinates* work for the target code once
this finite cylinder matches. No convergence of coordinates is used. -/
theorem WindowModel.of_agrees {K : Type*} [Field K] [CharZero K] {x y : Code}
    {W : Finset Grid} {P : Finset (Polynomial ℚ)} {q : Grid → Point K} {p : Slot → Point K}
    (hw : WindowModel x W P q p) (h : AgreesOn (windowBits W) x y) : WindowModel y W P q p where
  site_inj := fun _ hu _ hv => hw.site_inj ⟨hu.1, (h.marked hu.1).2 hu.2⟩
    ⟨hv.1, (h.marked hv.1).2 hv.2⟩
  slot_eq_iff := fun hs ht hms hmt =>
    (hw.slot_eq_iff hs ht ((h.marked hs).2 hms) ((h.marked ht).2 hmt)).trans (h.same hs ht)
  unit := fun hs hm => hw.unit hs ((h.marked hs).2 hm)
  avoids := fun hu hm => hw.avoids hu ((h.marked hu).2 hm)

open Filter

variable {Root : ℕ → Type*}

/-- Any finite cylinder can be matched by one root of an arbitrarily late sample.
`Root n` may in particular be the finite root type of a periodic sample. -/
def Approximates (sample : ∀ n, Root n → Code) (x : Code) : Prop :=
  ∀ (B : Finset Bit) (N : ℕ), ∃ n ≥ N, ∃ r : Root n, AgreesOn B (sample n r) x

/-- Local drawing input from the samples. For *fixed* `W,P`, all sufficiently late
samples work at every root. The threshold may depend on both `W` and `P`. -/
def SampleWindows (sample : ∀ n, Root n → Code) : Prop :=
  ∀ (W : Finset Grid) (P : Finset (Polynomial ℚ)), ∀ᶠ n in atTop, ∀ r : Root n,
    HasWindow (sample n r) W P

/-- Frequency-of-cylinder form of the bit-approximation input. -/
theorem approximates_iff_frequently {sample : ∀ n, Root n → Code} {x : Code} :
    Approximates sample x ↔ ∀ B : Finset Bit, ∃ᶠ n in atTop, ∃ r : Root n,
      AgreesOn B (sample n r) x := by
  simp only [Approximates, frequently_atTop]

/-- A single rooted subsequence with stages tending to infinity and eventual agreement
at each individual bit suffices. The intersection here is finite, not countable. -/
theorem approximates_of_sequence {sample : ∀ n, Root n → Code} {x : Code} {stage : ℕ → ℕ}
    (root : ∀ k, Root (stage k)) (hstage : Tendsto stage atTop atTop)
    (hbit : ∀ u j, ∀ᶠ k in atTop, sample (stage k) (root k) u j = x u j) : Approximates sample x := by
  intro B N
  have hB : ∀ᶠ k in atTop, AgreesOn B (sample (stage k) (root k)) x :=
    (eventually_all_finset B).2 fun b _ => hbit b.1 b.2
  obtain ⟨k, hk, hmatch⟩ := ((hstage.eventually (eventually_ge_atTop N)).and hB).exists
  exact ⟨stage k, hk, root k, hmatch⟩

/-- Optional growing-window/list input. No stage needs to avoid all polynomial roots,
and the lists need not be monotone. Each nonzero polynomial must eventually be tested. -/
theorem sampleWindows_of_exhaustion {sample : ∀ n, Root n → Code}
    (windows : ℕ → Finset Grid) (lists : ℕ → Finset (Polynomial ℚ))
    (hW : ∀ u, ∀ᶠ n in atTop, u ∈ windows n)
    (hP : ∀ f, f ≠ 0 → ∀ᶠ n in atTop, f ∈ lists n)
    (hdraw : ∀ᶠ n in atTop, ∀ r : Root n, HasWindow (sample n r) (windows n) (lists n)) :
    SampleWindows sample := by
  classical
  intro W P
  have hw : ∀ᶠ n in atTop, ∀ u ∈ W, u ∈ windows n :=
    (eventually_all_finset W).2 fun u _ => hW u
  have hp : ∀ᶠ n in atTop, ∀ f ∈ P.erase 0, f ∈ lists n :=
    (eventually_all_finset _).2 fun f hf => hP f (Finset.mem_erase.1 hf).1
  filter_upwards [hdraw, hw, hp] with n hn hwn hpn
  intro r
  obtain ⟨q, p, hqp⟩ := hn r
  exact ⟨q, p, hqp.restrict (fun _ hu => hwn _ hu)
    (fun f hf hne => hpn f (Finset.mem_erase.2 ⟨hne, hf⟩))⟩

/-- Select one sufficiently late root matching *all* window tests, and reuse its real
window drawing. The root and its coordinates may depend on `W,P`. -/
theorem finitelyRealizable_of_samples {sample : ∀ n, Root n → Code} {x : Code}
    (ha : Approximates sample x) (hw : SampleWindows sample) : FinitelyRealizable x := by
  intro W P
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hw W P)
  obtain ⟨n, hn, r, hr⟩ := ha (windowBits W) N
  obtain ⟨q, p, hd⟩ := hN n hn r
  exact ⟨q, p, hd.of_agrees hr⟩

/-- Sample-to-diagram interface; no finite quotient or root-selection scheme is fixed. -/
theorem compact_of_samples {sample : ∀ n, Root n → Code} {x : Code}
    (ha : Approximates sample x) (hw : SampleWindows sample) :
    ∃ (q : Grid → Point Hyperreal) (p : Slot → Point Hyperreal), Realizes x q p :=
  compact (finitelyRealizable_of_samples ha hw)

end Erdos104.Stationary.RankDiagram

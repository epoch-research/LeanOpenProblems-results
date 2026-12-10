import Submission.CofullPins104
import Submission.CenterRestrict104

/-! # Persistent true-star rows whose coordinates belong to one subfield

`Diagram` contains actual coordinates in the indicated field, and the same center
observable in every row and window. No universal fixing of an algebraic closure
or choice of a measurable field model is assumed. `extract_based_rows` uses only
the subfield and cofull error supplied by the rational seed step of the argument.
-/
noncomputable section
set_option linter.style.openClassical false
namespace Erdos104.CofullPins
open Finset Filter Erdos104.CenterRestrict
open scoped Classical

variable {K : Type*} [Field K]
variable {V E D : Type*}

/-- Original true-coordinate data needed only on active stars. Injectivity of
centers is only required on sites that actually occur. -/
structure Planar [CharZero K] (W : Windows V E D) (A : Set V) (p : V → Point K) (q : E → Point K) : Prop where
  pin_inj : Set.InjOn p A
  center_inj : ∀ v w, v ∈ A → w ∈ A → ∀ r s e f,
    e ∈ W.sites v r → f ∈ W.sites w s → q e = q f → e = f
  distinct : ∀ v ∈ A, ∀ r e, e ∈ W.sites v r →
    p v ≠ p (W.b v e) ∧ p v ≠ p (W.c v e) ∧ p (W.b v e) ≠ p (W.c v e)
  unit : ∀ v ∈ A, ∀ r e, e ∈ W.sites v r →
    Inc (p v) (q e) ∧ Inc (p (W.b v e)) (q e) ∧ Inc (p (W.c v e)) (q e)
  moves : ∀ v ∈ A, ∀ r e, e ∈ W.sites v r →
    Transcendental ℚ (distSq (p v) (p (W.b v e))) ∧
    Transcendental ℚ (distSq (p v) (p (W.c v e)))

/-- The point-coordinate interface for the persistent-column endpoint, already
restricted to the field of interest. At every row, `window r` is one pool valid
for *both* B and C, which need not globally have disjoint images. -/
structure Diagram (F E D : Type*) [Field F] [CharZero F] (l : Filter D) where
  pin : ℕ ↪ Point F
  window : D → Finset (Point F)
  sites : ℕ → D → Finset E
  q : E → Point F
  b : ℕ → E → Point F
  c : ℕ → E → Point F
  L : ℕ
  Krow : ℕ
  Krow_pos : 0 < Krow
  grow : Tendsto (fun r ↦ (window r).card) l atTop
  freq : ∀ i, ∀ᶠ r in l, (window r).card ≤ Krow * (sites i r).card
  center_inj : ∀ i j r s e f, e ∈ sites i r → f ∈ sites j s → q e = q f → e = f
  b_mem : ∀ i r e, e ∈ sites i r → b i e ∈ window r
  c_mem : ∀ i r e, e ∈ sites i r → c i e ∈ window r
  b_cap : ∀ i r x, ((sites i r).filter fun e ↦ b i e = x).card ≤ L
  c_cap : ∀ i r x, ((sites i r).filter fun e ↦ c i e = x).card ≤ L
  distinct : ∀ i r e, e ∈ sites i r → pin i ≠ b i e ∧ pin i ≠ c i e ∧ b i e ≠ c i e
  unit : ∀ i r e, e ∈ sites i r → Inc (pin i) (q e) ∧ Inc (b i e) (q e) ∧ Inc (c i e) (q e)
  moves : ∀ i r e, e ∈ sites i r →
    Transcendental ℚ (distSq (pin i) (b i e)) ∧ Transcendental ℚ (distSq (pin i) (c i e))

/-- Only used to define harmless values off of the stated active domains. -/
def readPoint (F : Subfield K) (z : Point K) : Point F :=
  if h : Based F z then restrictPoint F z h else (0,0)

theorem cast_readPoint {F : Subfield K} {z : Point K} (h : Based F z) : castPoint F (readPoint F z) = z :=
  by simp [readPoint, h]

theorem readPoint_ne {F : Subfield K} {z w : Point K} (hz : Based F z) (hw : Based F w) (h : z ≠ w) :
    readPoint F z ≠ readPoint F w := by
  intro he
  exact h (by simpa only [cast_readPoint hz,cast_readPoint hw] using congrArg (castPoint F) he)

theorem readPoint_inc {F : Subfield K} {z w : Point K} (hz : Based F z) (hw : Based F w) (h : Inc z w) :
    Inc (readPoint F z) (readPoint F w) := by simpa [readPoint,hz,hw] using h

theorem readPoint_trans [CharZero K] {F : Subfield K} {z w : Point K} (hz : Based F z) (hw : Based F w)
    (h : Transcendental ℚ (distSq z w)) : Transcendental ℚ (distSq (readPoint F z) (readPoint F w)) := by
  simpa [readPoint,hz,hw] using h

private theorem filtered_cap (R : Finset E) (T : Set V) (p : V → Point K) (F : Subfield K)
    (x : E → V) (L : ℕ) (mT : ∀ e ∈ R, x e ∈ T) (hp : Set.InjOn p T)
    (hc : ∀ e ∈ R, Based F (p (x e))) (hL : ∀ v, (R.filter fun e ↦ x e = v).card ≤ L)
    (z : Point F) : (R.filter fun e ↦ readPoint F (p (x e)) = z).card ≤ L := by
  classical
  by_cases h : (R.filter fun e ↦ readPoint F (p (x e)) = z).Nonempty
  · obtain ⟨a, ha⟩ := h
    obtain ⟨ha,haz⟩ := mem_filter.1 ha
    refine (card_le_card ?_).trans (hL (x a))
    intro e he
    obtain ⟨he,hez⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨he, hp (mT e he) (mT a ha) (by
      simpa only [cast_readPoint (hc e he), cast_readPoint (hc a ha)] using
        congrArg (castPoint F) (hez.trans haz.symm))⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp

/-- Transport the sparse-exception, persistent pin data into a `Diagram` entirely over `F`. -/
theorem extract_based_rows [LinearOrder K] [IsStrictOrderedRing K] (W : Windows V E D) (A : Set V) (hA : A.Nonempty)
    (p : V → Point K) (q : E → Point K) (G : Planar W A p q) (F : Subfield K)
    {l : Filter D} [l.NeBot] {scale : D → ℝ} (hs : Tendsto scale l atTop) {C κ : ℝ} (hκ : 0 < κ)
    (hwin : ∀ r, (W.window r : Set V) ⊆ A)
    (hu : ∀ᶠ r in l, ((W.window r).card : ℝ) ≤ C * scale r)
    (hv : ∀ v ∈ A, ∀ᶠ r in l, κ * scale r ≤ ((W.sites v r).card : ℝ))
    (hco : (fun r ↦ (((W.window r).filter fun x ↦ ¬Based F (p x)).card : ℝ)) =o[l] scale) :
    Nonempty (Diagram F E D l) := by
  classical
  let P (v : V) := Based F (p v)
  obtain ⟨pin,hpin,hGrow,Krow,hKr,hfreq⟩ := W.extract P hs hκ A hA hwin hu hv hco
  let pt (v : V) := readPoint F (p v)
  let win (r : D) := (W.kept P r).image pt
  have win_inj (r : D) : Set.InjOn pt (W.kept P r : Set V) := by
    intro a ha b hb h
    obtain ⟨ha,ha'⟩ := (W.mem_kept P).1 ha
    obtain ⟨hb,hb'⟩ := (W.mem_kept P).1 hb
    exact G.pin_inj (hwin r ha) (hwin r hb) (by
      simpa only [pt,cast_readPoint ha',cast_readPoint hb'] using congrArg (castPoint F) h)
  have win_card (r) : (win r).card = (W.kept P r).card := card_image_of_injOn (win_inj r)
  let pin' : ℕ ↪ Point F := ⟨fun i ↦ pt (pin i), fun i j h ↦ pin.injective (G.pin_inj
    (hpin i).1 (hpin j).1 (by
      simpa only [pt,cast_readPoint (hpin i).2,cast_readPoint (hpin j).2] using congrArg (castPoint F) h))⟩
  have packet (i r e) (h : e ∈ W.stars P (pin i) r) := (W.mem_stars P).1 h
  have qgood (i r e) (h : e ∈ W.stars P (pin i) r) : Based F (q e) := by
    obtain ⟨he,hb,hc⟩ := packet i r e h
    obtain ⟨hab,hac,hbc⟩ := G.distinct _ (hpin i).1 _ _ he
    obtain ⟨ia,ib,ic⟩ := G.unit _ (hpin i).1 _ _ he
    exact based_center_of_three_inc F hab hac hbc (hpin i).2 hb hc ia ib ic
  refine ⟨{
    pin := pin'
    window := win
    sites := fun i r ↦ W.stars P (pin i) r
    q := readPoint F ∘ q
    b := fun i e ↦ pt (W.b (pin i) e)
    c := fun i e ↦ pt (W.c (pin i) e)
    L := W.L
    Krow := Krow
    Krow_pos := hKr
    grow := ?_
    freq := ?_
    center_inj := ?_
    b_mem := ?_
    c_mem := ?_
    b_cap := ?_
    c_cap := ?_
    distinct := ?_
    unit := ?_
    moves := ?_
  }⟩
  · simpa only [win_card] using hGrow
  · simpa only [win_card] using hfreq
  · intro i j r s e f he hf heq
    exact G.center_inj _ _ (hpin i).1 (hpin j).1 _ _ _ _ (packet i r e he).1 (packet j s f hf).1 (by
      simpa only [Function.comp_apply,cast_readPoint (qgood i r e he),cast_readPoint (qgood j s f hf)]
        using congrArg (castPoint F) heq)
  · exact fun i r e he ↦ mem_image_of_mem _ (W.b_mem_kept P he)
  · exact fun i r e he ↦ mem_image_of_mem _ (W.c_mem_kept P he)
  · intro i r z
    convert filtered_cap _ A p F _ W.L (fun e he ↦ hwin r (W.b_mem _ r e (packet i r e he).1))
      G.pin_inj (fun e he ↦ (packet i r e he).2.1) (W.b_cap_stars P (pin i) r) z using 2
    ext e; simp [pt]
  · intro i r z
    convert filtered_cap _ A p F _ W.L (fun e he ↦ hwin r (W.c_mem _ r e (packet i r e he).1))
      G.pin_inj (fun e he ↦ (packet i r e he).2.2) (W.c_cap_stars P (pin i) r) z using 2
    ext e; simp [pt]
  · intro i r e h
    obtain ⟨he,hb,hc⟩ := packet i r e h
    obtain ⟨ab,ac,bc⟩ := G.distinct _ (hpin i).1 _ _ he
    exact ⟨readPoint_ne (hpin i).2 hb ab,readPoint_ne (hpin i).2 hc ac,readPoint_ne hb hc bc⟩
  · intro i r e h
    obtain ⟨he,hb,hc⟩ := packet i r e h
    obtain ⟨ia,ib,ic⟩ := G.unit _ (hpin i).1 _ _ he
    exact ⟨readPoint_inc (hpin i).2 (qgood i r e h) ia,readPoint_inc hb (qgood i r e h) ib,
      readPoint_inc hc (qgood i r e h) ic⟩
  · intro i r e h
    obtain ⟨he,hb,hc⟩ := packet i r e h
    obtain ⟨ab,ac⟩ := G.moves _ (hpin i).1 _ _ he
    exact ⟨readPoint_trans (hpin i).2 hb ab,readPoint_trans (hpin i).2 hc ac⟩

end Erdos104.CofullPins

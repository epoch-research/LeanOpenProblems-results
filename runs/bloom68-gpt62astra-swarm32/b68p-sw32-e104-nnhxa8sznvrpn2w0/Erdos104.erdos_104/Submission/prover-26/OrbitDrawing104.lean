import Submission.OrbitShell104
import Submission.TrueShell104
import Submission.StaticDrawing104

/-!
# A physical drawing of the surviving original-time orbits

Rank balls and error control use the scaled lattice geometry. Physical sites and
primary coordinates instead come from a single hyperreal drawing of the sample;
several strands may name the same primary. Only the two sibling lookups are
restricted to marks: the clocks and the ball cover retain every original time.
-/
noncomputable section

namespace Erdos104.OrbitDrawing
open ParallelDrift OrbitWindow OrbitShell RadiusGeom RealLens Set Filter
open scoped Asymptotics

variable {active : Cell → Prop} {e : Equiv.Perm (V active)} {M : Set Cell} {a : ℝ}

section Balls
variable (hf : NoCycles e) (H : Decor e M a) (s : ℕ) (hs : 1 ≤ s)

/-- The ball of *all times* is contained in the injective pullback of a finite slot window. -/
theorem finiteBalls : (geometry e hf H s hs).FiniteBalls := by
  intro R
  exact ((window active s R).finite_toSet.preimage (tick_injective e hf M).injOn).subset
    (fun _ hz => mem_window_of_norm_le s hs hz)

/-- The abstract strand ball and the concrete finite orbit window are exactly equal. -/
theorem ballStrands_eq_inBall (hb : (geometry e hf H s hs).FiniteBalls) (R : ℝ) :
    (geometry e hf H s hs).ballStrands hb R = inBall e (live e M) s R := by
  ext c
  rw [Clocks.mem_ballStrands, mem_inBall e _ s hs, radius_geometry]

/-- The two exceptional sets from the weighted count already work for the whole shell. -/
theorem errorControl_of_hasBuffers (b : Budget a) {w0 η : ℝ} (h : HasBuffers hf H s hs w0 η) :
    (geometry e hf H s hs).ErrorControl b w0 η := by
  intro δ hδ ξ hξ
  obtain ⟨L,hL⟩ := all_bad_counts hf H s hs b h hδ hξ
  refine ⟨L,hL.mono ?_⟩
  rintro R ⟨B,Y,hB,hY,hbad,hnear⟩
  exact ⟨B,Y,hB,hY,hbad,fun c hlo hhi => hnear c ⟨hlo,hhi⟩⟩

end Balls

/-- Replace only the local role of an original active token. -/
def atRole (t : V active) (j : Fin 3) : V active := ⟨(t.val.1,j),t.property⟩

def rotateToken (t : V active) (d : Fin 3) : V active := atRole t (t.val.2 + d)

/-- At a complete marked site look up the clock for the new role. At an unmarked
site there need not be a surviving clock for that role, so return the input. -/
noncomputable def turn (e : Equiv.Perm (V active)) (M : Set Cell) (d : Fin 3)
    (z : live e M × ℤ) : live e M × ℤ := by
  classical
  exact if hm : (tick e M z).val.1 ∈ M then
    (exists_tick_of_site (e := e) (rotateToken (tick e M z) d) hm).choose else z

lemma tick_turn (d : Fin 3) (z : live e M × ℤ) (hm : (tick e M z).val.1 ∈ M) :
    tick e M (turn e M d z) = rotateToken (tick e M z) d := by
  classical
  rw [turn, dif_pos hm]
  exact (exists_tick_of_site (e := e) (rotateToken (tick e M z) d) hm).choose_spec

lemma turn_of_not_marked (d : Fin 3) (z : live e M × ℤ) (hm : (tick e M z).val.1 ∉ M) :
    turn e M d z = z := by classical simp only [turn, dif_neg hm]

/-- The chosen turned clock is the *unique* live orbit-time with this token. -/
lemma eq_turn_iff (hf : NoCycles e) (d : Fin 3) (z w : live e M × ℤ) (hm : (tick e M z).val.1 ∈ M) :
    w = turn e M d z ↔ tick e M w = rotateToken (tick e M z) d :=
  ⟨fun h => h ▸ tick_turn d z hm, fun h => tick_injective e hf M (h.trans (tick_turn d z hm).symm)⟩

private lemma three_ne (j : Fin 3) : j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 1 ≠ j + 2 := by
  revert j; decide

/-- The three specified ticks exhaust the incidences of a retained site. -/
lemma eq_or_turn_of_cell (hf : NoCycles e) {z w : live e M × ℤ} (hm : (tick e M z).val.1 ∈ M)
    (hc : (tick e M w).val.1 = (tick e M z).val.1) :
    w = z ∨ w = turn e M 1 z ∨ w = turn e M 2 z := by
  have cover : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 := by decide
  rcases cover (tick e M z).val.2 (tick e M w).val.2 with hj | hj | hj
  · exact Or.inl (tick_injective e hf M (Subtype.ext (Prod.ext hc hj)))
  · exact Or.inr (Or.inl ((eq_turn_iff hf 1 z w hm).mpr (Subtype.ext (Prod.ext hc hj))))
  · exact Or.inr (Or.inr ((eq_turn_iff hf 2 z w hm).mpr (Subtype.ext (Prod.ext hc hj))))

/-- Physical data of one sample, independent of the cut, the rank scale and the
angle decoration. `p` is not required to separate different orbits. -/
structure Physical (e : Equiv.Perm (V active)) where
  q : Cell → Pt Hyperreal
  p : V active → Pt Hyperreal
  site_inj : InjOn q {x | active x}
  p_next : ∀ t, p (e t) = p t
  role_inj : ∀ x (hx : active x), Function.Injective (fun j : Fin 3 => p ⟨(x,j),hx⟩)
  unit : ∀ t, Inc (q t.val.1) (p t)

namespace Physical
variable (P : Physical e)

/-- Bilateral constancy uses only preservation by the successor, not any
injectivity or finiteness of the set of strands carrying a primary. -/
theorem p_clock (c : Orbit e) (k : ℤ) : P.p (clock e c k) = P.p c.out := by
  apply zpow_induction_left (g := e) (P := fun g => P.p (g c.out) = P.p c.out) rfl _ _ k
  · exact fun g h => (P.p_next (g c.out)).trans h
  · intro g h
    have hi := P.p_next (e.symm (g c.out))
    rw [Equiv.apply_symm_apply] at hi
    exact hi.symm.trans h

/-- Only coordinates actually attained by a retained orbit, with duplicates identified. -/
abbrev TruePrimary (M : Set Cell) := ↥(Set.range fun c : live e M => P.p c.val.out)

noncomputable def label (M : Set Cell) : live e M → P.TruePrimary M :=
  Set.rangeFactorization (fun c : live e M => P.p c.val.out)

theorem label_onto (M : Set Cell) : Function.Surjective (P.label M) := Set.rangeFactorization_surjective

lemma label_coord (z : live e M × ℤ) : (P.label M z.1).val = P.p (tick e M z) :=
  (P.p_clock z.1.val z.2).symm

/-- The arbitrary `.out` time does not enlarge the primary set: its coordinates
are exactly the image of the active tokens whose sites are retained. -/
theorem range_eq_marked_image (M : Set Cell) :
    Set.range (fun c : live e M => P.p c.val.out) = P.p '' {t | t.val.1 ∈ M} := by
  ext v
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨k,hk⟩ := c.property
    exact ⟨clock e c.val k,hk,P.p_clock c.val k⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨z,hz⟩ := exists_tick_of_site (e := e) t ht
    exact ⟨z.1,(P.label_coord z).trans (congrArg P.p hz)⟩

lemma turn_coord (d : Fin 3) (z : live e M × ℤ) (hm : (tick e M z).val.1 ∈ M) :
    (P.label M (turn e M d z).1).val = P.p (rotateToken (tick e M z) d) :=
  (P.label_coord _).trans (congrArg P.p (tick_turn d z hm))

lemma site_eq_iff (z w : live e M × ℤ) : P.q (tick e M z).val.1 = P.q (tick e M w).val.1 ↔
    (tick e M z).val.1 = (tick e M w).val.1 :=
  ⟨P.site_inj (tick e M z).property (tick e M w).property,congrArg P.q⟩

/-- Optional algebraic data, only for two *different* roles over the same marked
active site. For a drawing with this property on all active sites, ignore the
membership proof in `M`. No transcendence is inferred from unit incidence. -/
def SiteChords (M : Set Cell) : Prop := ∀ x (hx : active x), x ∈ M → ∀ i j : Fin 3, i ≠ j →
  Transcendental ℚ (distSq (P.p ⟨(x,i),hx⟩) (P.p ⟨(x,j),hx⟩))

section Drawing
variable (hf : NoCycles e) (H : Decor e M a) (s : ℕ) (hs : 1 ≤ s)

/-- Actual sites and actual primary coordinates on `OrbitShell.geometry`. `left`
and `right` turn one and two roles respectively, not one and two orbit steps. -/
noncomputable def drawing : (geometry e hf H s hs).Drawing (P.TruePrimary M) Hyperreal where
  id := P.label M
  onto := P.label_onto M
  p := Subtype.val
  pinj := Subtype.val_injective
  q := fun z => P.q (tick e M z).val.1
  qinj := fun c k _ n _ heq => H.injective_site c ((P.site_eq_iff (c,k) (c,n)).mp heq)
  left := turn e M 1
  right := turn e M 2
  left_mem z hm := by
    apply (mem_sib_iff hf H s hs z _).mpr
    rw [tick_turn 1 z hm]
    exact ⟨rfl,(three_ne _).1⟩
  right_mem z hm := by
    apply (mem_sib_iff hf H s hs z _).mpr
    rw [tick_turn 2 z hm]
    exact ⟨rfl,(three_ne _).2.1⟩
  distinct z hm := by
    intro heq
    have he := congrArg Subtype.val heq
    rw [P.turn_coord 1 z hm, P.turn_coord 2 z hm] at he
    exact (three_ne _).2.2 (P.role_inj _ (tick e M z).property he)
  occ z _ := by
    rw [P.label_coord z]
    exact P.unit _
  locc z hm := by
    rw [P.turn_coord 1 z hm]
    exact P.unit (rotateToken (tick e M z) 1)
  rocc z hm := by
    rw [P.turn_coord 2 z hm]
    exact P.unit (rotateToken (tick e M z) 2)
  star z w hm _ heq := by
    rcases eq_or_turn_of_cell hf hm ((P.site_eq_iff z w).mp heq).symm with h | h | h <;> simp [h]

/-- The drawing's point at every time (marked or not) is the original primary of that token. -/
theorem drawing_p_tick (z : live e M × ℤ) :
    (P.drawing hf H s hs).p ((P.drawing hf H s hs).id z.1) = P.p (tick e M z) := P.label_coord z

/-- Equality of physical centers detects exactly equality of rank positions, even across strands. -/
theorem drawing_q_eq_iff_X_eq (z w : live e M × ℤ) :
    (P.drawing hf H s hs).q z = (P.drawing hf H s hs).q w ↔
    (geometry e hf H s hs).X z.1 z.2 = (geometry e hf H s hs).X w.1 w.2 :=
  (P.site_eq_iff z w).trans (pos_eq_iff_cell s hs).symm

theorem drawing_q_tick (z : live e M × ℤ) :
    (P.drawing hf H s hs).q z = P.q (tick e M z).val.1 := rfl

/-- Every ordered marked sibling pair inherits its actual physical squared chord. -/
theorem chord_of_mem_sib (h : P.SiteChords M) (z w : live e M × ℤ)
    (hm : (geometry e hf H s hs).mark z.1 z.2) (hw : w ∈ (geometry e hf H s hs).sib z.1 z.2) :
    let D := P.drawing hf H s hs
    Transcendental ℚ (distSq (D.p (D.id z.1)) (D.p (D.id w.1))) := by
  dsimp only
  rw [P.drawing_p_tick hf H s hs z, P.drawing_p_tick hf H s hs w]
  obtain ⟨hc,hj⟩ := (mem_sib_iff hf H s hs z w).mp hw
  have hw' : tick e M w = atRole (tick e M z) (tick e M w).val.2 := Subtype.ext (Prod.ext hc.symm rfl)
  rw [hw']
  exact h _ (tick e M z).property hm _ _ hj

/-- Equal physical centers with different true labels have a transcendental
squared chord at a marked site (including the left/right chord). -/
theorem chord_of_eq_center (h : P.SiteChords M) (z w : live e M × ℤ)
    (hm : (geometry e hf H s hs).mark z.1 z.2) :
    let D := P.drawing hf H s hs
    D.q z = D.q w → D.id z.1 ≠ D.id w.1 → Transcendental ℚ (distSq (D.p (D.id z.1)) (D.p (D.id w.1))) := by
  intro D he hne
  have hc := (P.site_eq_iff z w).mp he
  apply P.chord_of_mem_sib hf H s hs h z w hm
  apply (mem_sib_iff hf H s hs z w).mpr
  refine ⟨hc,fun hj => hne ?_⟩
  exact congrArg (fun t : live e M × ℤ => P.label M t.1) (tick_injective e hf M (Subtype.ext (Prod.ext hc hj)))

/-- The two actual moving spokes required pointwise by the based-row bridge. -/
theorem moving_spokes (h : P.SiteChords M) (c : live e M) (k : ℤ) (hm : (geometry e hf H s hs).mark c k) :
    let D := P.drawing hf H s hs
    Transcendental ℚ (distSq (D.p (D.id c)) (D.p (D.id (D.left (c,k)).1))) ∧
    Transcendental ℚ (distSq (D.p (D.id c)) (D.p (D.id (D.right (c,k)).1))) :=
  let D := P.drawing hf H s hs
  ⟨P.chord_of_mem_sib hf H s hs h (c,k) _ hm (D.left_mem _ hm),
   P.chord_of_mem_sib hf H s hs h (c,k) _ hm (D.right_mem _ hm)⟩

/-- The third side of the marked triangle, between the two other primaries. -/
theorem left_right_chord (h : P.SiteChords M) (z : live e M × ℤ) (hm : (geometry e hf H s hs).mark z.1 z.2) :
    let D := P.drawing hf H s hs
    Transcendental ℚ (distSq (D.p (D.id (D.left z).1)) (D.p (D.id (D.right z).1))) := by
  change Transcendental ℚ (distSq (P.label M (turn e M 1 z).1).val (P.label M (turn e M 2 z).1).val)
  rw [P.turn_coord 1 z hm, P.turn_coord 2 z hm]
  exact h _ (tick e M z).property hm _ _ (three_ne _).2.2

end Drawing
end Physical

section Area
open MeasureTheory ShellSeed
variable {Ω ι : Type*} [MeasurableSpace Ω] {τ : Cell → Ω → Ω} {A : Set Ω}
  {π : Measure (Ω × Fin 3)} {T : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)}
  {φ : ι → Ω × Fin 3 → ℝ} {w : Ω × Fin 3 → ℝ} {ω : Ω}
variable (P : Physical e) (ctl : AreaControl τ A π T φ w ω) (hw : ∀ u, 0 ≤ w u)
  (hA : ∀ x, active x → τ x ω ∈ A) (hjump : ∀ t : V active, 1 + (jump e t : ℝ) ≤ w (rooted τ ω t))
  (hf : NoCycles e) (H : Decor e M a) (s : ℕ) (hs : 1 ≤ s) {w0 η : ℝ}
  (hreg : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∃ L : ℝ,
    ∀ c k, rooted τ ω (clock e c.val k) ∈ MarkClock.regularSet π T φ ε B →
      (geometry e hf H s hs).Regular c k w0 η δ L)
include ctl hw hA hjump hreg

/-- Both inputs to the static theorem are consequences of the *same* area
control and itemwise regularity conversion; neither depends on `Physical`. -/
theorem estimates_of_areaControl (b : Budget a) :
    let G := geometry e hf H s hs
    let hb := finiteBalls hf H s hs
    (∃ W : ℝ, 0 < W ∧ ∀ᶠ R : ℝ in atTop, ((G.ballStrands hb R).card : ℝ) ≤ W*R) ∧
    G.ErrorControl b w0 η := by
  obtain ⟨⟨W,hW,hgrowth⟩,hbuf⟩ := buffers_of_areaControl ctl hw hA hjump hf H s hs hreg
  refine ⟨⟨W,hW,?_⟩,errorControl_of_hasBuffers hf H s hs b hbuf⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [ballStrands_eq_inBall]
  exact hgrowth R hR

/-- Conditional fixed-seed conclusion on the actual physical drawing. One finite
window supplies the field for *all* later windows. `RealStatic` is still an input. -/
theorem Physical.cofull_of_areaControl (b : Budget a) (hw0 : 0 < w0) (hη : 0 < η) (hη' : η ≤ 1)
    (static : TwinTransfer.RealStatic) :
    let D := P.drawing hf H s hs
    let S (n : ℕ) := D.trueBall (finiteBalls hf H s hs) (Clocks.ratio b ^ n)
    ∃ n₀ : ℕ, (fun n => ((off (seedField D.p (S n₀)) D.p (S n)).card : ℝ)) =o[atTop]
      (fun n : ℕ => Clocks.ratio b ^ n) := by
  obtain ⟨⟨W,_,hgrowth⟩,herr⟩ := estimates_of_areaControl ctl hw hA hjump hf H s hs hreg b
  exact (P.drawing hf H s hs).cofull_of_real_static (finiteBalls hf H s hs) b hw0 hη hη' herr hgrowth static

end Area
end Erdos104.OrbitDrawing

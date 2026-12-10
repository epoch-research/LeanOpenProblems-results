import Submission.LiftCapture

/-! From a uniform static mixed bound on finite germ sketches we obtain a *single*
finitely generated coordinate field and as many *fixed* bottom labels as prescribed
in arbitrarily large true patches. All smallness choices precede the common root;
both the root and the field are chosen before the unbounded target patch sizes. -/
noncomputable section
namespace Erdos104.FixedCapture
open Filter Finset ChooseRoot RootPrep GrowClean GridMax ExpandTile GermPatches LiftCapture
open scoped Classical
variable {ι E V : Type*} {N : ι → ℕ} {C : ℕ} {K δ c : ℝ} {u : Ultrafilter ι}
  {D : (i : ι) → Chart E V (N i) C K} {time : ι → V → E → ℕ}
  {p : Constants C K δ c} (F : PrepFamily u D time p)

/-- Original site coordinates, unaffected by internal rank charts. -/
abbrev Coord (V : Type*) := V → ℝ × ℝ

def first (pos : ι → Coord V) (z : F.Index) (v : V) := (pos z.1 v).1
def second (pos : ι → Coord V) (z : F.Index) (v : V) := (pos z.1 v).2

def Over (pos : ι → Coord V) (w : Ultrafilter F.Index) (B : IntermediateField ℚ (Point w ℝ)) (v : Point w V) : Prop :=
  eval w (first F pos) v ∈ B ∧ eval w (second F pos) v ∈ B

def coordField (pos : ι → Coord V) (w : Ultrafilter F.Index) (Y : Finset (Point w V)) :=
  IntermediateField.adjoin ℚ (↑(Y.image (eval w (first F pos)) ∪ Y.image (eval w (second F pos))) : Set (Point w ℝ))

theorem coordField_fg (pos : ι → Coord V) (w : Ultrafilter F.Index) (Y : Finset (Point w V)) : (coordField F pos w Y).FG :=
  IntermediateField.fg_adjoin_finset _

theorem over_seed (pos : ι → Coord V) (w : Ultrafilter F.Index) {Y : Finset (Point w V)} {v : Point w V} (hv : v ∈ Y) :
    Over F pos w (coordField F pos w Y) v :=
  ⟨IntermediateField.subset_adjoin _ _ (mem_union_left _ (mem_image_of_mem _ hv)),
   IntermediateField.subset_adjoin _ _ (mem_union_right _ (mem_image_of_mem _ hv))⟩

/-- A true lifted mark, in terms of original, not trimmed, mark families. -/
abbrev TrueMark (w : Ultrafilter F.Index) := test w (fun z e => e ∈ (D z.1).H)

/-- The only external geometric estimate required for the fixed-field capture.
In particular it suffices to have it on lifts of actual original diagrams with the
specified real coordinates. `capacity` is a common upper bound on the participating
sites, not required to be their exact number. -/
def SparseCharts (pos : ι → Coord V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ (w : Ultrafilter F.Index), w.map Sigma.fst = u →
    ∀ (B : IntermediateField ℚ (Point w ℝ)) (H : Finset (Point w E)) (capacity : ℕ),
      m ≤ capacity → (∀ e ∈ H, TrueMark F w e) → (H.biUnion (GermPatches.fiber w (sup F))).card ≤ capacity →
      ((mixed H (GermPatches.fiber w (sup F)) (Over F pos w B)).card:ℝ) ≤ ε*(capacity:ℝ)^2

private lemma true_lift {w : Ultrafilter F.Index} {A : F.Index → Finset E} (hb : Bounded w A)
    (ha : ∀ᶠ z in w, A z ⊆ (D z.1).H) : ∀ e ∈ lift w A, TrueMark F w e := by
  intro e he
  induction e using Germ.inductionOn with | h e =>
    exact (((mem_lift hb e).mp he).and ha).mono fun _ hi => hi.2 hi.1

private theorem card_from_cap {w : Ultrafilter F.Index} {A : F.Index → Finset E} (hb : Bounded w A) {B : ℕ}
    (ha : ∀ᶠ z in w, ((A z).biUnion (sup F z)).card ≤ B) :
    ((lift w A).biUnion (GermPatches.fiber w (sup F))).card ≤ B := by
  let Y z := (A z).biUnion (sup F z)
  have hY : Bounded w Y := ⟨B,ha⟩
  have hsub : ∀ᶠ z in w, ∀ e ∈ A z, sup F z e ⊆ Y z :=
    Eventually.of_forall fun i e he v hv => mem_biUnion.mpr ⟨e,he,hv⟩
  rw [←lift_biUnion hb (FibersBounded.of_subset hY hsub)]
  exact card_lift_le ha

private lemma pow_ge (Z : ℝ) (a : ℝ) (ha : 0<a) : ∃b:ℕ, Z ≤ a*2^b := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (Z/a) (by norm_num : 1<(2:ℝ))
  exact ⟨b,(div_lt_iff₀ ha).mp hb |>.le.trans_eq (mul_comm ..)⟩

/-- Select the same finite pool from arbitrarily late standard top patches. This
finite pigeonhole only uses finitely many possible bottom labels, not a bounded
number of possible rational expressions for arbitrary top labels. -/
private theorem fixed_pool {X : Type*} {m : ℝ} (seed : Finset X) (T : Set ℕ) (hT : T.Infinite)
    (Y : ℕ → Finset X) (hm : ∀ j ∈ T, m ≤ (Y j ∩ seed).card) :
    ∃ W ⊆ seed, m ≤ W.card ∧ ∀ t : ℕ, ∃ j ∈ T, t ≤ j ∧ W ⊆ Y j := by
  let f (j : ℕ) := Y j ∩ seed
  have hf : Set.Finite (f '' T) := seed.powerset.finite_toSet.subset (by
    rintro W ⟨j,_,rfl⟩; exact mem_powerset.mpr inter_subset_right)
  have hex : ∃ W ∈ f '' T, Set.Infinite {j ∈ T | f j = W} := by
    by_contra! h
    apply hT; exact Set.Finite.of_finite_fibers f hf (fun W hW => h W hW)
  obtain ⟨W,⟨i,hi,rfl⟩,hW⟩ := hex
  refine ⟨_,inter_subset_right,hm i hi,?_⟩
  intro t; obtain ⟨j,hj,ht⟩ := hW.exists_gt t
  exact ⟨j,hj.1,ht.le,by change f i ⊆ Y j; rw [← hj.2]; exact inter_subset_left⟩

/-- Main fixed-field extraction. `pins N` may be prescribed using, e.g., the
uniform original-degree constant `p.κ / p.L`. The sparse input may have an arbitrary
qualitative (non-effective) modulus. -/
theorem persistent (pos : ι → Coord V) (sparse : SparseCharts F pos) (nPins : ℕ)
    (arity : ∀ᶠ i in u, ∀ e ∈ (D i).H, ((D i).supp e).card ≤ 3)
    (pairs : ∀ᶠ i in u, ∀ v ∈ (D i).sites, ∀ w ∈ (D i).sites, w ≠ v →
      ((pairMarks (D i).H (D i).supp v w).card:ℝ) ≤ 2) :
    ∃ (s : ℕ) (T : F.Lift s) (B : IntermediateField ℚ (Point T.w ℝ)) (pins : Finset (Point T.w V)),
      B.FG ∧ nPins ≤ pins.card ∧
      ∀ m : ℕ, ∃ J ∈ T.tops, m ≤ J ∧ ∃ G : Patch T J (Over F pos T.w B), pins ⊆ G.sites := by
  let q := max 1 ⌈p.L⌉₊
  have hq' : 1 ≤ q := le_max_left ..
  have hq : (0:ℝ)<q := by exact_mod_cast hq'
  have hLq : p.L ≤ q := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  let ν := p.α*(p.a / p.B)*(p.κ/2)
  have hB : (0:ℝ)<p.B := by exact_mod_cast p.B_pos
  have hν : 0<ν := by dsimp [ν]; exact mul_pos (mul_pos p.α_pos (div_pos p.a_pos hB)) (by linarith [p.κ_pos])
  let ε := min p.θ ν/(q:ℝ)^2
  have hε : 0<ε := div_pos (lt_min p.θ_pos hν) (sq_pos_of_pos hq)
  have hε' : ε * (q:ℝ)^2 = min p.θ ν := div_mul_cancel₀ _ (sq_pos_of_pos hq).ne'
  obtain ⟨m,hm⟩ := sparse ε hε
  obtain ⟨b,hb⟩ := pow_ge (nPins:ℝ) p.a p.a_pos
  obtain ⟨d,hd⟩ := pow_ge 2 p.γ p.γ_pos
  let s := max F.j0 (max b (max d m))
  have hs : F.j0 ≤ s := le_max_left ..
  have hbs : b ≤ s := le_trans (le_max_left ..) (le_max_right ..)
  have hds : d ≤ s := le_trans (le_max_left ..) ((le_max_right ..).trans (le_max_right ..))
  have hms : m ≤ s := le_trans (le_max_right ..) ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨T⟩ := F.exists_lift s hs
  let B := coordField F pos T.w (lift T.w (vertices F s))
  let col := Over F pos T.w B
  have seed : ∀ v ∈ lift T.w (vertices F s), col v := fun _ hv => over_seed F pos T.w hv
  have one (J : ℕ) (hJ : J ∈ T.tops) : Nonempty (Patch T J col) := by
    have hsj := T.bottom_le J hJ
    have grow : ∀ j : ℕ, s ≤ j → m ≤ q*2^j := fun j h => (hms.trans h).trans
      ((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_left _ (by omega)))
    refine LiftCapture.capture T hJ arity pairs ?_ col seed ?_ ?_
    · have hwd : 2^d ≤ width F J := ((Nat.pow_le_pow_right (by decide) (hds.trans hsj))).trans
        (Nat.le_mul_of_pos_left _ p.B_pos)
      have he : (2:ℝ)^d ≤ width F J := by exact_mod_cast hwd
      exact hd.trans (mul_le_mul_of_nonneg_left he p.γ_pos.le)
    · intro j hj
      have hsupp := true_lift F (window_mark_bound T j) (Eventually.of_forall fun z e he => F.sub _ (mem_filter.mp he).1)
      have hcap : ((lift T.w (region F j)).biUnion (GermPatches.fiber T.w (sup F))).card ≤ q*2^j := by
        refine card_from_cap F (window_mark_bound T j) ?_
        filter_upwards [window_site_cap T j] with z hz
        have h := hz.trans (mul_le_mul_of_nonneg_right hLq (by positivity))
        exact_mod_cast h
      have h := hm T.w T.map_fst B (lift T.w (region F j)) (q*2^j) (grow j (mem_Icc.mp hj).1) hsupp hcap
      push_cast at h; refine h.trans ?_
      rw [show ε*((q:ℝ)*2^j)^2 = (ε*(q:ℝ)^2)*(2:ℝ)^(2*j) by rw [mul_comm 2 j,pow_mul]; ring, hε']
      gcongr; exact min_le_left ..
    · have hsupp := true_lift F (top_mark_bound T hJ) (Eventually.of_forall fun z e he => F.sub _ (mem_filter.mp he).1)
      have hc : ((lift T.w (top F J)).biUnion (GermPatches.fiber T.w (sup F))).card ≤ q*width F J := by
        refine card_from_cap F (top_mark_bound T hJ) ?_
        filter_upwards [top_site_cap T hJ] with z hz
        have := hz.trans (mul_le_mul_of_nonneg_right hLq (by positivity)); exact_mod_cast this
      have hh : (2:ℕ)^J ≤ width F J := Nat.le_mul_of_pos_left _ p.B_pos
      have h := hm T.w T.map_fst B (lift T.w (top F J)) (q*width F J) ((grow J hsj).trans (Nat.mul_le_mul_left _ hh)) hsupp hc
      rw [Nat.cast_mul] at h
      rw [mul_pow,←mul_assoc,hε'] at h
      exact h.trans (mul_le_mul_of_nonneg_right (min_le_right p.θ ν) (sq_nonneg (width F J:ℝ)))
  let patch (J : ℕ) (hJ : J ∈ T.tops) := (one J hJ).some
  let Y (J : ℕ) := if hJ : J ∈ T.tops then (patch J hJ).sites else ∅
  have hcount (J : ℕ) (hJ : J ∈ T.tops) : (nPins:ℝ) ≤ (Y J ∩ lift T.w (vertices F s)).card := by
    rw [show Y J = _ from dif_pos hJ]; exact hb.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hbs) p.a_pos.le).trans (patch J hJ).pins)
  obtain ⟨Z,_,hZ,hall⟩ := fixed_pool (lift T.w (vertices F s)) T.tops T.infinite Y hcount
  refine ⟨s,T,B,Z,coordField_fg ..,Nat.cast_le.mp hZ,?_⟩
  intro t; obtain ⟨J,hJ,hr,hsub⟩ := hall t
  exact ⟨J,hJ,hr,patch J hJ,(show Y J = _ from dif_pos hJ) ▸ hsub⟩

end Erdos104.FixedCapture

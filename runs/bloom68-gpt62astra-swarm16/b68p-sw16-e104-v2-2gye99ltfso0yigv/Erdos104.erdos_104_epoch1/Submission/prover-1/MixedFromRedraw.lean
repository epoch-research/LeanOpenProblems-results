import Submission.CapturedReal
import Submission.UltraSpread

/-!
# From ordinary finite pinned redraws to mixed germ charts

The sole incidence input `PinnedRedrawBound` is a statement about a real Cartesian
unit-star drawing and a complex Cartesian drawing on the same finite labels. It is
enough to bound a family in which *every* first slot is fixed and *every* second
slot is moved. A third slot and the centers need not move. No field, automorphism,
filter, rate of decay, or geometric transfer principle occurs in this input.
-/

noncomputable section
namespace Erdos104.MixedFromRedraw
open Filter Finset CapturedReal GermPatches
open scoped Classical

/-- Site and center names are separate sorts; their *positions* can coincide. -/
abbrev Node (v h : ℕ) := Fin v ⊕ Fin h
abbrev Var (v h : ℕ) := Node v h × Bool
abbrev Drawing (R : Type*) (v h : ℕ) := Node v h → Plane R
abbrev Slots (v h : ℕ) := Fin h → Fin 3 → Fin v
abbrev Test (v h : ℕ) := MvPolynomial (Var v h) ℤ

variable {v h : ℕ}

def scalars {R : Type*} (p : Drawing R v h) (k : Var v h) : R :=
  if k.2 then (p k.1).2 else (p k.1).1

def castPt (a : Plane ℝ) : Plane ℂ := (a.1, a.2)

/-- Exactly one chosen triple per distinct named center, with all three true bars.
The slots are labels, not a list of three complex numbers in a split-coordinate chart. -/
structure Genuine {R : Type*} [Ring R] (s : Slots v h) (p : Drawing R v h) : Prop where
  sites : Function.Injective (fun i => p (.inl i))
  centers : Function.Injective (fun e => p (.inr e))
  distinct : ∀ e, Function.Injective (s e)
  bars : ∀ e j, sqDist (p (.inl (s e j))) (p (.inr e)) = 1

def delta (a b : Node v h) (k : Bool) : Test v h :=
  MvPolynomial.X (a,k) - MvPolynomial.X (b,k)

def distPoly (a b : Node v h) : Test v h := (delta a b false)^2 + (delta a b true)^2

/-- The default finite diagram records Cartesian coincidences (also between site and
center names), squared-distance zero, incidence, and diameter for *all* ordered
pairs. In particular a complex isotropic separation is not silently treated as a
positive real distance. Additional finite tests can be chosen by the geometry. -/
def guards (v h : ℕ) : Finset (Test v h) :=
  univ.biUnion fun a => univ.biUnion fun b =>
    {delta a b false, delta a b true, distPoly a b, distPoly a b - 1, distPoly a b - 4}

/-- Only equality and non-equality decisions for integral polynomials are shared:
no order, conjugation, embedding of the ambient germ field into ℂ, or entire
polynomial type is assumed. -/
structure PinnedRedraw (s : Slots v h) (extra : Finset (Test v h))
    (p : Drawing ℝ v h) (y : Drawing ℂ v h) : Prop where
  original : Genuine s p
  redraw : Genuine s y
  tests : UltraSpread.Matches (guards v h ∪ extra) (scalars (castPt ∘ p)) (scalars y)
  pinned : ∀ e, y (.inl (s e 0)) = castPt (p (.inl (s e 0)))
  moved : ∀ e, y (.inl (s e 1)) ≠ castPt (p (.inl (s e 1)))

/-- The geometry may prescribe its finite extra tests once the finite label
*template* is known, before seeing either drawing. `∅` suffices if the default
incidence and degeneracy checks are all that is used. -/
def MixedCost (η : ℝ) (capacity : ℕ) : Prop :=
  ∀ (v h : ℕ) (s : Slots v h), v ≤ capacity → ∃ extra : Finset (Test v h),
    ∀ p y, PinnedRedraw s extra p y → (h : ℝ) ≤ η * (capacity : ℝ)^2

def PinnedRedrawBound : Prop :=
  ∀ η : ℝ, 0 < η → ∃ m : ℕ, ∀ n : ℕ, m ≤ n → MixedCost η n

/-- Form of the ordinary input when the asymptotic estimate is stated at the
exact number of named sites rather than at any larger capacity. -/
def ExactCost (η : ℝ) (v : ℕ) : Prop :=
  ∀ (h : ℕ) (s : Slots v h), ∃ extra : Finset (Test v h),
    ∀ p y, PinnedRedraw s extra p y → (h : ℝ) ≤ η * (v : ℝ)^2

/-- Enough for diagrams with a bounded number of sites: a real triple determines
its center. No asymptotic estimate is used for this bound. -/
theorem Genuine.card_marks_le {s : Slots v h} {p : Drawing ℝ v h} (G : Genuine s p) : h ≤ v^3 := by
  let a (e : Fin h) (j : Fin 3) := p (.inl (s e j))
  have inj (e : Fin h) : Function.Injective (a e) := G.sites.comp (G.distinct e)
  have center (e : Fin h) : p (.inr e) = circumcenter (a e 0) (a e 1) (a e 2) :=
    eq_circumcenter_of_unit ((inj e).ne (by decide)) ((inj e).ne (by decide)) ((inj e).ne (by decide))
      (G.bars e 0) (G.bars e 1) (G.bars e 2)
  have hs : Function.Injective s := by
    intro e f he; apply G.centers; change p (.inr e) = p (.inr f); rw [center e,center f]; simp only [a,he]
  simpa using Fintype.card_le_of_injective s hs

/-- Pad the *bound*, not the drawings or the polynomial menu. If the true number
of sites is below the upstream threshold, the elementary cubic bound suffices. -/
theorem pinnedRedrawBound_of_exact
    (law : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ∀ v : ℕ, m ≤ v → ExactCost η v) : PinnedRedrawBound := by
  intro η hη; obtain ⟨m,hm⟩ := law η hη
  obtain ⟨l,hl⟩ := exists_nat_ge ((m:ℝ)^3 / η)
  refine ⟨max 1 l, fun n hn v h s hvn => ?_⟩
  by_cases hv : m ≤ v
  · obtain ⟨T,hT⟩ := hm v hv h s; refine ⟨T,fun x y hd => (hT x y hd).trans ?_⟩
    gcongr
  · refine ⟨∅,fun x _ hd => ?_⟩
    have hv' : (v:ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hv))
    have hl' : (l:ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right ..).trans hn)
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast ((le_max_left 1 l).trans hn)
    calc
      (h:ℝ) ≤ (v:ℝ)^3 := by exact_mod_cast hd.original.card_marks_le
      _ ≤ (m:ℝ)^3 := by gcongr
      _ ≤ (n:ℝ)*η := (div_le_iff₀ hη).mp (hl.trans hl')
      _ = η*(n:ℝ) := mul_comm ..
      _ ≤ η*(n:ℝ)^2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((n:ℝ)-1)]) hη.le

private lemma eval_delta {R : Type*} [CommRing R] (p : Drawing R v h) (a b : Node v h) (k : Bool) :
    UltraSpread.atZ (scalars p) (delta a b k) = scalars p (a,k) - scalars p (b,k) := by
  simp [UltraSpread.atZ, delta]

private lemma eval_dist {R : Type*} [CommRing R] (p : Drawing R v h) (a b : Node v h) :
    UltraSpread.atZ (scalars p) (distPoly a b) = sqDist (p a) (p b) := by
  simp [UltraSpread.atZ, distPoly, delta, sqDist, scalars]

private lemma in_guards (a b : Node v h) {t : Test v h}
    (ht : t ∈ ({delta a b false, delta a b true, distPoly a b,
      distPoly a b - 1, distPoly a b - 4} : Finset (Test v h))) : t ∈ guards v h :=
  mem_biUnion.mpr ⟨a,mem_univ _,mem_biUnion.mpr ⟨b,mem_univ _,ht⟩⟩

/-- How the finite mask enforces the ordinary geometry (no claim about signs). -/
theorem guard_eq_iff {R : Type*} [CommRing R] {x y : Drawing R v h}
    (matchG : UltraSpread.Matches (guards v h) (scalars x) (scalars y)) (a b : Node v h) :
    x a = x b ↔ y a = y b := by
  have coord (k : Bool) : scalars x (a,k) = scalars x (b,k) ↔ scalars y (a,k) = scalars y (b,k) := by
    simpa only [eval_delta,sub_eq_zero] using matchG _ (in_guards a b (t := delta a b k) (by cases k <;> simp))
  exact Prod.ext_iff.trans (((coord false).and (coord true)).trans Prod.ext_iff.symm)

/-- All three distance tests, in particular the two singular values `0,4`, survive. -/
theorem guard_dist_iff {R : Type*} [CommRing R] {x y : Drawing R v h}
    (matchG : UltraSpread.Matches (guards v h) (scalars x) (scalars y)) (a b : Node v h)
    {d : ℕ} (hd : d ∈ ({0,1,4} : Finset ℕ)) :
    sqDist (x a) (x b) = d ↔ sqDist (y a) (y b) = d := by
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · simpa only [eval_dist,Nat.cast_zero] using matchG _ (in_guards a b (t := distPoly a b) (by simp))
  · have he (p : Drawing R v h) : UltraSpread.atZ (scalars p) (distPoly a b - 1) = sqDist (p a) (p b) - 1 :=
      (map_sub (MvPolynomial.eval₂Hom (Int.castRingHom R) (scalars p)) _ _).trans (by rw [← eval_dist p, UltraSpread.atZ, map_one])
    simpa only [he,sub_eq_zero,Nat.cast_one] using matchG _ (in_guards a b (t := distPoly a b - 1) (by simp))
  · have he (p : Drawing R v h) : UltraSpread.atZ (scalars p) (distPoly a b - 4) = sqDist (p a) (p b) - 4 :=
      (map_sub (MvPolynomial.eval₂Hom (Int.castRingHom R) (scalars p)) _ _).trans (by rw [← eval_dist p, UltraSpread.atZ, map_ofNat])
    simpa only [he,sub_eq_zero,Nat.cast_ofNat] using matchG _ (in_guards a b (t := distPoly a b - 4) (by simp))

private theorem genuine_cast {s : Slots v h} {p : Drawing ℝ v h} (hp : Genuine s p) :
    Genuine s (castPt ∘ p) := by
  have hi : Function.Injective castPt := fun _ _ h => Prod.ext
    (Complex.ofReal_injective (congrArg Prod.fst h)) (Complex.ofReal_injective (congrArg Prod.snd h))
  refine ⟨hi.comp hp.sites, hi.comp hp.centers, hp.distinct, fun e j => ?_⟩
  change ((↑(p (.inl (s e j))).1 : ℂ) - ↑(p (.inr e)).1)^2 +
    ((↑(p (.inl (s e j))).2 : ℂ) - ↑(p (.inr e)).2)^2 = 1
  exact_mod_cast hp.bars e j

private theorem genuine_of_matches {s : Slots v h} {x y : Drawing ℂ v h}
    (hx : Genuine s x) (mt : UltraSpread.Matches (guards v h) (scalars x) (scalars y)) : Genuine s y := by
  refine ⟨fun _ _ he => hx.sites ((guard_eq_iff mt _ _).mpr he),
    fun _ _ he => hx.centers ((guard_eq_iff mt _ _).mpr he), hx.distinct, fun e j => ?_⟩
  have he := guard_dist_iff mt (.inl (s e j)) (.inr e) (d := 1) (by simp)
  simp only [Nat.cast_one] at he
  exact he.mp (hx.bars e j)

section Specialize
variable {Z : Type*} (w : Ultrafilter Z)

/-- Coordinatewise scalar extension of the field of real germs. -/
def complexify : Point w ℝ →+* Point w ℂ where
  toFun := Germ.map Complex.ofReal
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := Germ.inductionOn₂ x y fun f g => Germ.coe_eq.mpr <|
    Eventually.of_forall fun i => Complex.ofReal_add (f i) (g i)
  map_mul' x y := Germ.inductionOn₂ x y fun f g => Germ.coe_eq.mpr <|
    Eventually.of_forall fun i => Complex.ofReal_mul (f i) (g i)

/-- The subfield used for spread is the *image*, not a relative algebraic closure. -/
def imageField (B : IntermediateField ℚ (Point w ℝ)) : Subfield (Point w ℂ) :=
  B.toSubfield.map (complexify w)

@[simp] theorem mem_imageField (B : IntermediateField ℚ (Point w ℝ)) (r : Point w ℝ) :
    complexify w r ∈ imageField w B ↔ r ∈ B := by
  constructor
  · rintro ⟨s,hs,he⟩; exact (complexify w).injective he ▸ hs
  · intro hr; exact Subfield.mem_map.mpr ⟨r,hr,rfl⟩

/-- The hypercomplex point given by the actual real first drawings at the indices. -/
def firstPt (p : Z → Drawing ℝ v h) (a : Node v h) : Plane (Point w ℂ) :=
  (germ w (fun z => (castPt (p z a)).1), germ w (fun z => (castPt (p z a)).2))

/-- Simultaneous realization of the two drawings on a single ordinary index. Only
finite polynomial tests, coordinate equalities and their negations are transferred.
The first drawing returned is literally `p z`, *not* a separate specialization. -/
theorem specialize {L : Type*} [Field L] [Algebra L (Point w ℂ)] (g : Point w ℂ ≃ₐ[L] Point w ℂ)
    (s : Slots v h) (p : Z → Drawing ℝ v h) (physical : ∀ᶠ z in w, Genuine s (p z))
    (pin : ∀ e, g • firstPt w p (.inl (s e 0)) = firstPt w p (.inl (s e 0)))
    (move : ∀ e, g • firstPt w p (.inl (s e 1)) ≠ firstPt w p (.inl (s e 1)))
    (extra : Finset (Test v h)) : ∃ z y, PinnedRedraw s extra (p z) y := by
  let x (k : Var v h) (z : Z) := scalars (castPt ∘ p z) k
  obtain ⟨b,hb⟩ := UltraSpread.eventual_redraw w x (guards v h ∪ extra) g
  obtain ⟨z,hp,hm,hf⟩ := (physical.and hb).exists
  let y : Drawing ℂ v h := fun a => (b (a,false) z, b (a,true) z)
  have ys : scalars y = (fun k => b k z) := by
    funext ⟨a,k⟩; cases k <;> rfl
  have mt : UltraSpread.Matches (guards v h ∪ extra) (scalars (castPt ∘ p z)) (scalars y) := ys ▸ hm
  have eqv (a : Node v h) : y a = castPt (p z a) ↔ g • firstPt w p a = firstPt w p a := by
    simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,AlgEquiv.smul_def]
    exact (hf (a,false)).and (hf (a,true))
  exact ⟨z,y,hp,genuine_of_matches (genuine_cast hp) (fun t ht => mt t (mem_union_left _ ht)),mt,
    fun e => (eqv _).mpr (pin e),fun e => (eqv _).not.mpr (move e)⟩

end Specialize

section Spread
variable {Z : Type*} (w : Ultrafilter Z)

private def name {X : Type*} (S : Finset X) (i : Fin S.card) := (S.equivFin.symm i).val
private lemma name_mem {X : Type*} (S : Finset X) (i : Fin S.card) : name S i ∈ S :=
  (S.equivFin.symm i).property
private lemma name_inj {X : Type*} (S : Finset X) : Function.Injective (name S) :=
  Subtype.val_injective.comp S.equivFin.symm.injective
private lemma name_index {X : Type*} (S : Finset X) (a : ↥S) : name S (S.equivFin a) = a.val := by
  simp only [name,Equiv.symm_apply_apply]

private lemma orient {X : Type*} {C : X → Prop} {a : Fin 3 → X} (hm : FieldSpread.Mixed C a) :
    ∃ π : Equiv.Perm (Fin 3), C (a (π 0)) ∧ ¬C (a (π 1)) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hm
  let T := Equiv.swap (0 : Fin 3) i
  have h0 : T 0 = i := Equiv.swap_apply_left ..
  have hn : T.symm j ≠ 0 := by
    intro hh; have he := congrArg T hh; rw [T.apply_symm_apply,h0] at he; exact hj (he ▸ hi)
  refine ⟨(Equiv.swap 1 (T.symm j)).trans T, ?_, ?_⟩
  · change C (a (T (Equiv.swap 1 (T.symm j) 0)))
    rwa [Equiv.swap_apply_of_ne_of_ne (by decide) hn.symm, h0]
  · change ¬ C (a (T (Equiv.swap 1 (T.symm j) 1)))
    rwa [Equiv.swap_apply_left, T.apply_symm_apply]

/-- Ordinary relabeling of the finitely many fixed/moved marks, *after* choosing
an automorphism. Permute slots separately at each mark; all three original bars
are retained. This uses no union bound over orientations. -/
private theorem moved_cost {L : Type*} [Field L] [Algebra L (Point w ℂ)]
    (g : Point w ℂ ≃ₐ[L] Point w ℂ) (s : Slots v h) (p : Z → Drawing ℝ v h)
    (physical : ∀ᶠ z in w, Genuine s (p z)) {η : ℝ} {n : ℕ} (cost : MixedCost η n) (hcap : v ≤ n) :
    (univ.filter fun e => FieldSpread.Mixed (fun a => g • a = a)
      (fun j => firstPt w p (.inl (s e j)))).card ≤ ⌊η*(n:ℝ)^2⌋₊ := by
  let M := univ.filter fun e => FieldSpread.Mixed (fun a => g • a = a) (fun j => firstPt w p (.inl (s e j)))
  have hm (k : Fin M.card) := (mem_filter.mp (name_mem M k)).2
  choose π hpin hmove using fun k => orient (hm k)
  let s' : Slots v M.card := fun k j => s (name M k) (π k j)
  let p' : Z → Drawing ℝ v M.card := fun z => Sum.elim (fun a => p z (.inl a)) (fun k => p z (.inr (name M k)))
  have valid : ∀ᶠ z in w, Genuine s' (p' z) := physical.mono fun z hz =>
    ⟨hz.sites, hz.centers.comp (name_inj M), fun k => (hz.distinct _).comp (π k).injective,
     fun k j => hz.bars (name M k) (π k j)⟩
  obtain ⟨T,hT⟩ := cost v M.card s' hcap
  obtain ⟨z,y,hy⟩ := specialize w g s' p' valid hpin hmove T
  exact Nat.le_floor (hT (p' z) y hy)

private lemma in_range {K : Type*} [Field K] (L : Subfield K) (a : K) :
    a ∈ Set.range (algebraMap L K) ↔ a ∈ L :=
  ⟨fun ⟨r,hr⟩ => hr ▸ r.property,fun ha => ⟨⟨a,ha⟩,rfl⟩⟩

/-- Spread for a genuine finite real template. Only the ordinary `cost` estimate
is used. The integral loss is the factor two in `FieldSpread.card_mixed_over_le`. -/
theorem mixedCost_field (L : Subfield (Point w ℂ)) (s : Slots v h) (p : Z → Drawing ℝ v h)
    (physical : ∀ᶠ z in w, Genuine s (p z)) {η : ℝ} {n : ℕ} (cost : MixedCost η n) (hcap : v ≤ n) :
    (univ.filter fun e => FieldSpread.Mixed (fun i : Fin v =>
      (firstPt w p (.inl i)).1 ∈ L ∧ (firstPt w p (.inl i)).2 ∈ L) (s e)).card ≤ 2 * ⌊η*(n:ℝ)^2⌋₊ := by
  let := UltraSpread.germ_charZero (K := ℂ) w
  let := UltraSpread.germ_isAlgClosed (K := ℂ) w
  have hb := FieldSpread.card_mixed_over_le (F := L) univ
    (fun e j => firstPt w p (.inl (s e j))) _ (fun g => moved_cost w g s p physical cost hcap)
  refine (card_le_card ?_).trans hb
  intro e he; apply mem_filter.mpr; simpa only [FieldSpread.Mixed,in_range] using mem_filter.mp he

end Spread

section Charts
open ChooseRoot RootPrep LiftCapture FixedCapture ExpandTile
variable {ι E V : Type*} {N : ι → ℕ} {C : ℕ} {K δ c : ℝ} {u : Ultrafilter ι}
  {D : (i : ι) → Chart E V (N i) C K} {time : ι → V → E → ℕ} {p : Constants C K δ c}
  (F : PrepFamily u D time p) (A : Original u D) (w : Ultrafilter F.Index)

/-- Use actual original physical coordinates at the chosen index (never grid
coordinates). In particular neither the first site nor the first center is obtained
by specializing an unrelated field embedding. -/
private def realSlice (S : Finset (Point w V)) (H : Finset (Point w E)) (z : F.Index) : Drawing ℝ S.card H.card :=
  Sum.elim (fun i => A.pos z.1 (rep w (name S i) z)) (fun i => A.center z.1 (rep w (name H i) z))

private lemma slice_site (S : Finset (Point w V)) (H : Finset (Point w E)) (i : Fin S.card) :
    firstPt w (realSlice F A w S H) (.inl i) =
      (complexify w (readPt F w A.pos (name S i)).1, complexify w (readPt F w A.pos (name S i)).2) := by
  conv_rhs => rw [← germ_rep w (name S i)]
  rfl

private lemma tested_rep {Z X : Type*} (W : Ultrafilter Z) (t : Z → X → Prop) {a : Point W X}
    (ht : test W t a) : ∀ᶠ z in W, t z (rep W a z) :=
  (test_germ W t _).mp (by rwa [germ_rep])

/-- On one common filter-large set: the representative names are injective,
the marks are genuine, the participants are sites, and the chosen slots are
the actual named slots of those marks. No injectivity away from these finite
sets is used. -/
private theorem eventually_slice (proj : Tendsto (Sigma.fst : F.Index → ι) w u)
    (S : Finset (Point w V)) (H : Finset (Point w E)) (s : Slots S.card H.card)
    (sites : ∀ v ∈ S, TrueSite F w v) (marks : ∀ e ∈ H, TrueMark F w e)
    (hs : ∀ e j, name S (s e j) = label F A w (name H e) j) :
    ∀ᶠ z in w, Genuine s (realSlice F A w S H z) := by
  have hv : ∀ᶠ z in w, ∀ i, rep w (name S i) z ∈ (D z.1).sites :=
    eventually_all.mpr fun i => tested_rep w _ (sites _ (name_mem S i))
  have he : ∀ᶠ z in w, ∀ i, rep w (name H i) z ∈ (D z.1).H :=
    eventually_all.mpr fun i => tested_rep w _ (marks _ (name_mem H i))
  have ht : ∀ᶠ z in w, ∀ e j, rep w (name S (s e j)) z = A.slot z.1 (rep w (name H e) z) j := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun j => (germ_eq_iff w).mp ?_
    rw [germ_rep,hs]; conv_lhs => rw [← germ_rep w (name H e)]
    rfl
  filter_upwards [proj.eventually A.physical,hv,he,ht,eventually_injOn_rep w S,eventually_injOn_rep w H]
    with z hp hV hE hslot iV iE
  refine ⟨fun i k hh => name_inj S (iV (name_mem S i) (name_mem S k) (hp.site_inj (hV _) (hV _) hh)),
    fun i k hh => name_inj H (iE (name_mem H i) (name_mem H k) (hp.center_inj (hE _) (hE _) hh)),?_,?_⟩
  · intro e j k hh; apply hp.slots_inj _ (hE e); rw [← hslot e j,← hslot e k,hh]
  · intro e j; change sqDist (A.pos z.1 (rep w (name S (s e j)) z)) _ = 1
    rw [hslot]; exact hp.unit _ (hE e) j

/-- The integral cost on one external finite sketch. `H` need not be an internal
set of marks or an entire patch. Only its actual participants count against `n`. -/
theorem chart_mixed_le (proj : Tendsto (Sigma.fst : F.Index → ι) w u)
    (B : IntermediateField ℚ (Point w ℝ)) (H : Finset (Point w E)) {η : ℝ} {n : ℕ}
    (cost : MixedCost η n) (marks : ∀ e ∈ H, TrueMark F w e)
    (hcap : (H.biUnion (GermPatches.fiber w (sup F))).card ≤ n) :
    (mixed H (GermPatches.fiber w (sup F)) (Over F A.pos w B)).card ≤ 2 * ⌊η*(n:ℝ)^2⌋₊ := by
  let S := H.biUnion (GermPatches.fiber w (sup F))
  have fiber (e : Point w E) (he : e ∈ H) (v : Point w V) :=
    mem_fiber_iff F A w proj (marks e he) (v := v)
  have sites : ∀ x ∈ S, TrueSite F w x := by
    intro x hx; obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,rfl⟩ := (fiber e he x).mp hx; exact label_true F A w proj (marks e he) j
  have used (e : Fin H.card) (j : Fin 3) : label F A w (name H e) j ∈ S :=
    mem_biUnion.mpr ⟨_,name_mem H e,(fiber _ (name_mem H e) _).mpr ⟨j,rfl⟩⟩
  let s : Slots S.card H.card := fun e j => S.equivFin ⟨_,used e j⟩
  have hs (e j) : name S (s e j) = label F A w (name H e) j := name_index S _
  let X := realSlice F A w S H
  let L := imageField w B
  let cl (i : Fin S.card) := (firstPt w X (.inl i)).1 ∈ L ∧ (firstPt w X (.inl i)).2 ∈ L
  have read (e j) : cl (s e j) ↔ Over F A.pos w B (label F A w (name H e) j) := by
    dsimp only [cl,X,L]; rw [slice_site, hs]; exact (mem_imageField ..).and (mem_imageField ..)
  let rows := univ.filter fun e => FieldSpread.Mixed cl (s e)
  have hb : rows.card ≤ 2 * ⌊η*(n:ℝ)^2⌋₊ := mixedCost_field w L s X
    (eventually_slice F A w proj S H s sites marks hs) cost hcap
  refine (le_trans (card_le_card (t := rows.image (name H)) ?_) card_image_le).trans hb
  intro e he
  obtain ⟨heH,⟨v,hv,hc⟩,t,ht,hn⟩ := mem_mixed.mp he
  let i := H.equivFin ⟨e,heH⟩
  have hi : name H i = e := name_index H _
  obtain ⟨j,hj⟩ := (fiber e heH v).mp hv
  obtain ⟨k,hk⟩ := (fiber e heH t).mp ht
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,⟨j,(read i j).mpr (by rwa [hi,hj])⟩,
    k,(read i k).not.mpr (by rwa [hi,hk])⟩,hi⟩

/-- The actual uniform KEK law: the threshold is chosen before the projecting
ultrafilter, the subfield, the finite marks and even the capacity. No growth
assumption on the actual number of sites of the finite pattern is needed. -/
theorem sparseCharts_of_redraw (bound : PinnedRedrawBound) : SparseCharts F A.pos := by
  intro ε hε
  obtain ⟨m,hm⟩ := bound (ε/2) (half_pos hε)
  refine ⟨m,fun W hW B H n hmn hH hn => ?_⟩
  have proj : Tendsto (Sigma.fst : F.Index → ι) W u :=
    (show Filter.map Sigma.fst (W : Filter F.Index) = (u : Filter ι) from congrArg Ultrafilter.toFilter hW).le
  have hb := chart_mixed_le F A W proj B H (hm n hmn) hH hn
  have hh : (⌊ε/2*(n:ℝ)^2⌋₊ : ℝ) ≤ ε/2*(n:ℝ)^2 := Nat.floor_le (by positivity)
  calc
    _ ≤ ((2 * ⌊ε/2*(n:ℝ)^2⌋₊ : ℕ) : ℝ) := by exact_mod_cast hb
    _ ≤ ε*(n:ℝ)^2 := by push_cast; linarith

/-- Unbundled adapter: the named positions, centers, slots and the usual physical
slice facts are the only diagram data. Eventual validity on `u` is enough. -/
theorem sparseCharts_of_slice (pos : ι → FixedCapture.Coord V) (q : ι → FixedCapture.Coord E)
    (slots : ι → E → Fin 3 → V) (physical : ∀ᶠ i in u, Slice (D i) (pos i) (q i) (slots i))
    (bound : PinnedRedrawBound) : SparseCharts F pos :=
  sparseCharts_of_redraw F ⟨pos,q,slots,physical⟩ bound

end Charts

section Cartesian
open ChooseRoot RootPrep FixedCapture
variable {ι : Type*} {N : ι → ℕ} {C : ℕ} {K δ c : ℝ} {u : Ultrafilter ι}
  {charts : (i : ι) → Chart (Plane ℝ) (Plane ℝ) (N i) C K}
  {time : ι → Plane ℝ → Plane ℝ → ℕ} {p : Constants C K δ c}

/-- Direct physical adapter for the prepared Cartesian charts. Neither injectivity
of grid locations nor an exclusion of diameters is a redraw premise. -/
theorem cartesian_sparseCharts (F : PrepFamily u charts time p)
    (slots : ι → Plane ℝ → Fin 3 → Plane ℝ)
    (support : ∀ i e, e ∈ (charts i).H → (charts i).supp e = univ.image (slots i e))
    (distinct : ∀ i e, e ∈ (charts i).H → Function.Injective (slots i e))
    (unit : ∀ i e, e ∈ (charts i).H → ∀ j, sqDist (slots i e j) e = 1)
    (bound : PinnedRedrawBound) : SparseCharts F (fun _ => id) :=
  sparseCharts_of_redraw F (cartesian (u := u) (charts := charts) slots support distinct unit) bound

end Cartesian
end Erdos104.MixedFromRedraw

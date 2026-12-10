import Submission.PrimaryGeo12

/-! Honest finite drawings and global incidence properties of the actual
stationary ordinal primary field. The cap is on *all* collinear sets in this
field, not merely on the positively marked lines. -/
namespace Erdos101.PrimaryGeo12
open Board12 ShearedWeb12 EuclideanGeometry RankRows12

/-- Affine three-point determinant; handles vertical lines without choosing
any distinguished affine slope of the line. -/
def orient {R : Type*} [CommRing R] (p q z : R × R) : R :=
  (q.1-p.1)*(z.2-p.2)-(q.2-p.2)*(z.1-p.1)

lemma orient_zero_iff {F : Type*} [Field F] {p q z : F×F} (h : p≠q) :
    orient p q z=0 ↔ z∈line[F,p,q] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · intro hz
    unfold orient at hz
    by_cases hx : q.1=p.1
    · have hy : q.2-p.2 ≠ 0 := sub_ne_zero.mpr fun h2 => h (Prod.ext hx.symm h2.symm)
      have hz1 : z.1=p.1 := by
        rw [hx,sub_self,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at hz
        exact sub_eq_zero.mp (hz.resolve_left hy)
      refine ⟨(z.2-p.2)/(q.2-p.2),?_⟩
      rw [AffineMap.lineMap_apply_module]
      apply Prod.ext
      · change (1-_)*p.1+_*q.1=z.1; rw [hx,hz1]; ring
      · change (1-_)*p.2+_*q.2=z.2; field_simp [hy]; ring
    · have hy : q.1-p.1≠0 := sub_ne_zero.mpr hx
      refine ⟨(z.1-p.1)/(q.1-p.1),?_⟩
      rw [AffineMap.lineMap_apply_module]
      apply Prod.ext
      · change (1-_)*p.1+_*q.1=z.1; field_simp [hy]; ring
      · change (1-_)*p.2+_*q.2=z.2; field_simp [hy]; linear_combination -hz
  · rintro ⟨s,rfl⟩
    rw [AffineMap.lineMap_apply_module]; unfold orient; dsimp; ring

/-- A single real planar web carries the complete affine signed order type
on four labels per observed node. Equality of points across *different*
nodes is explicitly allowed, but the nodes themselves are distinct. -/
structure Drawing {E F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (p : E × Fin 4 → F×F) where
  W : Web
  event : E ↪ ↥W.M
  equal : ∀ a b j, coord (p a) j=coord (p b) j ↔
    coord (W.label a.2 (event a.1)) j=coord (W.label b.2 (event b.1)) j
  less : ∀ a b j, coord (p a) j<coord (p b) j ↔
    coord (W.label a.2 (event a.1)) j<coord (W.label b.2 (event b.1)) j
  zero : ∀ a b c, orient (p a) (p b) (p c)=0 ↔
    orient (W.label a.2 (event a.1)) (W.label b.2 (event b.1)) (W.label c.2 (event c.1))=0
  neg : ∀ a b c, orient (p a) (p b) (p c)<0 ↔
    orient (W.label a.2 (event a.1)) (W.label b.2 (event b.1)) (W.label c.2 (event c.1))<0

abbrev point {E K F : Type*} (ax : Fin 4 → Fin 2 → K) (v : Rank×K → F)
    (n : E → Rank) (a : E × Fin 4) := valuation ax v (n a.1) a.2

private noncomputable def xy {E K : Type*} (ax : Fin 4 → Fin 2 → K) (n : E → Rank) (a : E × Fin 4)
    (j : Fin 2) : Poly K := MvPolynomial.X (n a.1,ax a.2 j)
private noncomputable def dif {E K : Type*} (ax : Fin 4 → Fin 2 → K) (n : E → Rank)
    (ab : (E × Fin 4) × (E × Fin 4) × Fin 2) := xy ax n ab.1 ab.2.2 - xy ax n ab.2.1 ab.2.2
private noncomputable def det {E K : Type*} (ax : Fin 4 → Fin 2 → K) (n : E → Rank)
    (t : (E × Fin 4) × (E × Fin 4) × (E × Fin 4)) :=
  let P a := (xy ax n a 0,xy ax n a 1)
  orient (P t.1) (P t.2.1) (P t.2.2)
private lemma delta {E K J : Type*} [Field J] [CharZero J] (ax : Fin 4 → Fin 2 → K) (n : E → Rank)
    (w : Rank×K → J) (a b : E × Fin 4) (j : Fin 2) :
    MvPolynomial.aeval w (dif ax n (a,b,j)) = coord (point ax w n a) j - coord (point ax w n b) j := by
  fin_cases j <;> simp [dif,xy,coord,point,valuation]
private lemma tau {E K J : Type*} [Field J] [CharZero J] (ax : Fin 4 → Fin 2 → K) (n : E → Rank)
    (w : Rank×K → J) (a b c : E × Fin 4) :
    MvPolynomial.aeval w (det ax n (a,b,c)) = orient (point ax w n a) (point ax w n b) (point ax w n c) := by
  simp [det,orient,point,xy,valuation]

/-- Finite trace of an `Admits` model as a true real cap-and-mark drawing,
including every pair-coordinate identity and signed determinant simultaneously. -/
theorem Admits.drawing {E K F : Type*} [Finite E] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {ax : Fin 4 → Fin 2 → K} {v : Rank×K → F} {H : Set Rank} (Z : Admits H ax v)
    (n : E ↪ Rank) (h : ∀ e, n e ∈ H) : Nonempty (Drawing (point ax v n)) := by
  classical
  let _ := Fintype.ofFinite E
  let U := Finset.univ.image n
  let inj : E ↪ ↥U := ⟨fun e => ⟨n e,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩⟩,
    fun a b hb => n.injective (congrArg Subtype.val hb)⟩
  let T := Finset.univ.image (dif ax n) ∪ Finset.univ.image (det ax n)
  have hd a b k : dif ax n (a,b,k) ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have ht a b c : det ax n (a,b,c) ∈ T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨M⟩ := Z U T (by intro x hx; rcases Finset.mem_image.mp hx with ⟨e,_,rfl⟩; exact h e)
  let e := inj.trans M.node
  have site (a : E × Fin 4) : point ax M.u n a = M.W.label a.2 (e a.1) := M.site (inj a.1) a.2
  refine ⟨⟨M.W,e,?_,?_,?_,?_⟩⟩
  · intro a b j
    simpa only [delta,site,sub_eq_zero] using M.eqv _ (hd a b j)
  · intro a b j
    simpa only [delta,site,sub_neg] using M.neg _ (hd a b j)
  · intro a b c
    simpa only [tau,site] using M.eqv _ (ht a b c)
  · intro a b c
    simpa only [tau,site] using M.neg _ (ht a b c)

private theorem on_exact (W : Web) (e f : W.M) (i : Fin 4) : On e (W.label i f) ↔ W.label i f=W.label i e := by
  constructor
  · intro h
    have hmem : W.label i f∈W.S.filter (On e) := Finset.mem_filter.mpr ⟨W.sub _ (W.label_mem i f),h⟩
    rw [W.chosen_all] at hmem
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hmem
    have hi : i=j := by
      rcases lt_trichotomy i j with a|a|a
      · exact False.elim ((W.ordered f e a).ne (congrArg Prod.fst hj.symm))
      · exact a
      · exact False.elim ((W.ordered e f a).ne (congrArg Prod.fst hj))
    simpa only [hi] using hj.symm
  · intro h; rw [h]; exact W.label_on i e

private theorem on_line (W : Web) (e : W.M) (z : P) : On e z ↔ z∈line[ℝ,W.label 0 e,W.label 1 e] := by
  let p := W.label 0 e; let q := W.label 1 e
  have h : p.1<q.1 := W.ordered e e (by decide)
  have he : (e : P) = through p q := Web.unique_line h (W.label_on 0 e) (W.label_on 1 e)
    ((on_iff h.ne p).mpr (left_mem_affineSpan_pair ..)) ((on_iff h.ne q).mpr (right_mem_affineSpan_pair ..))
  exact (congrArg (fun t => On t z) he).to_iff.trans (on_iff h.ne z)

private lemma collinear_of_span {F : Type*} [Field F] (a b : F×F) (s : Set (F×F))
    (h : ∀ z∈s,z∈line[F,a,b]) : Collinear F s := by
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨a,b-a,?_⟩
  intro z hz; obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h z hz)
  refine ⟨t,?_⟩; rw [AffineMap.lineMap_apply_module,sub_smul,one_smul,smul_sub,vadd_eq_add]; abel

namespace Drawing
variable {E F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {p : E×Fin 4 → F×F}
    (D : Drawing p)
include D

noncomputable abbrev real (a : E×Fin 4) := D.W.label a.2 (D.event a.1)

theorem point_eq (a b : E×Fin 4) : p a=p b ↔ D.real a=D.real b := by
  constructor
  · intro h; exact Prod.ext ((D.equal a b 0).mp (congrArg Prod.fst h)) ((D.equal a b 1).mp (congrArg Prod.snd h))
  · intro h; exact Prod.ext ((D.equal a b 0).mpr (congrArg Prod.fst h)) ((D.equal a b 1).mpr (congrArg Prod.snd h))

theorem ordered (a b : E) {i j : Fin 4} (h : i<j) : (p (a,i)).1<(p (b,j)).1 :=
  (D.less (a,i) (b,j) 0).mpr (D.W.ordered _ _ h)

theorem trace (e f : E) (i : Fin 4) : p (f,i)∈line[F,p (e,0),p (e,1)] ↔ p (f,i)=p (e,i) := by
  have hh : p (e,0)≠p (e,1) := fun h => (D.ordered e e (i:=0) (j:=1) (by decide)).ne (congrArg Prod.fst h)
  have hr : D.real (e,0)≠D.real (e,1) := fun h => hh ((D.point_eq _ _).mpr h)
  exact (orient_zero_iff hh).symm.trans <| (D.zero (e,0) (e,1) (f,i)).trans <| (orient_zero_iff hr).trans <|
    (on_line _ _ _).symm.trans <| (on_exact _ _ _ _).trans (D.point_eq (f,i) (e,i)).symm

theorem pair (e f : E) {i j : Fin 4} (h : i≠j) (hi : p (e,i)=p (f,i)) (hj : p (e,j)=p (f,j)) : e=f :=
  D.event.injective (D.W.label_pair i j h _ _ ((D.point_eq _ _).mp hi) ((D.point_eq _ _).mp hj))

/-- Every finite set of distinct sampled labels which is collinear in the
primary field has at most four elements, including on vertical or unmarked
lines. The proof uses one drawing and three-point determinants throughout. -/
theorem card_of_collinear {J : Type*} [Fintype J] (a : J → E×Fin 4) (hi : Function.Injective (p ∘ a))
    (hc : Collinear F (Set.range (p ∘ a))) : Fintype.card J≤4 := by
  classical
  by_cases hj : 1<Fintype.card J
  · let _ : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hj
    obtain ⟨x,y,hxy⟩ := exists_pair_ne J
    let u := D.real ∘ a
    let S := Finset.univ.image u
    have hu : Function.Injective u := fun k l h => hi ((D.point_eq _ _).mpr h)
    have hreal (z : J) : u z∈line[ℝ,u x,u y] := by
      have h1 := hc.mem_affineSpan_of_mem_of_ne (Set.mem_range_self x) (Set.mem_range_self y)
        (Set.mem_range_self z) (hi.ne hxy)
      exact (orient_zero_iff (hu.ne hxy)).mp ((D.zero _ _ _).mp ((orient_zero_iff (hi.ne hxy)).mpr h1))
    have sub : S⊆D.W.S := by
      intro b hb; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hb
      exact D.W.sub _ (D.W.label_mem _ _)
    have col : Collinear ℝ (S : Set P) := collinear_of_span (u x) (u y) _ (by
      intro b hb; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hb; exact hreal z)
    simpa only [S,Finset.card_image_of_injective _ hu,Finset.card_univ] using D.W.cap S sub col
  · omega
end Drawing

/-- No underlying model of labels across samples is needed: every finite
set of actual lattice event identities can be copied, with a single common
injection and true signed order type, to an original planar source. -/
def FinitelyDrawn {E F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (p : E×Fin 4 → F×F) : Prop :=
  ∀ S : Finset E, Nonempty (Drawing (fun a : ↥S×Fin 4 => p (a.1.val,a.2)))

theorem Admits.pattern {K F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {ax : Fin 4 → Fin 2 → K} {v : Rank×K → F} {H : Set Rank} (Z : Admits H ax v) :
    FinitelyDrawn (point ax v (Subtype.val : H → Rank)) := by
  intro S
  exact Z.drawing ((Function.Embedding.subtype (·∈S)).trans (Function.Embedding.subtype (·∈H)))
    (fun e => e.val.2)

namespace FinitelyDrawn
variable {E F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {p : E×Fin 4 → F×F}
    (Z : FinitelyDrawn p)

include Z

theorem ordered (a b : E) {i j : Fin 4} (h : i<j) : (p (a,i)).1 < (p (b,j)).1 := by
  classical
  let S : Finset E := {a,b}
  obtain ⟨D⟩ := Z S
  exact D.ordered ⟨a,by simp [S]⟩ ⟨b,by simp [S]⟩ h

theorem trace (e f : E) (i : Fin 4) : p (f,i) ∈ line[F,p (e,0),p (e,1)] ↔ p (f,i)=p (e,i) := by
  classical
  let S : Finset E := {e,f}
  obtain ⟨D⟩ := Z S
  exact D.trace ⟨e,by simp [S]⟩ ⟨f,by simp [S]⟩ i

theorem pair {e f : E} {i j : Fin 4} (h : i≠j) (hi : p (e,i)=p (f,i)) (hj : p (e,j)=p (f,j)) : e=f := by
  classical
  let S : Finset E := {e,f}
  obtain ⟨D⟩ := Z S
  exact congrArg Subtype.val (D.pair ⟨e,by simp [S]⟩ ⟨f,by simp [S]⟩ h hi hj)

theorem line_injective : Function.Injective (fun e : E => line[F,p (e,0),p (e,1)]) := by
  intro e f eq
  change line[F,p (e,0),p (e,1)] = line[F,p (f,0),p (f,1)] at eq
  apply Z.pair (i:=0) (j:=1) (by decide)
  · exact (Z.trace f e 0).mp (eq ▸ left_mem_affineSpan_pair ..)
  · exact (Z.trace f e 1).mp (eq ▸ right_mem_affineSpan_pair ..)

theorem cap (Q : Finset (F×F)) (hs : (Q : Set (F×F)) ⊆ Set.range p)
    (hc : Collinear F (Q : Set (F×F))) : Q.card ≤ 4 := by
  classical
  have hr (q : Q) : ∃ a, p a=q.val := hs q.2
  choose a ha using hr
  let S := Finset.univ.image (fun q : Q => (a q).1)
  let f (q : Q) : ↥S×Fin 4 := (⟨(a q).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,(a q).2)
  obtain ⟨D⟩ := Z S
  let eval (a : ↥S×Fin 4) := p (a.1.val,a.2)
  have eq : eval ∘ f = Subtype.val := funext fun q => by simpa [eval,f] using ha q
  have col : Collinear F (Set.range (eval ∘ f)) := by simpa [eq] using hc
  simpa using D.card_of_collinear f (eq ▸ Subtype.val_injective) col

theorem exact_trace (e : E) : (↑(line[F,p (e,0),p (e,1)]) : Set (F×F)) ∩ Set.range p =
    Set.range (fun i => p (e,i)) := by
  ext z; constructor
  · rintro ⟨h,⟨⟨f,i⟩,rfl⟩⟩; exact ⟨i,((Z.trace e f i).mp h).symm⟩
  · rintro ⟨i,rfl⟩; exact ⟨(Z.trace e e i).mpr rfl,⟨(e,i),rfl⟩⟩

theorem ncard_exact (e : E) : ((↑(line[F,p (e,0),p (e,1)]) : Set (F×F)) ∩ Set.range p).ncard=4 := by
  rw [Z.exact_trace, Set.ncard_range_of_injective]
  · simp
  · intro i j h; apply le_antisymm
    · exact le_of_not_gt fun a => (Z.ordered e e a).ne (congrArg Prod.fst h.symm)
    · exact le_of_not_gt fun a => (Z.ordered e e a).ne (congrArg Prod.fst h)

theorem nonfive (s : Set (F×F)) (hs : s⊆Set.range p) (hfin : s.Finite) (hc : s.ncard=5) : ¬ Collinear F s := by
  intro h; have sub : (↑hfin.toFinset : Set (F×F))⊆Set.range p := by simpa using hs
  have := Z.cap hfin.toFinset sub (by simpa using h)
  rw [←Set.ncard_coe_finset,Set.Finite.coe_toFinset,hc] at this; omega

end FinitelyDrawn

/-- Translate the `f382` zero/nonnegative correspondence to `Agrees` at
the absolute root. No total-field identification or Archimedean embedding
of the ordered primary field is needed. -/
theorem agrees_of_nonneg {K F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c : Poly K→Fin 3) (v : Rank×K → F)
    (hp : ∀ p, (MvPolynomial.aeval v p=0 ↔ c p=0) ∧ (0≤MvPolynomial.aeval v p ↔ c p≠1)) : Agrees c v := by
  refine ⟨fun p => (hp p).1.symm,fun p => ?_⟩
  simpa only [not_not,not_le] using (not_congr (hp p).2).symm

section Rows
variable {A D K F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (ax : Fin 4 → Fin 2 → K) (go back : Fin 4 → D) (ω : World A D K)
    (v : Rank×K → F) (sv : Agrees (sig ω) v)

include sv

/-- Read the literal raw site equality from the same two polynomial tests
that generated the row code. This identifies the possibly moving field's
coordinates with the orbit equivalence in the decoded integer grid. -/
theorem same_raw (x y : Rank) (i : Fin 4) : Codes.hit (rowCode ax go back ω) 0 i x y ↔
    valuation ax v x i = valuation ax v y i := by
  have h (j : Fin 2) : sig ω (Board12.diff (ax i j) x y)=0 ↔ v (x,ax i j)=v (y,ax i j) := by
    rw [sv.zero]; simp [Board12.diff,sub_eq_zero]
  change decide (sig ω (Board12.diff (ax i 0) x y)=0 ∧ sig ω (Board12.diff (ax i 1) x y)=0)=true ↔ _
  simp [h,valuation,Prod.ext_iff]

variable {t : Fin 4 → Rank → ℤ} {Y J : Type*} [Nonempty Y]
    (legal : Codes.Legal t (rowCode ax go back ω) Y J) (covered : Codes.Covered (rowCode ax go back ω))

/-- Post-limit identification of **the actual quotient row ID**, not an
arbitrary completion of the labels or only raw scalar equality on links. -/
theorem row_point (i : Fin 4) (x y : {x // Codes.hot (rowCode ax go back ω) x}) :
    (Codes.coherent_decode legal covered).row i x=(Codes.coherent_decode legal covered).row i y ↔
      valuation ax v x i=valuation ax v y i :=
  ((Codes.coherent_decode legal covered).row_eq_iff i x y).trans (same_raw ax go back ω v sv x y i)

/-- Canonical realization of every entire decoded slot in its actual signed
coordinate field, without choosing a root along any row orbit. -/
noncomputable def row_embedding (i : Fin 4) : (Codes.coherent_decode legal covered).Row i ↪ F×F := by
  let H := Codes.coherent_decode legal covered
  let g (x : {x // Codes.hot (rowCode ax go back ω) x}) := valuation ax v x i
  have hw (x y) (hr : (H.relSetoid i).r x y) : g x=g y := (same_raw ax go back ω v sv x y i).mp hr
  refine ⟨Quotient.lift (s:=H.relSetoid i) g hw,?_⟩
  intro a b; induction a,b using Quotient.inductionOn₂ with
  | h x y => exact fun eq => (row_point ax go back ω v sv legal covered i x y).mpr eq

@[simp] theorem row_embedding_value (i : Fin 4) (x : {x // Codes.hot (rowCode ax go back ω) x}) :
    row_embedding ax go back ω v sv legal covered i ((Codes.coherent_decode legal covered).row i x)=valuation ax v x i := rfl
end Rows

end Erdos101.PrimaryGeo12

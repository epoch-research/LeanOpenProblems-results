import Submission.FFDivSpeed104
import Submission.BlockedEnd26

/-! # Exclusion of bounded-degree rectangular families of moving marked unit circles

The field of trajectories may be non-algebraically closed. All coordinates below are
split plane coordinates in an algebraic function field `F/k`, not at a snapshot.
Distinct marked circles are indexed by their actual centers. A rectangular family
with countably or arbitrarily infinitely many fixed primary rows cannot have a fixed
positive incidence density per row in growing bounded-height partner windows.
-/
namespace Erdos104.CurveRect26
open Filter Finset
open Erdos104.FixedPalette26 Erdos104.ColGeneric25 Erdos104.RectCircle25
open TauCeti Erdos104.DivSpeed.Concrete
noncomputable section

variable {F k : Type*} [Field F] [Field k] [Algebra k F]

/- A purely split-geometric proof. No ordered or normed field is needed. -/
theorem fst_inj_of_hits {q x y : F×F} (hx : x ∈ splitUnit q) (hy : y ∈ splitUnit q)
    (h : x.1 = y.1) : x = y := by
  change (x.1 - q.1)*(x.2-q.2)=1 at hx
  change (y.1 - q.1)*(y.2-q.2)=1 at hy
  have h0 : y.1-q.1 ≠ 0 := by intro e; simp [e] at hy
  rw [h] at hx
  exact Prod.ext h (sub_left_inj.mp (mul_left_cancel₀ h0 (hx.trans hy.symm)))

private theorem quad_root {q s x : F × F} (hq : x ∈ splitUnit q) (hs : x ∈ splitUnit s) :
    (s.2-q.2)*(x.1-q.1)^2-(s.1-q.1)*(s.2-q.2)*(x.1-q.1)+(s.1-q.1) = 0 := by
  change (_-_)*(_-_)=1 at hq hs
  linear_combination (x.1 - s.1)*hq - (x.1 - q.1)*hs

private theorem root_diff {A B x y : F} (hx : B*x^2-A*B*x+A=0)
    (hy : B*y^2-A*B*y+A=0) (hne : x ≠ y) : B*(x+y-A)=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hx - hy

/-- Three distinct points on a split unit circle determine its center uniquely. -/
theorem threeUnique : ThreeUnique (@splitUnit F _) := by
  intro q s a b c h ha hb hc
  have ra := quad_root h.hits.1 ha
  have rb := quad_root h.hits.2.1 hb
  have rc := quad_root h.hits.2.2 hc
  have ab : a.1-q.1 ≠ b.1-q.1 := fun e ↦ h.ab (fst_inj_of_hits h.hits.1 h.hits.2.1 (sub_left_inj.mp e))
  have ac : a.1-q.1 ≠ c.1-q.1 := fun e ↦ h.ac (fst_inj_of_hits h.hits.1 h.hits.2.2 (sub_left_inj.mp e))
  have hB : s.2-q.2=0 := by
    by_contra hn
    have u := (mul_eq_zero.mp (root_diff ra rb ab)).resolve_left hn
    have v := (mul_eq_zero.mp (root_diff ra rc ac)).resolve_left hn
    exact h.bc (fst_inj_of_hits h.hits.2.1 h.hits.2.2 (by linear_combination u-v))
  rw [hB] at ra
  exact (Prod.ext (sub_eq_zero.mp (by simpa using ra : s.1-q.1=0)) (sub_eq_zero.mp hB)).symm

/-- At most two centers through two split plane points. -/
theorem two_centers [DecidableEq F] (x y : F × F) (hxy : x ≠ y) (Q : Finset (F×F))
    (h : ∀ c∈Q, x ∈ splitUnit c ∧ y ∈ splitUnit c) : Q.card ≤ 2 := by
  by_contra! hcard
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hcard
  have swap {p q : F×F} (hinc : p ∈ splitUnit q) : q ∈ splitUnit p := by
    change (_-_)*(_-_)=1 at hinc ⊢; linear_combination hinc
  exact hxy (threeUnique ⟨hab,hac,hbc,swap (h a ha).1,swap (h b hb).1,swap (h c hc).1⟩
    (swap (h a ha).2) (swap (h b hb).2) (swap (h c hc).2))

abbrev tup {A : Type*} [Field A] (φ : F →+* A) (a : F×F) : A×A := (φ a.1, φ a.2)

theorem tup_inj {A : Type*} [Field A] (φ : F →+* A) : Function.Injective (tup φ) := fun _ _ e ↦
  Prod.ext (φ.injective (congrArg Prod.fst e)) (φ.injective (congrArg Prod.snd e))

/-- Data at one fixed row. The edge identity is tested at those exact neighbors
assigned to marks, not on all pairs of window labels. -/
def Dpair (a b : F×F) := (b.1-a.1)*(b.2-a.2)

def jet {A : Type*} [Field A] (φ : F →+* A) (δ : Derivation k F F) (a : F×F) : Pin A :=
  ⟨φ a.1, φ a.2, φ (δ a.1), φ (δ a.2)⟩

/-- Function-field and split-plane data of a genuine marking. `B` and `C` indicate
ordered partner roles. Within a given window, counts are of *actual* field points. -/
structure Windows (I R : Type*) (F : Type*) [Field F] where
  anchor : I → F×F
  B : R → Finset (F×F)
  C : R → Finset (F×F)
  marks : I → R → Finset (F×F)
  b : I → R → (F×F) → F×F
  c : I → R → (F×F) → F×F

namespace Windows
variable {I R : Type*} (W : Windows I R F) (U : Ultrafilter R)

structure Valid (δ : Derivation k F F) : Prop where
  trueAt : ∀ i, ∀ᶠ r in U, ∀ q∈W.marks i r,
    TrueStar splitUnit q (W.anchor i) (W.b i r q) (W.c i r q)
  inWindow : ∀ i, ∀ᶠ r in U, ∀ q∈W.marks i r, W.b i r q ∈ W.B r ∧ W.c i r q ∈ W.C r
  moving : ∀ i, ∀ᶠ r in U, ∀ q∈W.marks i r,
    δ (Dpair (W.anchor i) (W.b i r q)) ≠ 0 ∧ δ (Dpair (W.anchor i) (W.c i r q)) ≠ 0


end Windows

section Embed
variable {A : Type*} [Field A] (φ : F →+* A) (δ : Derivation k F F)

private theorem jetD (a b : F×F) : splitD (jet φ δ a) (jet φ δ b) = φ (Dpair a b) := by
  simp [jet,splitD,Dpair]

private theorem jetJ (a b : F×F) : splitJ (jet φ δ a) (jet φ δ b) = φ (δ (Dpair a b)) := by
  simp [jet,splitJ,Dpair,Derivation.leibniz,smul_eq_mul,add_comm,mul_comm]

def liftSet (S : Finset F) : Finset A := S.map ⟨φ,φ.injective⟩

/-- Move the actual pair speed identity to any scalar overfield; unlike its square test
this does not require a derivation or a height on that overfield. -/
theorem embed_speed (a b : F×F) (P Q : Finset F) (move : δ (Dpair a b) ≠ 0)
    (speed : ∃ x∈P, ∃ y∈Q, (δ (Dpair a b))^2 = (x+y)^2 * Dpair a b * (Dpair a b-4)) :
    ActualSpeed (jet φ δ a) (jet φ δ b) (liftSet φ P) (liftSet φ Q) := by
  obtain ⟨x,hx,y,hy,he⟩ := speed
  refine ⟨by rw [jetJ]; exact (map_ne_zero_iff φ φ.injective).mpr move,
    φ x,mem_map_of_mem _ hx,φ y,mem_map_of_mem _ hy, ?_⟩
  rw [jetD,jetJ]; simpa only [map_pow,map_mul,map_add,map_sub,map_ofNat] using congrArg φ he

theorem push_star {q a b c : F×F} (h : TrueStar splitUnit q a b c) :
    TrueStar splitUnit (tup φ q) (tup φ a) (tup φ b) (tup φ c) := by
  apply TrueStar.mk ((tup_inj φ).ne h.ab) ((tup_inj φ).ne h.ac) ((tup_inj φ).ne h.bc)
  have hinc {a q : F×F} (e : a ∈ splitUnit q) : tup φ a ∈ splitUnit (tup φ q) := by
    change (a.1-q.1)*(a.2-q.2)=1 at e
    change (φ a.1-φ q.1)*(φ a.2-φ q.2)=1; simpa using congrArg φ e
  exact ⟨hinc h.hits.1,hinc h.hits.2.1,hinc h.hits.2.2⟩

def mapped (Q : Finset (F×F)) : Finset (A×A) := Q.map ⟨tup φ,tup_inj φ⟩

variable {I R : Type*}

def makeRole (Q : I → R → Finset (F×F)) (win : R → Finset (F×F))
    (sel : I → R → (F×F) → F×F) (pal : F×F → Finset F) : Role A I R (F×F) where
  window := win
  jet := fun t ↦ CurveRect26.jet φ δ t.2
  palette := fun t ↦ liftSet φ (pal t.2)
  adj := fun i t ↦ ∃ q∈Q i t.1, sel i t.1 q = t.2
  label := fun i r q ↦ sel i r (Function.invFun (tup φ) q)

theorem atMark_map (Q : I → R → Finset (F×F)) (win : R → Finset (F×F))
    (sel : I → R → (F×F) → F×F) (pal : F×F → Finset F) (i : I) (r : R) (q : F×F) :
    (makeRole φ δ Q win sel pal).endpoint.atMark i r (tup φ q) = tup φ (sel i r q) := by
  simp only [Endpoint.atMark,Role.endpoint,makeRole,Function.leftInverse_invFun (tup_inj φ) q,point,jet]

private theorem roleInput [CharZero A] [IsAlgClosed A] (U : Ultrafilter R) (N : R → ℕ)
    (a : I → F×F) (Q : I → R → Finset (F×F)) (win : R → Finset (F×F))
    (sel : I → R → (F×F) → F×F) (pal : F×F → Finset F) {C M : ℕ}
    (upper : ∀ᶠ r in U, (win r).card ≤ C*N r)
    (cap : ∀ᶠ r in U, ∀ p∈win r, (pal p).card ≤ M)
    (move : ∀ i, ∀ᶠ r in U, ∀ q∈Q i r, δ (Dpair (a i) (sel i r q)) ≠ 0)
    (speed : ∀ i, ∀ᶠ r in U, ∀ q∈Q i r, let p := sel i r q
      ∃ x∈pal (a i), ∃ y∈pal p, (δ (Dpair (a i) p))^2 = (x+y)^2 * Dpair (a i) p * (Dpair (a i) p-4)) :
    (makeRole φ δ Q win sel pal).Input U N (fun i ↦ jet φ δ (a i)) (fun i ↦ liftSet φ (pal (a i))) C M := by
  refine ⟨upper,Eventually.of_forall (fun _ ↦ (tup_inj φ).injOn), ?_, ?_⟩
  · filter_upwards [cap] with r hc
    intro b hb; simpa [makeRole,liftSet] using hc b hb
  · intro i; filter_upwards [move i,speed i] with r hm hs
    rintro b _ ⟨q,hq,e⟩
    change sel i r q = b at e; subst b
    exact embed_speed φ δ _ _ _ _ (hm q hq) (hs q hq)

theorem roleValid (U : Ultrafilter R) (a : I → F×F) (Q : I → R → Finset (F×F))
    (win : R → Finset (F×F)) (sel : I → R → (F×F) → F×F) (pal : F×F → Finset F)
    (hsel : ∀ i, ∀ᶠ r in U, ∀ q∈Q i r, sel i r q ∈ win r ∧ sel i r q ≠ a i ∧
      a i ∈ splitUnit q ∧ sel i r q ∈ splitUnit q) :
    (makeRole φ δ Q win sel pal).endpoint.Valid (fun i r ↦ mapped φ (Q i r)) U := by
  classical
  refine ⟨fun i ↦ ?_,fun i ↦ ?_⟩
  · filter_upwards [hsel i] with r hr
    intro y hy
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hy
    simp only [Role.endpoint,makeRole,Function.Embedding.coeFn_mk,Function.leftInverse_invFun (tup_inj φ) q]
    exact ⟨(hr q hq).1,q,hq,rfl⟩
  · filter_upwards [hsel i] with r hr
    intro b _
    let B := (Q i r).filter (fun q ↦ sel i r q = b)
    have hb : ∀ q∈B, b ≠ a i ∧ a i ∈ splitUnit q ∧ b ∈ splitUnit q := by
      intro q hq; obtain ⟨hqe,e⟩ := mem_filter.mp hq
      have hh := (hr q hqe).2; rwa [e] at hh
    have hsmall : B.card ≤ 2 := by
      by_cases he : B.Nonempty
      · obtain ⟨q,hq⟩ := he
        exact two_centers (a i) b (hb q hq).1.symm B (fun c hc ↦ (hb c hc).2)
      · simp [not_nonempty_iff_eq_empty.mp he]
    apply le_trans _ ((by simpa [mapped] using hsmall) : (mapped φ B).card ≤ 2)
    apply card_le_card; intro y hy
    let m := (makeRole φ δ Q win sel pal).endpoint
    have hm := (@mem_filter _ (fun q ↦ m.label i r q=b) (fun _ ↦ Classical.propDecidable _) _ y).mp hy
    have hms : y ∈ mapped φ (Q i r) := hm.1
    have heqb : sel i r (Function.invFun (tup φ) y) = b := hm.2
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hms
    change sel i r (Function.invFun (tup φ) (tup φ q)) = b at heqb
    rw [Function.leftInverse_invFun (tup_inj φ)] at heqb
    exact mem_map.mpr ⟨q, mem_filter.mpr ⟨hq,heqb⟩, rfl⟩

end Embed


/-- **No bounded-height rectangular fixed-curve configuration.** The rows are infinitely many
actual pins of arbitrary individual heights; only the other two roles need a uniform height
bound. A finite change to the marks/windows of any one row is harmless. A field conclusion,
classifier, palette, auxiliary algebraic set, real slice, and a domain-size lower bound
relating the numbers of rows and columns are *not* premises. -/
theorem bounded_height_rectangle_false {I R : Type*} [Infinite I] [IsAlgClosed k] [CharZero F]
    (hF : IsFunctionField k F) (δ : Derivation k F F) (W : Windows I R F)
    (U : Ultrafilter R) (N : R → ℕ) (grow : Tendsto N U atTop)
    (W₀ K H : ℕ) (hK : K > 0)
    (az : Function.Injective (fun i ↦ (W.anchor i).1))
    (aw : Function.Injective (fun i ↦ (W.anchor i).2))
    (hv : W.Valid U δ)
    (cap : ∀ᶠ r in U, (W.B r).card ≤ W₀*N r ∧ (W.C r).card ≤ W₀*N r)
    (deg : ∀ᶠ r in U, ∀ p, p∈W.B r ∨ p∈W.C r → height hF p.1 p.2 ≤ H)
    (rich : ∀ i, ∀ᶠ r in U, N r ≤ K*(W.marks i r).card) : False := by
  classical
  let φ := algebraMap F (AlgebraicClosure F)
  obtain ⟨pal,counts,speeds⟩ := field_palettes hF δ (I := F×F) Prod.fst Prod.snd
  have hs (a b q : F×F) (ha : a∈splitUnit q) (hb : b∈splitUnit q) :
      ∃ x∈pal a, ∃ y∈pal b, (δ (Dpair a b))^2 = (x+y)^2 * Dpair a b * (Dpair a b-4) := by
    have he : (a.1-b.1)*(a.2-b.2)=Dpair a b := by unfold Dpair; ring
    simpa only [he] using speeds a b q.1 q.2 ha hb
  have deg' : ∀ᶠ r in U, ∀ p, p∈W.B r ∨ p∈W.C r → (pal p).card ≤ 3^H :=
    deg.mono fun r h p hp ↦ (counts p).trans (Nat.pow_le_pow_right (by decide) (h p hp))
  let Q := fun i r ↦ mapped φ (W.marks i r)
  let E := makeRole φ δ W.marks W.B W.b pal
  let G := makeRole φ δ W.marks W.C W.c pal
  apply blocked_end_false (a := fun i ↦ jet φ δ (W.anchor i)) (A := fun i ↦ liftSet φ (pal (W.anchor i)))
    (U := U) (N := N) (Wb := W₀) (Wc := W₀) (Mb := 3^H) (Mc := 3^H)
    E G Q (φ.injective.comp az) (φ.injective.comp aw) _ _ _ _ threeUnique _ grow hK _
  · apply roleInput (upper := cap.mono fun _ e ↦ e.1) (cap := deg'.mono fun _ e p hp ↦ e p (.inl hp))
      (move := fun i ↦ (hv.moving i).mono fun _ h q hq ↦ (h q hq).1)
    exact fun i ↦ (hv.trueAt i).mono fun _ h q hq ↦ hs _ _ _ (h q hq).hits.1 (h q hq).hits.2.1
  · apply roleInput (upper := cap.mono fun _ e ↦ e.2) (cap := deg'.mono fun _ e p hp ↦ e p (.inr hp))
      (move := fun i ↦ (hv.moving i).mono fun _ h q hq ↦ (h q hq).2)
    exact fun i ↦ (hv.trueAt i).mono fun _ h q hq ↦ hs _ _ _ (h q hq).hits.1 (h q hq).hits.2.2
  · apply roleValid (a := W.anchor); intro i
    filter_upwards [hv.inWindow i,hv.trueAt i] with r hw ht
    exact fun q hq ↦ ⟨(hw q hq).1,(ht q hq).ab.symm,(ht q hq).hits.1,(ht q hq).hits.2.1⟩
  · apply roleValid (a := W.anchor); intro i
    filter_upwards [hv.inWindow i,hv.trueAt i] with r hw ht
    exact fun q hq ↦ ⟨(hw q hq).2,(ht q hq).ac.symm,(ht q hq).hits.1,(ht q hq).hits.2.2⟩
  · intro i; filter_upwards [hv.trueAt i] with r ht
    intro y hy; obtain ⟨q,hq,rfl⟩ := mem_map.mp hy
    change TrueStar splitUnit (tup φ q) (tup φ (W.anchor i))
      ((makeRole φ δ W.marks W.B W.b pal).endpoint.atMark i r (tup φ q))
      ((makeRole φ δ W.marks W.C W.c pal).endpoint.atMark i r (tup φ q))
    rw [atMark_map,atMark_map]; exact push_star φ (ht q hq)
  · intro i; simpa [Q,mapped] using rich i

end
end Erdos104.CurveRect26

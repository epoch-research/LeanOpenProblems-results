import Submission.PlanePatch12
import Submission.Seed21

/-! Exact duality between genuine affine points in the ordinal primary
field and the line/mark coordinates of the telescope. Component restriction
is applied to the propagation proof itself, so no second telescope for the
chosen component, or control of rejected labels' coordinates, is required. -/
namespace Erdos101.SeedCoords12
open PrimaryGeo12 Board12 RankRows12
variable {E L F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Any host row-ID system enumerating the four slots at each event. It may
be a quotient of (event,slot) occurrences or a subtype of an ambient ID
space. There are no inactive/unrepresented IDs in its type. -/
structure Names (p : E×Fin 4→F×F) (I : L→E→Prop) where
  id : E×Fin 4 → L
  onto : Function.Surjective id
  same : ∀ a b, id a=id b ↔ p a=p b
  listed : ∀ l e, I l e ↔ ∃ i, id (e,i)=l

/-- Sufficient local interface when label equality is known inside each
slot from the f286 orbit bit and cross-slot names are disjoint. -/
def Names.of_slots {p : E×Fin 4→F×F} {I : L→E→Prop} (Z : FinitelyDrawn p)
    (idx : E×Fin 4 → L) (onto : Function.Surjective idx)
    (tags : ∀ a b, idx a=idx b → a.2=b.2)
    (same : ∀ e f i, idx (e,i)=idx (f,i) ↔ p (e,i)=p (f,i))
    (listed : ∀l e, I l e ↔ ∃i,idx (e,i)=l) : Names p I := by
  refine ⟨idx,onto,?_,listed⟩
  rintro ⟨e,i⟩ ⟨f,j⟩
  constructor
  · intro h; have eq : i=j := tags _ _ h; subst j; exact (same e f i).mp h
  · intro h
    have eq : i=j := by
      rcases lt_trichotomy i j with h'|h'|h'
      · exact ((Z.ordered e f h').ne (congrArg Prod.fst h)).elim
      · exact h'
      · exact ((Z.ordered f e h').ne (congrArg Prod.fst h.symm)).elim
    subst j; exact (same e f i).mpr h

/-- The correct dual chart for a primal graph y=m x+b uses time −m,
height b, slope p.x and offset p.y. This choice has the benefit that both
line coefficients are literal named coordinate values (not even negated). -/
def slope (p : E×Fin 4→F×F) (e : E) := ((p (e,1)).2-(p (e,0)).2)/((p (e,1)).1-(p (e,0)).1)
def intercept (p : E×Fin 4→F×F) (e : E) := (p (e,0)).2 - slope p e*(p (e,0)).1

private theorem line_graph {p : E×Fin 4→F×F} (Z : FinitelyDrawn p) (e : E) (a : F×F) :
    a∈line[F,p (e,0),p (e,1)] ↔ a.2=slope p e * a.1 + intercept p e := by
  have hx := Z.ordered e e (i:=0) (j:=1) (by decide)
  rw [←orient_zero_iff (fun h => hx.ne (congrArg Prod.fst h))]
  dsimp [orient,slope,intercept]
  field_simp [sub_ne_zero.mpr hx.ne']
  constructor <;> intro h <;> linear_combination h

namespace Names
variable {p : E×Fin 4→F×F} {I : L→E→Prop} (N : Names p I)

noncomputable def repr (l : L) : E×Fin 4 := (N.onto l).choose
omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem id_repr (l : L) : N.id (N.repr l)=l := (N.onto l).choose_spec

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem repr_point (a : E×Fin 4) : p (N.repr (N.id a))=p a := (N.same _ _).mp (N.id_repr _)

noncomputable def chart (Z : FinitelyDrawn p) : Seed.Chart I F where
  slope l := (p (N.repr l)).1
  offset l := (p (N.repr l)).2
  time e := -slope p e
  height e := intercept p e
  fitted := by
    intro l e h
    obtain ⟨i,rfl⟩ := (N.listed l e).mp h
    rw [N.repr_point]
    have hg := (line_graph Z e (p (e,i))).mp ((Z.trace e e i).mpr rfl)
    linear_combination -hg
  lines_distinct := by
    intro l k hx hy
    simpa only [N.id_repr] using (N.same (N.repr l) (N.repr k)).mpr (Prod.ext hx hy)
  nodes_distinct := by
    intro e f ht hh; have hm : slope p e=slope p f := neg_injective ht
    apply Z.line_injective; ext a; rw [line_graph Z,line_graph Z,hm,hh]
end Names

/-- Restrict an arbitrary join-closed telescope rule to an incidence-closed
component mask. Every site at a selected node, and every node of a selected
site, is selected. No measure/canonical choice of that component is assumed. -/
theorem propagate_piece {I : L→E→Prop} (T : Seed.Telescope I) {known keep : L→Prop} {hot : E→Prop}
    (pair : Seed.PairLinear I) (cl : Seed.JoinClosed I known) (closed : ∀l e,I l e → (keep l ↔ hot e))
    (init : ∀l∈T.catalog 0,keep l→known l) : ∀l,keep l→known l := by
  apply T.propagate pair _ init
  intro l a b hab hl hk A B hkeep
  have conv (e : E) (he : I l e) (M : Seed.ByMeet I (fun k=>keep k→known k) e) : Seed.ByMeet I known e := by
    obtain ⟨m,k,hm,hk,hn,ha,hb⟩ := M
    have hotE := (closed l e he).mp hkeep
    exact ⟨m,k,hm ((closed _ _ ha).mpr hotE),hk ((closed _ _ hb).mpr hotE),hn,ha,hb⟩
  exact cl hab hl hk (conv _ hl A) (conv _ hk B)

/-- Raw indices of BOTH affine coordinates in every slot on selected
events. This describes only the masked subfield, never off-core variables. -/
def mask {K : Type*} (loc : E→Rank) (ax : Fin 4→Fin 2→K) (C : Set E) : Set (Rank×K) :=
  {x | ∃ e∈C, ∃ i j, (loc e, ax i j)=x}

/-- If the raw register is exactly the eight slot coordinates, masking all
coordinates of each chosen event is the same operation as masking both
coordinate values in each of its four genuine incidence slots. -/
theorem mask_eq {K : Type*} (loc : E→Rank) (ax : Fin 4→Fin 2→K)
    (full : ∀ k : K, ∃ i j, ax i j=k) (C : Set E) : mask loc ax C = Prod.fst ⁻¹' (loc '' C) := by
  ext z; constructor
  · rintro ⟨e,he,i,j,rfl⟩; exact ⟨e,he,rfl⟩
  · rintro ⟨e,he,eq⟩; obtain ⟨i,j,hh⟩ := full z.2
    exact ⟨e,he,i,j,Prod.ext eq hh⟩

/-- From a telescope on retained events, any incidence component's
coordinate subfield is generated by the named coordinates of its own
initial rows. Generators are actual **raw coordinate indices** in the same
component mask. This also permits `C=Set.univ`, with no component choice. -/
theorem named_seed {K : Type*} (loc : E→Rank) (ax : Fin 4→Fin 2→K) (v : Rank×K→F)
    (Z : FinitelyDrawn (point ax v loc)) {I : L→E→Prop} (N : Names (point ax v loc) I)
    (T : Seed.Telescope I) (C : Set E) (closed : ∀ a b,N.id a=N.id b → (a.1∈C ↔ b.1∈C)) :
    ∃ seed : Finset (Rank×K), (seed:Set (Rank×K)) ⊆ mask loc ax C ∧
      (∀ z∈mask loc ax C,v z ∈ IntermediateField.adjoin ℚ (v '' (seed:Set (Rank×K)))) ∧
      seed.card≤2*(T.catalog 0).card := by
  classical
  let pick (l : L) := (N.repr l).1∈C
  let A := (T.catalog 0).filter pick
  let ix (lj : L×Fin 2) := (loc (N.repr lj.1).1,ax (N.repr lj.1).2 lj.2)
  let B : Finset (Rank×K) := (A ×ˢ Finset.univ).image ix
  let S := IntermediateField.adjoin ℚ (v '' (B : Set (Rank×K)))
  have sel (a) : pick (N.id a) ↔ a.1∈C := closed _ _ (N.id_repr _)
  have compat (l e) (h : I l e) : pick l ↔ e∈C := by
    obtain ⟨i,rfl⟩ := (N.listed l e).mp h; exact sel (e,i)
  have hB (l) (hl : l∈T.catalog 0) (hc : pick l) (j : Fin 2) : ix (l,j)∈B :=
    Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hl,hc⟩,Finset.mem_univ _⟩)
  have mem (l) (hl : l∈T.catalog 0) (hc : pick l) (j : Fin 2) : v (ix (l,j))∈S :=
    IntermediateField.subset_adjoin _ _ ⟨_,hB l hl hc j,rfl⟩
  let D := N.chart Z
  have h := propagate_piece T D.pairLinear (D.joinClosed S.toSubfield) compat
    (fun l hl hc => And.intro (mem l hl hc 0) (mem l hl hc 1))
  refine ⟨B,?_,?_,?_⟩
  · intro z hz; obtain ⟨⟨l,j⟩,hl,rfl⟩ := Finset.mem_image.mp hz
    have hc := (Finset.mem_filter.mp (Finset.mem_product.mp hl).1).2
    exact ⟨(N.repr l).1,hc,(N.repr l).2,j,rfl⟩
  · rintro z ⟨e,he,i,j,rfl⟩
    let a := (e,i)
    have hh := h (N.id a) ((sel a).mpr he)
    change (point ax v loc (N.repr (N.id a))).1∈S ∧ (point ax v loc (N.repr (N.id a))).2∈S at hh
    rw [N.repr_point a] at hh
    fin_cases j
    · exact hh.1
    · exact hh.2
  · calc
      B.card ≤ (A ×ˢ (Finset.univ:Finset (Fin 2))).card := Finset.card_image_le
      _ = 2*A.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)

/-- Arbitrary pruning and reindexing of occupied nodes retains the exact
finite signed geometry; this is the needed .FinitelyDrawn side condition. -/
theorem drawn_at {K : Type*} {H : Set Rank} (ax : Fin 4→Fin 2→K) (v : Rank×K→F) (Z : Admits H ax v)
    (loc : E ↪ Rank) (hot : ∀e,loc e∈H) : FinitelyDrawn (point ax v loc) := by
  intro S
  exact Z.drawing ((Function.Embedding.subtype (·∈S)).trans loc) (fun e => hot e.val)

/-- Canonical full-row identity of a slot: wrapping it with the color is
essential to combine four independently defined f286 quotient labels. -/
def idOf {X : Type*} {d : Diagram (Fin 4) X} (H : Coherent d) (atSite : E→X) (a : E×Fin 4) :
    Σ i, H.Row i := ⟨a.2,H.row a.2 (atSite a.1)⟩

/-- Form the true ID interface for any retained event indexing, any subtype
of represented row IDs, and any incidence predicate represented by them.
Its equality hypotheses compare literal f286 orbit classes over the
original full chart, not newly assigned global field-dependent row names. -/
def Names.from_orbits {X : Type*} {d : Diagram (Fin 4) X} (H : Coherent d) (atSite : E→X)
    {p : E×Fin 4→F×F} {I : L→E→Prop} (Z : FinitelyDrawn p)
    (label : E×Fin 4→L) (onto : Function.Surjective label)
    (lid : ∀ a b,label a=label b ↔ idOf H atSite a=idOf H atSite b)
    (geo : ∀ e f i, d.seen i (atSite e) (atSite f) ↔ p (e,i)=p (f,i))
    (listed : ∀l e, I l e ↔ ∃i,label (e,i)=l) : Names p I := by
  apply Names.of_slots Z label onto (fun a b h => congrArg Sigma.fst ((lid _ _).mp h)) _ listed
  intro e f i; rw [lid,←geo,←H.row_eq_iff]
  simp only [idOf,Sigma.mk.inj_iff,heq_eq_eq,true_and]

section Array
variable {A D K : Type*} (ax : Fin 4→Fin 2→K) (go back : Fin 4→D) (ω : World A D K)

abbrev Occ := {x : Rank // Codes.hot (rowCode ax go back ω) x}

variable {Y J : Type*} [Nonempty Y] {t : Fin 4→Rank→ℤ}
    (legal : Codes.Legal t (rowCode ax go back ω) Y J) (covered : Codes.Covered (rowCode ax go back ω))
    (atSite : E ↪ Occ ax go back ω)

/-- A kept row-ID enumeration can be any one with literal matching raw
orbit names. In the canonical case use `Set.rangeFactorization (idOf ...)`
to get onto automatically. The finite masked indices here have exactly the
type consumed by `MaskedField27.finite_of_seed`. -/
theorem array_seed (v : Rank×K → F) (sv : Agrees (sig ω) v) (ad : Admits {x | hot ω x=1} ax v)
    {I : L→E→Prop} (label : E×Fin 4→L) (onto : Function.Surjective label)
    (same : ∀ a b,label a=label b ↔ idOf (Codes.coherent_decode legal covered) atSite a =
      idOf (Codes.coherent_decode legal covered) atSite b)
    (listed : ∀l e,I l e ↔ ∃i,label (e,i)=l) (T : Seed.Telescope I) (C : Set E)
    (closed : ∀a b,label a=label b → (a.1∈C ↔ b.1∈C)) :
    let M := mask (fun e=>(atSite e).val) ax C
    ∃ seed : Finset (Rank×K), (seed:Set (Rank×K))⊆M ∧ ∀i∈M,v i ∈ IntermediateField.adjoin ℚ (v '' (seed:Set (Rank×K))) := by
  let loc : E ↪ Rank := atSite.trans (Function.Embedding.subtype (Codes.hot (rowCode ax go back ω)))
  have good (e : E) : hot ω (loc e)=1 := by
    simpa [loc,Codes.hot,rowCode] using (atSite e).2
  have Z : FinitelyDrawn (point ax v loc) := drawn_at ax v ad loc good
  let N := Names.from_orbits (Codes.coherent_decode legal covered) atSite Z label onto same
    (fun e f i => same_raw ax go back ω v sv (atSite e) (atSite f) i) listed
  obtain ⟨seed,h1,h2,_⟩ := named_seed loc ax v Z N T C closed
  exact ⟨seed,h1,h2⟩

/-- With the represented-row subtype and its occurrence map, every name
condition in `array_seed` is definitional. `P` may be the full retained set
or one chosen incidence component, even if its telescope is only available
before making that component choice. -/
theorem canonical_seed (v : Rank×K → F) (sv : Agrees (sig ω) v) (ad : Admits {x | hot ω x=1} ax v) :
    let idx := idOf (Codes.coherent_decode legal covered) atSite
    let I := fun (l : Set.range idx) (e : E) => ∃ i, idx (e,i)=l.val
    ∀ (_T : Seed.Telescope I) (P : Set E), (∀a b,idx a=idx b → (a.1∈P ↔ b.1∈P)) →
      ∃ seed : Finset (Rank×K), (seed:Set (Rank×K))⊆mask (fun e=>(atSite e).val) ax P ∧
        ∀i∈mask (fun e=>(atSite e).val) ax P,v i∈IntermediateField.adjoin ℚ (v '' (seed:Set (Rank×K))) := by
  intro idx I T P c
  apply array_seed ax go back ω legal covered atSite v sv ad (Set.rangeFactorization idx)
    Set.rangeFactorization_surjective _ _ T P
  · intro a b eq; exact c a b (congrArg Subtype.val eq)
  · intro a b; exact Subtype.ext_iff
  · intro l e; apply exists_congr; intro i; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end Array
end Erdos101.SeedCoords12

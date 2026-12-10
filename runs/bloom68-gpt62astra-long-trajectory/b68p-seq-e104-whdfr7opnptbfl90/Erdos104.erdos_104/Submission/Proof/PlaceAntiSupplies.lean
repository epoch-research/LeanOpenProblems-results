import Submission.Proof.PlaceAntiHorizontal
import Submission.Proof.PlaceAntiPair

/-! # Only the two charts that occur, plus a separately supplied secant estimate
The static tests are on distinct old sites with injective chart points. In
both inputs the physical roles may be assumed dedicated and pair-linear and
the ordinary sites disjoint from all used pins. No branch cost is an input. -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset Audit104.FiberPacket.Meso
open scoped Classical
universe u
variable {k : Type*} [Field k] {T : Table}
set_option backward.isDefEq.respectTransparency false

def OppReads (T : Table) (a b : ℂ → Quad k) (z : ℂ → Point k) := ∃ t : k,t≠0 ∧ ∀ h∈T.sites,
    (a (T.w h 0)).Q=t ∧ (b (T.w h 1)).Q= -t ∧ (a (T.w h 0)).L+2*t*(z h).1≠(b (T.w h 1)).L-2*t*(z h).1

def OppositeNumerical (T : Table) := ∃ (a b : ℂ → Quad ℂ) (v : ℂ → ℂ) (z : ℂ → Point ℂ),
    Reads2 T a b v z ∧ OppReads T a b z ∧ Set.InjOn z T.sites

def Narrow (T : Table) := Horizontal T ∨ OppositeNumerical T

theorem Narrow.numerical (e : Narrow T) : Numerical T := by
  rcases e with ⟨a,b,v,z,r,_,inj⟩|⟨a,b,v,z,r,_,inj⟩ <;> exact ⟨a,b,v,z,r,inj⟩

theorem Narrow.cut (e : Narrow T) {S} (hs : S⊆T.sites) : Narrow (T.restrict S hs) := by
  rcases e with ⟨a,b,v,z,r,sh,inj⟩|⟨a,b,v,z,r,⟨t,tn,op⟩,inj⟩
  · exact Or.inl ⟨a,b,v,z,fun h hh => r h (hs hh),fun h hh => sh h (hs hh),inj.mono hs⟩
  · exact Or.inr ⟨a,b,v,z,fun h hh => r h (hs hh),⟨t,tn,fun h hh => op h (hs hh)⟩,inj.mono hs⟩

/-- In particular the common curvature and derivative inequalities survive
passage to a complex chart; just transferring point incidences is not enough. -/
theorem opposite_of_reads [CharZero k] {a b : ℂ → Quad k} {v z} (r : Reads2 T a b v z)
    (shape : OppReads T a b z) (inj : Set.InjOn z T.sites) : OppositeNumerical T := by
  obtain ⟨t,tn,sh⟩ := shape
  let gens := T.pins.biUnion (fun p => {(a p).I,(a p).L,(a p).Q,(b p).I,(b p).L,(b p).Q,v p}) ∪ T.sites.biUnion (fun h => {(z h).1,(z h).2})
  let F := Subfield.closure ((insert t gens : Finset k) : Set k); let φ := (embeds_finite_part (insert t gens)).some
  let f (x:k) : ℂ := if h : x∈F then φ ⟨x,h⟩ else 0
  let lift (G : Quad k) : Quad ℂ := ⟨f G.I,f G.L,f G.Q⟩
  have fm {x} (hx : x∈F) : f x=φ ⟨x,hx⟩ := dif_pos hx
  have inclF {x} (hx : x∈gens) : x∈F := Subfield.subset_closure (mem_insert_of_mem hx)
  have site {h} (hh:h∈T.sites) : (z h).1∈F ∧ (z h).2∈F := by constructor <;> apply inclF <;> apply mem_union_right <;> apply mem_biUnion.mpr <;> exact ⟨_,hh,by simp⟩
  let incl (G : Quad k) := G.I∈F ∧ G.L∈F ∧ G.Q∈F
  have pin {p} (hp:p∈T.pins) : incl (a p) ∧ incl (b p) := by
    dsimp only [incl]; refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> apply inclF <;> apply mem_union_left <;> apply mem_biUnion.mpr <;> exact ⟨_,hp,by simp⟩
  have read {G : Quad k} {x y : k} (inc : incl G) (hx:x∈F) (hy:y∈F) (ok : y=G.eval x) : f y=(lift G).eval (f x) := by
    obtain ⟨i,l,q⟩ := inc; simp only [lift,Quad.eval,fm hx,fm hy,fm i,fm l,fm q,←map_pow,←map_mul,←map_add]; exact congrArg φ (Subtype.ext ok)
  let z' (h : ℂ) : Point ℂ := (f (z h).1,f (z h).2)
  have inj' : Set.InjOn z' T.sites := fun h hh g hg e => inj hh hg (Prod.ext (by have q := congrArg Prod.fst e; change f _=f _ at q; rw [fm (site hh).1,fm (site hg).1] at q; exact congrArg Subtype.val (φ.injective q)) (by have q := congrArg Prod.snd e; change f _=f _ at q; rw [fm (site hh).2,fm (site hg).2] at q; exact congrArg Subtype.val (φ.injective q)))
  have ht : t∈F := Subfield.subset_closure (mem_insert_self ..); let τ : F := ⟨t,ht⟩
  refine ⟨lift ∘ a,lift ∘ b,f ∘ v,z',fun h hh => ⟨read (pin (T.pin_mem _ hh 0)).1 (site hh).1 (site hh).2 (r h hh).1,read (pin (T.pin_mem _ hh 1)).2 (site hh).1 (site hh).2 (r h hh).2.1,congrArg f (r h hh).2.2⟩,⟨φ τ,(map_ne_zero φ).mpr (fun e => tn (congrArg Subtype.val e)),?_⟩,inj'⟩
  intro h hh; obtain ⟨ha,hb,ne⟩ := sh h hh; have a0 := (pin (T.pin_mem h hh 0)).1.2.1; have b1 := (pin (T.pin_mem h hh 1)).2.2.1
  let A : F := ⟨(a (T.w h 0)).L,a0⟩; let B : F := ⟨(b (T.w h 1)).L,b1⟩; let X : F := ⟨(z h).1,(site hh).1⟩
  have sep : A+2*τ*X≠B-2*τ*X := fun e => ne (congrArg Subtype.val e)
  refine ⟨(congrArg f ha).trans (fm ht),(congrArg f hb).trans ((fm (F.neg_mem ht)).trans (map_neg φ τ)),?_⟩
  simpa only [map_add,map_mul,map_ofNat,map_sub,Function.comp_apply,lift,z',fm a0,fm b1,fm (site hh).1,A,B,X] using φ.injective.ne sep

/-- A square law only on proper slotted, pair-linear, pin/site-disjoint tests. -/
abbrev SlottedInput (Q : Table → Prop) := ∀ ε : ℝ,0<ε → ∃ N : ℕ, ∀ n≥N, ∀ T : Table, T.pins.card≤n → Dedicated T → PairSimple T T.sites → Disjoint T.sites T.pins → Q T → mass T≤ε*(n:ℝ)^2

abbrev LocalSecants (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k), Nonempty (SecantZoom.Exact C.digits T)

structure Supplies : Prop where
  charts : SlottedInput Narrow
  secants : SlottedInput LocalSecants.{u}

theorem PairInput.supplies (H : PairInput) : Supplies.{u} := by
  constructor
  · intro ε he; obtain ⟨N,cap⟩ := H ε he; exact ⟨N,fun n hn T hp d pair _ r => cap n hn T hp d pair r.numerical⟩
  · intro ε he; obtain ⟨N,cap⟩ := SecantZoom.exact_square.{u,u} H.input.aff ε he
    exact ⟨N,fun n hn _ hp _ _ _ ⟨_,_,_,_,⟨E⟩⟩ => cap n hn E hp⟩

theorem SlottedInput.law {P Q : Table → Prop} (H : SlottedInput Q)
    (cut : ∀ {T : Table} {S} (hs : S⊆T.sites), P T → Q (T.restrict S hs)) : Law P := by
  intro ε he; obtain ⟨M,cap⟩ := H (ε/432) (by positivity); obtain ⟨L,hL⟩ := exists_nat_gt (432/ε)
  let N := max M L; refine ⟨(N:ℝ)^2,sq_nonneg _,fun T h => ?_⟩
  by_cases big : N≤T.pins.card
  · obtain ⟨A,ha,ka,color,d⟩ := dedicate T; obtain ⟨B,hb,kb,pair⟩ := simple_restriction T A ha
    let S := B \ T.pins; have sb : S⊆B := sdiff_subset; have hs := sb.trans (hb.trans ha)
    have dis : Disjoint S (T.restrict S hs).pins := sdiff_disjoint.mono_right (T.used_subset hs)
    have pay := cap T.pins.card ((le_max_left ..).trans big) (T.restrict S hs) (card_le_card (T.used_subset hs)) ⟨color,fun f hf => d f (hb (sb hf))⟩ (fun i j ne => (pair i j ne).mono sb) dis (cut hs h)
    have kp : B.card≤S.card+T.pins.card := card_le_card_sdiff_add_card
    have bound : mass T≤216*(S.card:ℝ)+216*size T := by exact_mod_cast (show T.sites.card≤216*S.card+216*T.pins.card by omega)
    have lim : 432/ε≤size T := hL.le.trans (Nat.cast_le.mpr ((le_max_right ..).trans big))
    change (S.card:ℝ)≤_ at pay; nlinarith only [pay,bound,mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp lim) (Nat.cast_nonneg T.pins.card : 0≤size T),sq_nonneg (N:ℝ)]
  · have m : mass T≤(size T)^2 := by exact_mod_cast T.sites_le
    exact (m.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (not_le.mp big).le : size T≤N) 2)).trans (le_add_of_nonneg_left (mul_nonneg he.le (sq_nonneg _)))

theorem Supplies.horizontal (H : Supplies.{u}) : Law Horizontal := H.charts.law (fun hs h => (show Narrow _ from Or.inl h).cut hs)

theorem Supplies.transverse (H : Supplies.{u}) : Law TransChild.{u} := by
  apply H.secants.law; rintro T S hs ⟨K,ik,C,cz,⟨W⟩⟩
  let E : Weak K C (T.restrict S hs) := ⟨W.x,W.y,W.inj.mono hs,W.slope,fun h hh => W.diff h (hs hh),fun f hf g hg => W.low f (hs hf) g (hs hg),fun f hf g hg => W.high f (hs hf) g (hs hg)⟩
  exact ⟨K,ik,C,cz,⟨E.exact⟩⟩

theorem Supplies.flatSec (H : Supplies.{u}) : Law FlatSec.{u} := by
  intro ε he; obtain ⟨M,hM,cap⟩ := H.transverse ε he
  exact ⟨M,hM,fun T ⟨K,inst,C,cz,W,_⟩ => cap T ⟨K,inst,C,cz,⟨W⟩⟩⟩

theorem Supplies.boxed (H : Supplies.{u}) : Law (Model (@Boxed.{u})) := by
  apply split_law H.transverse.relative 2; intro η hp
  obtain ⟨M,hM,cap⟩ := (H.charts.law (P:=Narrow) (fun hs e => e.cut hs)) η hp
  refine ⟨M,hM,fun T ⟨K,ik,C,cz,B,s,d,f,F⟩ => ?_⟩
  let J := F.jet; obtain ⟨a,b,e,inj,R,sh⟩ := F.presentation
  let z := e ∘ J.z; obtain ⟨S,hs,uniq,card⟩ := representatives T.sites z
  have r : Reads2 (T.restrict S hs) a b J.v z := fun h hh => R h (hs hh)
  have nr : Narrow (T.restrict S hs) := by
    rcases sh with hor|⟨t,tn,op⟩
    · exact Or.inl (horizontal_of_reads r (fun h hh => ⟨(hor h (hs hh)).1,(hor h (hs hh)).2.1,Or.inl (hor h (hs hh)).2.2⟩) uniq)
    · exact Or.inr (opposite_of_reads r ⟨t,tn,fun h hh => op h (hs hh)⟩ uniq)
  have cost := cut_bill hp.le cap hs nr; rw [card] at cost; change ((cells T (e ∘ J.z)).card:ℝ)≤_ at cost; rw [cells_embed e inj] at cost
  have ex := quad_exposure J.reads J.unlike
  exact ⟨Point C.k,J.z,ex.1,ex.2.1.mono (by decide),ex.2.2.mono (by decide),fun u _ => ⟨K,ik,C,cz,⟨J.child u⟩⟩,cost⟩
end
end PlaceAnti

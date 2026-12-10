import Submission.Proof.PlaceAntiParabola

/-! # Narrow supplies for the strict reference
The strict-reference bill can use only site-injective horizontal/nonconstant
middle/vertical charts, and the flat specialization of the secant estimate.
These are numerical and secant inputs, not hypotheses about probe loads.
-/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset
open scoped Classical
universe u
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {T : Table}

def HReads {a b : ℂ → Quad k} {v z} (_R : Reads2 T a b v z) := ∀ h∈T.sites,
    (a (T.w h 0)).Q=0 ∧ (a (T.w h 0)).L=0 ∧ ((b (T.w h 1)).Q≠0 ∨ (b (T.w h 1)).L≠0)

def Horizontal (T : Table) := ∃ (a b : ℂ → Quad ℂ) (v : ℂ → ℂ) (z : ℂ → Point ℂ) (R : Reads2 T a b v z), HReads R ∧ Set.InjOn z T.sites

theorem Input.horizontal (H : Input) : Law Horizontal := by
  intro ε he; obtain ⟨M,hM,cap⟩ := H.law ε he
  exact ⟨M,hM,fun T ⟨a,b,v,z,R,_,inj⟩ => cap T ⟨a,b,v,z,R,inj⟩⟩
theorem horizontal_of_reads [CharZero k] {a b : ℂ → Quad k} {v z} (r : Reads2 T a b v z) (ax : HReads r) (inj : Set.InjOn z T.sites) : Horizontal T := by
  let gens := T.pins.biUnion (fun p => {(a p).I,(a p).L,(a p).Q,(b p).I,(b p).L,(b p).Q,v p}) ∪ T.sites.biUnion (fun h => {(z h).1,(z h).2})
  let F := Subfield.closure (gens:Set k); let φ := (embeds_finite_part gens).some
  let f (x:k) : ℂ := if h : x∈F then φ ⟨x,h⟩ else 0
  let lift (G : Quad k) : Quad ℂ := ⟨f G.I,f G.L,f G.Q⟩
  have fm {x} (hx : x∈F) : f x=φ ⟨x,hx⟩ := dif_pos hx
  have site {h} (hh:h∈T.sites) : (z h).1∈F ∧ (z h).2∈F := by constructor <;> apply Subfield.subset_closure <;> apply mem_union_right <;> apply mem_biUnion.mpr <;> exact ⟨_,hh,by simp⟩
  let incl (G : Quad k) := G.I∈F ∧ G.L∈F ∧ G.Q∈F
  have pin {p} (hp:p∈T.pins) : incl (a p) ∧ incl (b p) := by
    dsimp only [incl]; refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> apply Subfield.subset_closure <;> apply mem_union_left <;> apply mem_biUnion.mpr <;> exact ⟨_,hp,by simp⟩
  have read {G : Quad k} {x y : k} (inc : incl G) (hx:x∈F) (hy:y∈F) (ok : y=G.eval x) : f y=(lift G).eval (f x) := by
    obtain ⟨i,l,q⟩ := inc; simp only [lift,Quad.eval,fm hx,fm hy,fm i,fm l,fm q,←map_pow,←map_mul,←map_add]; exact congrArg φ (Subtype.ext ok)
  refine ⟨lift ∘ a,lift ∘ b,f ∘ v,fun h => (f (z h).1,f (z h).2),fun h hh => ⟨read (pin (T.pin_mem _ hh 0)).1 (site hh).1 (site hh).2 (r h hh).1,read (pin (T.pin_mem _ hh 1)).2 (site hh).1 (site hh).2 (r h hh).2.1,congrArg f (r h hh).2.2⟩,?_,fun h hh g hg e => inj hh hg (Prod.ext (by have q := congrArg Prod.fst e; change f _=f _ at q; rw [fm (site hh).1,fm (site hg).1] at q; exact congrArg Subtype.val (φ.injective q)) (by have q := congrArg Prod.snd e; change f _=f _ at q; rw [fm (site hh).2,fm (site hg).2] at q; exact congrArg Subtype.val (φ.injective q)))⟩

  intro h hh; obtain ⟨q,l,no⟩ := ax h hh
  have zero : f 0=0 := by rw [fm (zero_mem F)]; exact φ.map_zero
  have nz {x} (hx:x∈F) (n:x≠0) : f x≠0 := by rw [fm hx]; exact (map_ne_zero φ).mpr (fun e => n (congrArg Subtype.val e))
  simp only [lift,Function.comp_apply,q,l,zero,true_and]; exact no.imp (nz (pin (T.pin_mem h hh 1)).2.2.2) (nz (pin (T.pin_mem h hh 1)).2.2.1)

theorem horizontal_occupied (H : Law Horizontal) {ε : ℝ} (he:0<ε) : ∃ M : ℝ,0≤M ∧ ∀ {k : Type*} [Field k] [CharZero k] (T : Table) (a b : ℂ → Quad k) v z (r : Reads2 T a b v z), HReads r → ((cells T z).card:ℝ)≤ε*(size T)^2+M := by
  obtain ⟨L,hL,cap⟩ := H ε he; refine ⟨L,hL,fun T a b v z r ax => ?_⟩
  obtain ⟨S,hs,inj,c⟩ := representatives T.sites z
  have b := cut_bill he.le cap hs (horizontal_of_reads (T:=T.restrict S hs) (a:=a) (b:=b) (v:=v) (fun h hh => r h (hs hh)) (fun h hh => ax h (hs hh)) inj)
  rwa [c] at b

theorem horizontal_add {P} (H : Law Horizontal) (L : Law P) : Law (AdditiveCells P) := by
  apply split_law L.relative 1; intro η he; obtain ⟨K,hK,occ⟩ := horizontal_occupied.{0} H he
  refine ⟨K,hK,fun T ⟨x,y,s,eq,cert⟩ => ?_⟩; let z h := (x (T.w h 2),y (T.w h 0)); let cv (u : ℤ × ℤ) : Point ℂ := (u.1,u.2)
  have h := additive_exposure T x y s eq
  refine ⟨ℤ × ℤ,z,h.1,h.2.1,h.2.2,cert,?_⟩
  have inj : Function.Injective cv := fun _ _ e => Prod.ext (Int.cast_injective (α:=ℂ) (congrArg Prod.fst e)) (Int.cast_injective (α:=ℂ) (congrArg Prod.snd e))
  have cost := occ (k:=ℂ) T (fun p => ⟨y p,0,0⟩) (fun p => ⟨-(s p:ℂ),1,0⟩) (fun p => (x p:ℂ)) (cv ∘ z) (fun h hh => by simp [cv,z,Quad.eval,eq h hh]) (fun _ _ => ⟨rfl,rfl,Or.inr one_ne_zero⟩)
  rwa [cells_embed cv inj] at cost

abbrev FlatSec (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k) (W : Weak K C T), ∀ h∈T.sites,W.slope 0 (T.w h 0)=0

theorem Input.flatSec (H : Input) : Law FlatSec.{u} := by
  intro ε he; obtain ⟨M,hM,cap⟩ := transverse_law.{u} H ε he
  exact ⟨M,hM,fun T ⟨K,inst,C,cz,W,_⟩ => cap T ⟨K,inst,C,cz,⟨W⟩⟩⟩

variable {K : Type u} [Field K] {T' : Table} {C : Clock K} {B : Raw K T'}

def HBox (C : Clock K) (B : Raw K T') := ∃ s d f,Box C B s d f ∧ ∀ h∈T'.sites,(G C).Deep d (B.pole h 0-s)

theorem hbox_law (H : Law Horizontal) (sec : Law FlatSec.{u}) : Law (Model (@HBox.{u})) := by
  apply split_law sec.relative 2; intro η hp; obtain ⟨M,hM,bill⟩ := horizontal_occupied.{u} H hp
  refine ⟨M,hM,fun T ⟨K,inst,C,cz,B,s,d,f,F,deep⟩ => ?_⟩
  let J := F.jet; have ex := quad_exposure J.reads J.unlike
  refine ⟨Point C.k,J.z,ex.1,ex.2.1.mono (by decide),ex.2.2.mono (by decide),fun u _ => ⟨K,inst,C,cz,J.child u,?_⟩,bill _ _ _ _ _ J.reads ?_⟩
  · intro h hh; exact F.horizontal (deep h (fiber_sub T J.z u hh))
  · intro h hh; exact ⟨rfl,F.horizontal (deep h hh),Or.inl (J.unlike h hh h hh)⟩

def HFixed (C : Clock K) (B : Raw K T') := ∃ s d,Anchor C B s d ∧ ∀ h∈T'.sites,(G C).Deep d (B.pole h 0-s)

theorem hfixed_law (H : Law Horizontal) (sec : Law FlatSec.{u}) : Law (Model (@HFixed.{u})) := by
  apply split_law (hbox_law H sec).relative 1; intro η hp
  refine ⟨1/η,by positivity,fun T ⟨K,inst,C,cz,B,s,d,A,deep⟩ => ?_⟩
  let : DecidableEq (Quotient (ballRel (G C) d) × Quotient (ballRel (G C) (d+d))) := Classical.decEq _
  let z := boxKey C B s d; have ex := A.boxes
  refine ⟨_,z,ex.1,ex.2.1,ex.2.2.1,fun u hu => ?_,?_⟩
  · obtain ⟨f,hf,eq⟩ := mem_image.mp hu; have hh := fiber_mem (z:=z) hf eq
    let S := fiber T z u; have hs : S⊆T.sites := fiber_sub ..
    exact ⟨K,inst,C,cz,B.cut hs,s,d,f,⟨A.cut hs,hh,fun h hR => (fiber_eq (T:=T) (z:=z) hR).trans eq.symm⟩,fun h hR => deep h (hs hR)⟩
  · apply (Nat.cast_le (α:=ℝ).mpr ex.2.2.2).trans; by_cases e : 1/η≤size T
    · nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp e) (Nat.cast_nonneg T.pins.card),show 0≤1/η by positivity]
    · linarith only [not_le.mp e,mul_nonneg hp.le (sq_nonneg (size T))]
end
end PlaceAnti

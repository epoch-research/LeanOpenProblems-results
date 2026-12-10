import Submission.PhysicalPrefix

/-! # Uniform exclusion on all physically realizable transverse finite diagrams

The family of rows is allowed to include *all* choices of the field, valuation,
mask and star-wise secants in the prescribed universes. In particular the size
cutoff can be fixed before one chooses the finite framework or the submask.
-/
open Finset
open scoped Classical
namespace Erdos104.NativePrefix
open PrefixGeometry ModalExtraction
noncomputable section
universe uP uF uG uE uA uB uC

/-- Works on the original ordered slots, without requiring global embeddings
or mutually disjoint ambient copies of the site labels. -/
structure Actual {E A B C : Type*} (P : Type*) (Hit : P→P→Prop)
    (M : Finset E) (a : E→A) (b : E→B) (c : E→C) where
  Q : E→P
  L : A→P
  H : B→P
  V : C→P
  injQ : Set.InjOn Q (M:Set E)
  injL : Set.InjOn L (M.image a : Set A)
  injH : Set.InjOn H (M.image b : Set B)
  injV : Set.InjOn V (M.image c : Set C)
  sepLH : ∀i∈M.image a,∀j∈M.image b,L i≠H j
  sepLV : ∀i∈M.image a,∀j∈M.image c,L i≠V j
  sepHV : ∀i∈M.image b,∀j∈M.image c,H i≠V j
  on : ∀e∈M,Hit (Q e) (L (a e)) ∧ Hit (Q e) (H (b e)) ∧ Hit (Q e) (V (c e))

/-- Per-role raw direction witnesses, in the polar (`a`), finite (`b`,`c`)
order produced by the sheared tangent boxes. -/
def Transverse {E A B C F G : Type*} [Field F] [LinearOrderedCommGroupWithZero G]
    (v : Valuation F G) (M : Finset E) (a : E→A) (b : E→B) (c : E→C) : Prop :=
  ∃ x : E→F×F,∃ u : B→v.integer,∃ w : C→v.integer,Set.InjOn x (M:Set E) ∧
    (∀e∈M,∀f∈M,e≠f→a e=a f→v ((x e).1-(x f).1)<v ((x e).2-(x f).2)) ∧
    (∀e∈M,∀f∈M,e≠f→b e=b f→ v (((x e).2-(x f).2)-(u (b e):F)*((x e).1-(x f).1))<v ((x e).1-(x f).1)) ∧
    (∀e∈M,∀f∈M,e≠f→c e=c f→ v (((x e).2-(x f).2)-(w (c e):F)*((x e).1-(x f).1))<v ((x e).1-(x f).1)) ∧
    ∀e∈M,IsLocalRing.residue v.integer (u (b e))≠IsLocalRing.residue v.integer (w (c e))

lemma swap_cap {E A B:Type*} {M : Finset E} {a:E→A} {b:E→B} {d:ℕ} (h:PairCap M a b d) : PairCap M b a d := by
  classical
  intro i j
  refine (card_le_card ?_).trans (h j i)
  intro e he; exact mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.2,(mem_filter.mp he).2.1⟩

/-- Every raw transverse mark population with a placement is one of the native
rows, after moving the polar role to the third slot. This is purely a slot
permutation; there is no change to site labels or marks. -/
theorem calibrate {E A B C F G P:Type*} [Field F] [LinearOrderedCommGroupWithZero G]
    {v : Valuation F G} {M : Finset E} {a:E→A} {b:E→B} {c:E→C} {Hit:P→P→Prop}
    {d:ℕ} (ab : PairCap M a b d) (ac : PairCap M a c d) (bc : PairCap M b c d)
    (Y : Actual P Hit M a b c) (H : Transverse v M a b c) :
    ∃ R : Row v E B C A,R.M=M ∧ R.D.a=b ∧ R.D.b=c ∧ R.D.c=a ∧ R.Caps d ∧ Nonempty (Physical R P Hit) := by
  obtain ⟨x,u,w,inj,polar,hb,hc,ht⟩ := H
  let D : Data v E B C A := ⟨fun e=>(x e).1,fun e=>(x e).2,b,c,a,u,w⟩
  let R : Row v E B C A := {
    D := D, M := M,inj:=inj,transverse:=ht
    jets := ⟨fun i hi j hj neq same => (hb i hi j hj neq same).trans_le (le_max_left ..),
      fun i hi j hj neq same => (hc i hi j hj neq same).trans_le (le_max_left ..),
      fun i hi j hj neq same => (polar i hi j hj neq same).trans_le (le_max_right ..)⟩ }
  refine ⟨R,rfl,rfl,rfl,rfl,⟨bc,swap_cap ab,swap_cap ac⟩,?_⟩
  refine ⟨⟨Y.Q,Y.H,Y.V,Y.L,Y.injQ,Y.injH,Y.injV,Y.injL,Y.sepHV,?_,?_,?_⟩⟩
  · intro i hi j hj; exact (Y.sepLH j hj i hi).symm
  · intro i hi j hj; exact (Y.sepLV j hj i hi).symm
  · intro e he; exact ⟨(Y.on e he).2.1,(Y.on e he).2.2,(Y.on e he).1⟩

/-- One index type containing *every* admissible finite diagram. -/
structure Shelf.{p,f,g,e,a,b,c} (P : Type p) (Hit : P→P→Prop) (d : ℕ) where
  F : Type f
  G : Type g
  [field : Field F]
  [group : LinearOrderedCommGroupWithZero G]
  v : Valuation F G
  [zeroChar : CharZero (K v)]
  E : Type e
  A : Type a
  B : Type b
  C : Type c
  row : Row v E A B C
  cap : row.Caps d
  physical : Physical row P Hit

section Family
variable {P:Type uP} {Hit:P→P→Prop} {d:ℕ}
local instance wine : (w:(Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d))→Field w.F := fun w=>w.field
local instance orderG : (w:(Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d))→LinearOrderedCommGroupWithZero w.G := fun w=>w.group
local instance chK : (w:(Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d))→CharZero (K w.v) := fun w=>w.zeroChar

def CatalogFixed : Prop := Verticals (fun w:(Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d)=>w.row) → ∃ Q:ℕ→ℕ, (∀j:ℕ,∃N:ℕ,∀k,N<k → j*Q k≤k^2) ∧ FixedQuota (fun w:(Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d)=>w.row) Q

theorem uniform (hd : 0 < d) (laws : LinearQuery.Law.{uP,uF} P Hit d)
    (hf : CatalogFixed.{uP,uF,uG,uE,uA,uB,uC} (P:=P) (Hit:=Hit) (d:=d))
    (hk : ∀Q:ℕ→ℕ,(∀j:ℕ,∃N:ℕ,∀k,N<k→ j*Q k≤k^2) → ∀h,ClipKernel.{uF,uG,uA,uB,uC,uE} d h Q) :
    ∀ j:ℕ,∃N:ℕ,∀w:(Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d),∀n,N≤n → w.row.width w.row.M≤n → j*w.row.M.card≤n^2 := by
  have hV : Verticals (fun w:(Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d)=>w.row) := verticals_of_law (fun w:(Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d)=>w.physical) (fun w:(Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d)=>w.cap) laws
  obtain ⟨Q,hQ,H⟩ := hf hV
  exact quota (fun w:(Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d)=>w.row) hd (fun w:(Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d)=>w.cap) hQ H hV (hk Q hQ)

/-- The cutoff in the local exclusion is independent of the field and all later
choices of scales and masks. `J` is the density dilution of the retained mask,
not the original entire diagram's width. -/
theorem no_peak (hd : 0 < d) (laws : LinearQuery.Law.{uP,uF} P Hit d)
    (hf : CatalogFixed.{uP,uF,uG,uE,uA,uB,uC} (P:=P) (Hit:=Hit) (d:=d))
    (hk : ∀Q:ℕ→ℕ,(∀j:ℕ,∃N:ℕ,∀k,N<k→ j*Q k≤k^2) → ∀h,ClipKernel.{uF,uG,uA,uB,uC,uE} d h Q)
    (J:ℕ) : ∃N:ℕ,∀ {F:Type uF} {G:Type uG} [Field F] [LinearOrderedCommGroupWithZero G] (v:Valuation F G) [CharZero (K v)]
      {E:Type uE} {A:Type uC} {B:Type uA} {C:Type uB} (M:Finset E) (a:E→A) (b:E→B) (c:E→C),
      PairCap M a b d → PairCap M a c d → PairCap M b c d → Actual P Hit M a b c → Transverse v M a b c →
      (max (M.image a).card (max (M.image b).card (M.image c).card))^2 ≤ J*M.card → J*M.card≤N^2 := by
  obtain ⟨N,H⟩ := uniform hd laws hf hk (J+1)
  refine ⟨N,?_⟩
  intro F G _ _ v _ E A B C M a b c ab ac bc Y Ht dense
  obtain ⟨R,hM,ha,hb,hc,cap,⟨P'⟩⟩ := calibrate ab ac bc Y Ht
  let w : (Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d) := {F:=F, G:=G, field:=inferInstance, group:=inferInstance,v:=v,zeroChar:=inferInstance, E:=E,A:=B,B:=C,C:=A,row:=R,cap:=cap,physical:=P'}
  have width : w.row.width w.row.M = max (M.image a).card (max (M.image b).card (M.image c).card) := by
    dsimp [w,Row.width]; rw [hM,ha,hb,hc]; omega
  let n := w.row.width w.row.M
  have h := H w (max N n) (le_max_left ..) (le_max_right ..)
  change (J+1)*R.M.card ≤ max N n ^ 2 at h
  rw [hM] at h
  have dense' : n^2≤J*M.card := by rw [show n=w.row.width w.row.M from rfl,width]; exact dense
  by_cases large : N≤n
  · rw [max_eq_right large,Nat.add_mul,one_mul] at h
    have z : M.card=0 := by omega
    simp [z]
  · rw [max_eq_left (not_le.mp large).le,Nat.add_mul,one_mul] at h; omega
end Family
end
end Erdos104.NativePrefix

import Submission.CarrierCopies25

/-! One finite, universe-independent predicate for the repeated primary quartets
used in the pinned-motion argument. Every picture is a true quartet in the SAME
real no-five set, with globally distinct moving vertices. -/

open scoped Classical EuclideanGeometry
open EuclideanGeometry Finset

namespace Erdos101.FinitePictures25

structure Frame {E V : Type*} {s : ℕ} (a : E → ℝ²) (r : E → Fin 3 → V)
    (x : Fin s × V ↪ ℝ²) (S : Set ℝ²) : Prop where
  occ : ∀p,∃e,∃j, r e j=p
  cap : NonCollinearFor 5 S
  static_mem : ∀e, a e∈S
  moving_mem : ∀c p,x (c,p)∈S
  sep : ∀c e p, x (c,p)≠a e
  onLine : ∀c e,Collinear ℝ (insert (a e) (Set.range fun j => x (c,r e j)))
  distinct : ∀e,Function.Injective (r e)
  static_pair : ∀j,Function.Injective (fun e => (a e,r e j))
  moving_pair : ∀j l : Fin 3,j≠l → Function.Injective (fun e => (r e j,r e l))

/-- `e` and `v` are literal naturals. Thus the common obstruction for variable
size templates lives in one universe independently of the input label types. -/
structure Sample (K n s : ℕ) where
  e : ℕ
  v : ℕ
  stat : Fin e → ℝ²
  row : Fin e → Fin 3 → Fin v
  xy : Fin s × Fin v ↪ ℝ²
  sites : Set ℝ²
  data : Frame stat row xy sites
  stat_bound : (univ.image stat).card≤n
  row_bound : v≤n
  dense : n^2≤K*e

/-- A uniform upper bound at fixed reciprocal density, with no assumptions on
what the coordinates or the ambient types of the diagrams are. -/
def Sparse : Prop := ∀K:ℕ,0<K → ∃N:ℕ, ∀ n s : ℕ, N≤n → N ≤ s → IsEmpty (Sample K n s)

/-- Quantifier form used by `motion_model`: the finite uniform obstruction is
exactly nonexistence of a divergent sequence with FIXED reciprocal density. -/
theorem sparse_iff : Sparse ↔ ∀K:ℕ,0<K → ∀ n s : ℕ→ℕ,
    (∀i, i≤n i) → (∀i,i ≤ s i) → ¬ (∀i,Nonempty (Sample K (n i) (s i))) := by
  constructor
  · intro h K hK n s hn hs he
    obtain ⟨N,hN⟩ := h K hK
    exact (hN _ _ (hn N) (hs N)).false (he N).some
  · intro h K hK
    by_contra! hnone
    choose n s hn hs hex using hnone
    exact h K hK n s hn hs hex

/-- Relabel a finite picture using finite ordinals, without changing any of its
incidences or coalescing distinct actual points. -/
theorem Frame.sample {K n s : ℕ} {E V : Type*} [Fintype E] [Fintype V] (a : E→ℝ²)
    (r : E→Fin 3→V) (x : Fin s × V ↪ ℝ²) (S : Set ℝ²) (D : Frame a r x S)
    (ha : (univ.image a).card≤n) (hv : Fintype.card V≤n) (hm : n^2≤K*Fintype.card E) :
    Nonempty (Sample K n s) := by
  classical
  let re := (Fintype.equivFin E).symm
  let rv := Fintype.equivFin V
  let a' (i) := a (re i)
  let r' (i) (j) := rv (r (re i) j)
  let transfer : Fin s × Fin (Fintype.card V) ≃ Fin s × V := Equiv.prodCongr (Equiv.refl _) rv.symm
  let x' := transfer.toEmbedding.trans x
  have get (c v) : x' (c,v)= x (c,rv.symm v) := rfl
  have eqj (c i j) : x' (c,r' i j) = x (c,r (re i) j) := by simp only [get,r',Equiv.symm_apply_apply]
  refine ⟨⟨_,_,a',r',x',S,⟨?_,D.cap,fun i => D.static_mem _,fun c v => D.moving_mem _ _,
    fun c i v => D.sep _ _ _,?_,?_,?_,?_⟩,?_,hv,hm⟩⟩
  · intro v
    obtain ⟨i,j,hj⟩ := D.occ (rv.symm v)
    exact ⟨re.symm i,j,by simp [r',hj]⟩
  · intro c i
    dsimp only [a']
    simpa only [eqj] using D.onLine c (re i)
  · intro i j l he
    exact D.distinct _ (rv.injective he)
  · intro j i h he
    exact re.injective (D.static_pair j (Prod.ext (congrArg (fun q : ℝ² × Fin (Fintype.card V) => q.1) he) (rv.injective (congrArg Prod.snd he))))
  · intro j l hjl i h he
    exact re.injective (D.moving_pair j l hjl (Prod.ext (rv.injective (congrArg Prod.fst he)) (rv.injective (congrArg Prod.snd he))))
  · exact (card_le_card (show univ.image a' ⊆ univ.image a by
      intro p hp; obtain ⟨i,-,rfl⟩ := mem_image.mp hp; exact mem_image_of_mem a (mem_univ _))).trans ha

/-- Decode the jointly repeated exact pattern into the common genuine host. Pair
injections come from actual marked indices (not a coincidence in a secondary
picture). Static and red catalogue types need not coincide. -/
theorem frame_of_realizes {I U E : Type*} {s : ℕ} (hs : 0<s) (N : Finset E)
    (t : E→ℝ²) (f : E→Fin 3→ℝ²) (a : I→ℝ²) (r : I→Fin 3→U) (x : Fin s × U ↪ ℝ²)
    (S : Set ℝ²) (hocc : ∀p, ∃i j,r i j=p)
    (hdec : ∀c i,∃e∈N,t e=a i ∧ ∀j,f e j=x (c,r i j))
    (hid : Function.Injective fun i => (a i,r i))
    (hstatic : ∀j,Set.InjOn (fun e => (t e,f e j)) (↑N))
    (hmove : ∀ j k:Fin 3,j≠k→Set.InjOn (fun e => (f e j,f e k)) (↑N))
    (hcap : NonCollinearFor 5 S) (ha : ∀e∈N,t e∈S) (hb : ∀e∈N,∀j,f e j∈S)
    (hsep : ∀e∈N,∀e'∈N,∀j,f e' j≠t e) (h3 : ∀e∈N, Function.Injective (f e))
    (hlin : ∀e∈N, Collinear ℝ (insert (t e) (Set.range (f e)))) : Frame a r x S := by
  classical
  choose e he ht hf using hdec
  let c₀ : Fin s := ⟨0,hs⟩
  have ind (c) : Function.Injective (e c) := by
    intro i l hh
    apply hid
    refine Prod.ext ((ht c i).symm.trans ((congrArg t hh).trans (ht c l))) (funext fun j => ?_)
    have eqx := (hf c i j).symm.trans ((congrArg (fun z => f z j) hh).trans (hf c l j))
    exact congrArg Prod.snd (x.injective eqx)
  refine ⟨hocc,hcap,fun i => (ht c₀ i) ▸ ha _ (he c₀ i),?_,?_,?_,?_,?_,?_⟩
  · intro c p
    obtain ⟨i,j,rfl⟩ := hocc p
    rw [←hf]
    exact hb _ (he c i) _
  · intro c i p
    obtain ⟨i',j,rfl⟩ := hocc p
    rw [←hf,←ht c₀ i]
    exact hsep _ (he c₀ i) _ (he c i') _
  · intro c i
    have h : f (e c i)=(fun j => x (c,r i j)) := funext (hf c i)
    simpa only [←ht c i,←h] using hlin _ (he c i)
  · intro i j l hij
    exact h3 _ (he c₀ i) ((hf c₀ i j).trans ((congrArg (fun p => x (c₀,p)) hij).trans (hf c₀ i l).symm))
  · intro j i l hh
    apply ind c₀
    apply hstatic j (he c₀ i) (he c₀ l)
    exact Prod.ext ((ht c₀ i).trans ((congrArg Prod.fst hh).trans (ht c₀ l).symm))
      ((hf c₀ i j).trans ((congrArg (fun p => x (c₀,p)) (congrArg Prod.snd hh)).trans (hf c₀ l j).symm))
  · intro j k hjk i l hh
    apply ind c₀
    apply hmove j k hjk (he c₀ i) (he c₀ l)
    exact Prod.ext ((hf c₀ i j).trans ((congrArg (fun p => x (c₀,p)) (congrArg Prod.fst hh)).trans (hf c₀ l j).symm))
      ((hf c₀ i k).trans ((congrArg (fun p => x (c₀,p)) (congrArg Prod.snd hh)).trans (hf c₀ l k).symm))

end Erdos101.FinitePictures25

#print axioms Erdos101.FinitePictures25.sparse_iff
#print axioms Erdos101.FinitePictures25.Frame.sample
#print axioms Erdos101.FinitePictures25.frame_of_realizes

namespace Erdos101.FinitePictures25
open Blocks25 Multicopy25

/-- Data from the original primary configuration, not from its secondary carrier.
It is enough that the static and moving pools are disjoint on occupied sites. -/
structure RealHost {θ α η : Type*} (P : Finset θ) (V : Finset α) (E : Finset η)
    (t : η→θ) (f : η→Fin 3→α) where
  tag : θ→ℝ²
  site : α→ℝ²
  actual : Set ℝ²
  cap : NonCollinearFor 5 actual
  tag_on : Set.InjOn tag (↑P)
  site_on : Set.InjOn site (↑V)
  tag_in : ∀e∈E,t e∈P
  site_in : ∀e∈E,∀i,f e i∈V
  tag_mem : ∀e∈E,tag (t e)∈actual
  site_mem : ∀e∈E,∀j,site (f e j)∈actual
  sep : ∀e∈E,∀e'∈E,∀j,site (f e' j) ≠ tag (t e)
  inj : ∀e∈E, Function.Injective (f e)
  line : ∀e∈E, Collinear ℝ (insert (tag (t e)) (Set.range fun j => site (f e j)))
  pair : ∀j, Set.InjOn (fun e => (t e,f e j)) (↑E)
  pair' : ∀i j : Fin 3,i≠j→Set.InjOn (fun e => (f e i,f e j)) (↑E)

variable {θ α η : Type*} {P : Finset θ} {V : Finset α} {E : Finset η} {t : η→θ} {f : η→Fin 3→α}

/-- Swapping slots changes none of the assumptions on a true family. -/
def RealHost.permute (H : RealHost P V E t f) (σ : Equiv.Perm (Fin 3)) :
    RealHost P V E t (fun e j => f e (σ j)) :=
  { H with
    site_in := fun e he j => H.site_in e he (σ j)
    site_mem := fun e he j => H.site_mem e he (σ j)
    sep := fun e he e' he' j => H.sep e he e' he' (σ j)
    inj := fun e he => (H.inj e he).comp σ.injective
    line := fun e he => by
      have hs : Set.range (fun j => H.site (f e (σ j)))=Set.range (fun j => H.site (f e j)) := by
        ext z; exact ⟨fun ⟨i,hi⟩ => ⟨σ i,hi⟩,fun ⟨i,hi⟩ => ⟨σ.symm i,by simpa using hi⟩⟩
      simpa only [hs] using H.line e he
    pair := fun j => H.pair (σ j)
    pair' := fun i j hij => H.pair' (σ i) (σ j) (σ.injective.ne hij) }

/-- A primary-labelled repeated template supplies the common finite obstruction
at its actual size. There is no upper bound on the original ambient catalogue. -/
theorem of_copies {K n s c : ℕ} (hs : 0<s) (Z : Finset θ) (T : Finset (θ × (Fin 3 → Fin c)))
    (H : RealHost P V E t f) (C : Copies s T E t f) (hz : ∀w∈T,w.1∈Z) (hZ : Z⊆P)
    (hzn : Z.card≤n) (hcn : c≤n) (hd : n^2≤K*T.card) : Nonempty (Sample K n s) := by
  classical
  let U := {p : Fin c // Used T p}
  let a (w : T) := H.tag w.val.1
  let r (w : T) := feature T w.prop
  let tag (e) := H.tag (t e)
  let site (e j) := H.site (f e j)
  have einj : ∀e∈E,∀e'∈E,∀j j',f e j=f e' j' ↔ site e j=site e' j' := by
    intro e he e' he' j j'
    exact ⟨congrArg H.site,H.site_on (H.site_in _ he _) (H.site_in _ he' _)⟩
  obtain ⟨C'⟩ := C.recode site einj
  have occ (p : U) : ∃ w:T,∃ j,r w j=p := by
    obtain ⟨w,hw,j,hj⟩ := p.prop
    exact ⟨⟨w,hw⟩,j,Subtype.ext hj⟩
  have dec (c' : Fin s) (w:T) : ∃e∈E,tag e=a w ∧ ∀ j,site e j = C'.label (c',r w j) := by
    obtain ⟨e,he,ht,hf⟩ := C'.realizes c' w w.prop
    exact ⟨e,he,congrArg H.tag ht,hf⟩
  have hid : Function.Injective (fun w : T => (a w,r w)) := by
    intro w b he
    refine Subtype.ext (Prod.ext (H.tag_on (hZ (hz _ w.prop)) (hZ (hz _ b.prop)) (congrArg Prod.fst he)) (funext fun j => ?_))
    exact congrArg (fun p : ℝ² × (Fin 3→U) => (p.2 j).val) he
  have hstat (j : Fin 3) : Set.InjOn (fun e => (tag e,site e j)) (↑E) := by
    intro e he d hd hh
    exact H.pair j he hd (Prod.ext (H.tag_on (H.tag_in e he) (H.tag_in d hd) (congrArg Prod.fst hh))
      ((einj e he d hd j j).mpr (congrArg Prod.snd hh)))
  have hmov (j l : Fin 3) (hjl : j≠l) : Set.InjOn (fun e => (site e j,site e l)) (↑E) := by
    intro e he d hd hh
    exact H.pair' j l hjl he hd (Prod.ext ((einj e he d hd j j).mpr (congrArg Prod.fst hh))
      ((einj e he d hd l l).mpr (congrArg Prod.snd hh)))
  have h3 : ∀e∈E, Function.Injective (site e) := fun e he j l hjl => H.inj e he ((einj e he e he j l).mpr hjl)
  have D := frame_of_realizes hs E tag site a r C'.label H.actual occ dec hid hstat hmov
    H.cap H.tag_mem H.site_mem H.sep h3 H.line
  have ha : univ.image a ⊆ Z.image H.tag := by
    intro p hp
    obtain ⟨w,-,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (hz _ w.prop)
  exact D.sample a r C'.label H.actual (((card_le_card ha).trans card_image_le).trans hzn)
    ((show Fintype.card U≤c by simpa [U] using Fintype.card_le_of_injective (fun p : U => p.val) Subtype.val_injective).trans hcn)
    (by simpa only [Fintype.card_coe] using hd)

/-- Uniform implication from the true no-multicopy obstruction to exclusion of
positive density in any exact one-carrier secondary model. -/
theorem Sparse.no_carrier (h : Sparse) {d : ℕ} (hd : 0<d) : ∃ N : ℕ,
    ∀ {θ α η : Type*} (P : Finset θ) (V : Finset α) (E : Finset η) (t : η→θ) (f : η→Fin 3→α),
      ∀{n : ℕ}, N≤n → P.card≤n → V.card≤n → n^2≤d*E.card → RealHost P V E t f →
      ∀ A : Carrier E t f, ¬Set.InjOn A.coord (↑P) := by
  classical
  obtain ⟨a,l,b,hh⟩ := carrier_bundle hd
  let size := a+l+1
  let K := size^2*(b+1)
  have hs : 0<size := Nat.succ_pos _
  obtain ⟨n₀,hno⟩ := h K (show 0<K by dsimp [K]; positivity)
  let k := n₀+1
  have hk : 0<k := Nat.succ_pos _
  obtain ⟨N,hN⟩ := hh k k hk hk
  use N
  intro θ α η P V E t f n hn hp hv hE H A hi
  obtain ⟨Z,σ,T,hZ,hz,ht,hcard,⟨C⟩⟩ := hN P V E t f hn hp hv hE H.tag_in H.site_in H.pair H.pair' A hi
  have hsz : n₀ ≤ size*k := (show n₀≤k by omega).trans (Nat.le_mul_of_pos_left k hs)
  refine (hno (size*k) k hsz (by omega)).false (Classical.choice ?_)
  refine of_copies hk Z T (H.permute σ) C ht hZ ?_ ?_ ?_
  · rw [hz]; dsimp only [size]; nlinarith
  · dsimp only [size]; nlinarith
  · have hh := Nat.mul_le_mul_left (size^2) hcard
    dsimp [K]
    rw [mul_pow]
    nlinarith

end Erdos101.FinitePictures25

#print axioms Erdos101.FinitePictures25.of_copies
#print axioms Erdos101.FinitePictures25.Sparse.no_carrier

import Submission.Upper.BatchFlower

/-! # Classification of free components of a light flower

`Segment` is an injective ordered path of the specified length (in edges).
`Light` tests *all* the represented short subpaths, not just full core links.
The geometry lemma does not require uniform degrees, a path core, or that all
the hubs of the batch become free together.
-/

namespace Erdos571.Batch

open Finset SimpleGraph

variable {R V I L : Type*} {J : SimpleGraph R} {G : SimpleGraph V} {n k : ℕ}

/-- A simple path indexed by its `n+1` vertices. There are no extra parameters
for positions outside the path. -/
structure Segment (G : SimpleGraph V) (n : ℕ) where
  vertex : Fin (n + 1) ↪ V
  edge : ∀ i : Fin n, G.Adj (vertex i.castSucc) (vertex i.succ)

namespace Segment

/-- Index by distance from the start, stopping at the last vertex. -/
def get (p : Segment J n) (a : ℕ) : R := p.vertex ⟨min a n, by omega⟩

theorem inj {p : Segment J n} {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (he : p.get a = p.get b) : a = b := by
  simpa [min_eq_left ha, min_eq_left hb] using congrArg Fin.val (p.vertex.injective he)

theorem adj (p : Segment J n) {a : ℕ} (ha : a < n) : J.Adj (p.get a) (p.get (a + 1)) := by
  simpa [get, min_eq_left ha.le, min_eq_left (Nat.succ_le_of_lt ha)] using p.edge ⟨a,ha⟩

def ofSeq (f : ℕ → R) (inj : ∀ a ≤ n, ∀ b ≤ n, f a = f b → a = b)
    (step : ∀ a < n, J.Adj (f a) (f (a+1))) : Segment J n where
  vertex := ⟨fun i ↦ f i, fun i j h ↦ Fin.ext (inj i (by omega) j (by omega) h)⟩
  edge i := step i i.isLt

@[simp] theorem get_ofSeq {f : ℕ → R} {inj step} {a : ℕ} (ha : a ≤ n) :
    (ofSeq (J := J) (n := n) f inj step).get a = f a := by
  change f (min a n) = f a
  rw [min_eq_left ha]

/-- Slicing a physical subpath preserves simplicity. -/
def slice (p : Segment J n) (a m : ℕ) (h : a + m ≤ n) : Segment J m :=
  ofSeq (fun j ↦ p.get (a+j))
    (fun i hi j hj he ↦ by have := inj (by omega : a+i ≤ n) (by omega : a+j ≤ n) he; omega)
    (fun j hj ↦ p.adj (by omega))

@[simp] theorem get_slice (p : Segment J n) {a m j : ℕ} {h : a + m ≤ n} (hj : j ≤ m) :
    (p.slice a m h).get j = p.get (a+j) := get_ofSeq hj

/-- Prepend a fresh short leaf. -/
def prepend (p : Segment J n) (x : R) (e : J.Adj x (p.get 0))
    (fresh : ∀ a ≤ n, x ≠ p.get a) : Segment J (n + 1) :=
  ofSeq (fun a ↦ match a with | 0 => x | j+1 => p.get j)
    (by
      rintro (_ | a) ha (_ | b) hb h
      · rfl
      · exact (fresh b (by omega) h).elim
      · exact (fresh a (by omega) h.symm).elim
      · exact congrArg Nat.succ (inj (by omega) (by omega) h))
    (by rintro (_ | j) hj; exact e; exact p.adj (by omega))

@[simp] theorem get_prepend_zero {p : Segment J n} {x e fresh} :
    (p.prepend x e fresh).get 0 = x := get_ofSeq (Nat.zero_le _)

@[simp] theorem get_prepend_succ {p : Segment J n} {x e fresh} {i : ℕ} (hi : i ≤ n) :
    (p.prepend x e fresh).get (i+1) = p.get i := get_ofSeq (by omega)

/-- A path transported by an injective graph homomorphism. -/
def map (p : Segment J n) (f : R → V) (inj : Function.Injective f)
    (hom : ∀ ⦃x y⦄, J.Adj x y → G.Adj (f x) (f y)) : Segment G n where
  vertex := p.vertex.trans ⟨f,inj⟩
  edge i := hom (p.edge i)

@[simp] theorem get_map {p : Segment J n} {f inj hom} (a : ℕ) :
    (p.map (G := G) f inj hom).get a = f (p.get a) := rfl

/-- Interface from mathlib simple walks, in their original order. -/
def ofWalk {x y : R} (w : J.Walk x y) (hw : w.IsPath) : Segment J w.length :=
  ofSeq w.getVert (fun _ hi _ hj h ↦ hw.getVert_injOn hi hj h)
    (fun _ hi ↦ w.adj_getVert_succ hi)

end Segment

/-- `s` internally vertex-disjoint simple length-`n` paths between specified ends.
The two internal indices in the collision test can be different. -/
def RichEnds (G : SimpleGraph V) (n s : ℕ) (x y : V) : Prop :=
  ∃ path : Fin s → Segment G n,
    (∀ i, (path i).get 0 = x ∧ (path i).get n = y) ∧
    ∀ i j, i ≠ j → ∀ a, 0 < a → a < n → ∀ b, 0 < b → b < n →
      (path i).get a ≠ (path j).get b

/-- Lightness only of the specified original drawing on the represented graph. -/
def Light (J : SimpleGraph R) (G : SimpleGraph V) (k s : ℕ) (f : R → V) : Prop :=
  ∀ n, 2 ≤ n → n ≤ k → ∀ p : Segment J n, ¬RichEnds G n s (f (p.get 0)) (f (p.get n))

/-- The short-path convexity property of pinned positions. -/
def PinClosed (J : SimpleGraph R) (roles : Finset R) (k : ℕ) (fixed : R → Prop) : Prop :=
  ∀ n, n ≤ k → ∀ p : Segment J n, (∀ a ≤ n, p.get a ∈ roles) →
    fixed (p.get 0) → fixed (p.get n) → ∀ a ≤ n, fixed (p.get a)

/-- A fixed--free--fixed run gives genuinely rich ends. Splitting at internal
pins then proves that every short path between pins consists entirely of pins.
Only the distinguished original `i₀` needs to be light in this lemma. -/
theorem pinClosed_of_light {S : Finset I} {roles : Finset R} {val : I → R → V} {s : ℕ}
    (typed : TypedOn S val) (hf : Sunflower (support roles val) S)
    (hom : ∀ i ∈ S, ∀ ⦃x y⦄, J.Adj x y → G.Adj (val i x) (val i y))
    {i₀ : I} (hi₀ : i₀ ∈ S) (light : Light J G k s (val i₀)) (hs : s ≤ S.card) :
    PinClosed J roles k (Pinned S val) := by
  classical
  obtain ⟨rows : Fin s ↪ I, hrows⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin s) (s := S) (by simpa using hs)
  have memRow (j : Fin s) : rows j ∈ S := hrows ⟨j,rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnk p hroles h0 hn a ha
    by_cases hmid : ∃ j, 0 < j ∧ j < n ∧ Pinned S val (p.get j)
    · obtain ⟨j,hj,hjn,hpin⟩ := hmid
      by_cases haj : a ≤ j
      · let q := p.slice 0 j (by omega)
        have eq (b : ℕ) (hb : b ≤ j) : q.get b = p.get b := by simp [q,hb]
        rw [← eq a haj]
        apply ih j hjn (by omega) q _ _ _ a haj
        · intro b hb; rw [eq b hb]; exact hroles _ (by omega)
        · rwa [eq _ (by omega)]
        · rwa [eq _ le_rfl]
      · let q := p.slice j (n-j) (by omega)
        have eq (b : ℕ) (hb : b ≤ n-j) : q.get b = p.get (j+b) := Segment.get_slice p hb
        have he : q.get (a-j) = p.get a := by rw [eq _ (by omega), Nat.add_sub_of_le (by omega)]
        rw [← he]
        apply ih (n-j) (by omega) (by omega) q _ _ _ (a-j) (by omega)
        · intro b hb; rw [eq b hb]; exact hroles _ (by omega)
        · simpa [eq _ (Nat.zero_le _)] using hpin
        · simpa [eq _ le_rfl, Nat.add_sub_of_le hjn.le] using hn
    · by_cases ha0 : a = 0
      · simpa [ha0] using h0
      by_cases han : a = n
      · simpa [han] using hn
      exfalso
      apply light n (by omega) hnk p
      let paths (i : Fin s) := p.map (val (rows i))
        (fun _ _ he ↦ typed (memRow i) (memRow i) he) (hom _ (memRow i))
      refine ⟨paths, fun i ↦ ⟨h0 _ (memRow i) _ hi₀, hn _ (memRow i) _ hi₀⟩, ?_⟩
      intro i j hij b hb hbn c hc hcn he
      change val (rows i) (p.get b) = val (rows j) (p.get c) at he
      obtain rfl : b = c := Segment.inj hbn.le hcn.le (typed (memRow i) (memRow j) he)
      have hfree : ¬Pinned S val (p.get b) := fun hh ↦ hmid ⟨_,hb,hbn,hh⟩
      have hinj := (pinned_or_injOn typed hf (hroles b hbn.le)).resolve_left hfree
      exact hij (rows.injective (hinj (memRow i) (memRow j) he))

open Classical in
/-- Between fixed ends, a represented light path has bounded image multiplicity.
For distinct typed traces take `E = 1`; for originals use the multiplicity of
a specified trace. This is the bounded, not `D`-cost, treatment of a missed arm. -/
theorem fixed_trace_card_le {A : Finset I} {val : I → R → V} (p : Segment J n)
    {roles : Finset R} (roles_eq : ∀ r, r ∈ roles ↔ ∃ a ≤ n, p.get a = r)
    (typed : TypedOn A val) (hom : ∀ i ∈ A, ∀ ⦃x y⦄, J.Adj x y → G.Adj (val i x) (val i y))
    {s E : ℕ} (light : ∀ i ∈ A, Light J G n s (val i))
    (start : Pinned A val (p.get 0)) (stop : Pinned A val (p.get n))
    (mult : ∀ t, (A.filter fun i ↦ support roles val i = t).card ≤ E) :
    A.card ≤ flowerCost (max 2 s) roles.card * E := by
  classical
  by_contra! h
  obtain ⟨S,hS,hP,hf⟩ := exists_sunflower A _ _ _ E (fun i hi ↦ support_card typed roles hi) mult h
  have h2 : 1 < S.card := lt_of_lt_of_le (by omega : 1 < max 2 s) hP
  obtain ⟨r, hr, hfree⟩ := exists_unpinned hf h2
  obtain ⟨a, ha, rfl⟩ := (roles_eq r).mp hr
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  apply hfree
  apply pinClosed_of_light (fun _ hx _ hy _ _ he ↦ typed (hS hx) (hS hy) he) hf
    (fun j hj ↦ hom j (hS hj)) hi (light _ (hS hi)) ((le_max_right ..).trans hP)
    n le_rfl p (fun b hb ↦ (roles_eq _).mpr ⟨b,hb,rfl⟩)
    (fun j hj l hl ↦ start j (hS hj) l (hS hl)) (fun j hj l hl ↦ stop j (hS hj) l (hS hl)) _ ha

/-- A represented batch. `L` indexes *outgoing* incident links: a hub--hub
link occurs in both directions. Prescribed roots are given, not inferred from
vertex degrees. Switches can already have been made in this representation. -/
structure Shape (J : SimpleGraph R) (L : Type*) (k : ℕ) where
  roles : Finset R
  hubs : Finset R
  roots : Set R
  short : R → R
  arm : L → Segment J k
  hub_role : hubs ⊆ roles
  short_root : ∀ h ∈ hubs, short h ∈ roots
  short_role : ∀ h ∈ hubs, short h ∈ roles
  short_edge : ∀ h ∈ hubs, J.Adj (short h) h
  arm_role : ∀ l a, a ≤ k → (arm l).get a ∈ roles
  arm_src : ∀ l, (arm l).get 0 ∈ hubs
  arm_dst : ∀ l, (arm l).get k ∈ hubs ∨ (arm l).get k ∈ roots
  reverse_incidence : ∀ l, (arm l).get k ∈ hubs → ∃ l', ∀ a ≤ k, (arm l').get a = (arm l).get (k-a)
  fresh_short : ∀ l a, a ≤ k → short ((arm l).get 0) ≠ (arm l).get a
  cover : ∀ r ∈ roles, r ∈ roots ∨ r ∈ hubs ∨ ∃ l a, a ≤ k ∧ (arm l).get a = r

namespace Shape

variable (D : Shape J L k)

/-- Adjacency in the unsplit represented core, oriented from a hub. -/
def Next (h g : R) : Prop := ∃ l, (D.arm l).get 0 = h ∧ (D.arm l).get k = g

/-- Reachability in free hubs, not in the host graph. -/
def FreeStep (fixed : R → Prop) (h g : R) : Prop := D.Next h g ∧ g ∈ D.hubs ∧ ¬fixed g

/-- Precisely the free positions needed for the private part of this piece. -/
def Private (C : Finset R) (r : R) : Prop := r ∈ C ∨
  ∃ l, (D.arm l).get 0 ∈ C ∧ ∃ a, 0 < a ∧ a < k ∧ (D.arm l).get a = r

theorem private_role {C : Finset R} (hC : C ⊆ D.hubs) {r : R} (hp : D.Private C r) : r ∈ D.roles := by
  rcases hp with h | ⟨l,-,a,-,ha,rfl⟩
  · exact D.hub_role (hC h)
  · exact D.arm_role l a ha.le

/-- The fixed labels of the piece: its shorts and all its outside stops. -/
def Boundary (C : Finset R) (r : R) : Prop := (∃ h ∈ C, D.short h = r) ∨
  (∃ h ∈ C, D.Next h r ∧ r ∉ C)

/-- An entire nonempty component of the free hubs and its pin/avoidance data. -/
structure Resolved (fixed : R → Prop) (C : Finset R) : Prop where
  nonempty : C.Nonempty
  hubs : C ⊆ D.hubs
  component : ∃ seed ∈ C, ∀ h, h ∈ C ↔ Relation.ReflTransGen (D.FreeStep fixed) seed h
  private_free : ∀ r, D.Private C r → ¬fixed r
  boundary_fixed : ∀ r, D.Boundary C r → fixed r

/-- The host-independent choices requiring a legal layout: nonempty and
connected *inside the chosen hub set*. No layout for a disconnected colour
is required of a cut strategy. -/
structure Eligible (C : Finset R) : Prop where
  nonempty : C.Nonempty
  hubs : C ⊆ D.hubs
  connected : ∃ seed ∈ C, ∀ h ∈ C,
    Relation.ReflTransGen (fun x y ↦ x ∈ C ∧ y ∈ C ∧ D.Next x y) seed h

theorem Resolved.eligible {fixed : R → Prop} {C : Finset R} (res : D.Resolved fixed C) : D.Eligible C := by
  obtain ⟨seed,hs,spec⟩ := res.component
  refine ⟨res.nonempty,res.hubs,seed,hs,?_⟩
  intro h hh
  have reach := (spec h).mp hh
  clear hh
  induction reach with
  | refl => exact .refl
  | tail prev edge ih => exact ih.tail ⟨(spec _).mpr prev,(spec _).mpr (prev.tail edge),edge.1⟩

/-- Geometry of a batch with no short fixed--free--fixed run. The proof finds
a free hub, proves the whole interior of every outgoing arm there is free
(using its *short*), and stops exactly at fixed endpoints. -/
theorem resolve {fixed : R → Prop} (closed : PinClosed J D.roles k fixed)
    (root : ∀ r ∈ D.roots, fixed r) (free : ∃ r ∈ D.roles, ¬fixed r) :
    ∃ C : Finset R, D.Resolved fixed C := by
  classical
  have hub : ∃ h ∈ D.hubs, ¬fixed h := by
    by_contra! hall
    obtain ⟨r,hr,hfr⟩ := free
    apply hfr
    rcases D.cover r hr with h | h | ⟨l,a,ha,rfl⟩
    · exact root _ h
    · exact hall _ h
    · exact closed k le_rfl _ (D.arm_role l) (hall _ (D.arm_src l))
        ((D.arm_dst l).elim (hall _) (root _)) a ha
  have interior (l : L) (hs : ¬fixed ((D.arm l).get 0)) (a : ℕ) (ha : a < k) :
      ¬fixed ((D.arm l).get a) := by
    intro hp
    let p := D.arm l
    let x := D.short (p.get 0)
    let q := p.prepend x (D.short_edge _ (D.arm_src l)) (D.fresh_short l)
    let u := q.slice 0 (a+1) (by omega)
    have hstart : u.get 0 = x := by simp [u,q]
    have hsucc {j : ℕ} (hj : j ≤ a) : u.get (j+1) = p.get j := by simp [u,q,hj,show j ≤ k by omega]
    apply hs
    rw [← hsucc (Nat.zero_le a)]
    apply closed (a+1) (by omega) u _ _ _ 1 (by omega)
    · rintro (_ | j) hj
      · rw [hstart]; exact D.short_role _ (D.arm_src l)
      · rw [hsucc (by omega)]; exact D.arm_role _ _ (by omega)
    · rw [hstart]; exact root _ (D.short_root _ (D.arm_src l))
    · rwa [hsucc le_rfl]
  obtain ⟨seed,hseed,hfree⟩ := hub
  let reach := Relation.ReflTransGen (D.FreeStep fixed) seed
  let C := D.hubs.filter reach
  have last {h} (hh : reach h) : h ∈ D.hubs ∧ ¬fixed h := by
    cases hh with
    | refl => exact ⟨hseed,hfree⟩
    | tail _ e => exact e.2
  have spec h : h ∈ C ↔ reach h := ⟨fun h ↦ (mem_filter.mp h).2,
    fun h ↦ mem_filter.mpr ⟨(last h).1,h⟩⟩
  have hsC : seed ∈ C := (spec _).mpr .refl
  refine ⟨C, ⟨_, hsC⟩, filter_subset .., ⟨seed,hsC,spec⟩, ?_, ?_⟩
  · rintro r (h | ⟨l,hl,a,-,ha,rfl⟩)
    · exact (last ((spec _).mp h)).2
    · exact interior l (last ((spec _).mp hl)).2 a ha
  · rintro r (⟨h,hh,rfl⟩ | ⟨h,hh,⟨l,hl,rfl⟩,hout⟩)
    · exact root _ (D.short_root _ (mem_filter.mp hh).1)
    · by_contra hfree
      apply hout
      apply (spec _).mpr
      exact ((spec _).mp hh).tail ⟨⟨l,hl,rfl⟩,(D.arm_dst l).resolve_right (fun h ↦ hfree (root _ h)),hfree⟩

/-- A flower through *this* original row, resolving the prescribed choice of
component. `A` here is one bin, so all the old witnesses stay in that bin. -/
def Witness (A : Finset I) (val : I → R → V) (P : ℕ) (i : I) (C : Finset R) : Prop :=
  ∃ S ⊆ A, i ∈ S ∧ P ≤ S.card ∧ Sunflower (support D.roles val) S ∧ D.Resolved (Pinned S val) C

theorem resolve_through {A : Finset I} {val : I → R → V} {P s : ℕ} {i : I}
    (typed : TypedOn A val) (hom : ∀ j ∈ A, ∀ ⦃x y⦄, J.Adj x y → G.Adj (val j x) (val j y))
    (root : ∀ r ∈ D.roots, Pinned A val r) (light : Light J G k s (val i))
    (hs : s ≤ P) (htwo : 2 ≤ P) (flower : Through A (support D.roles val) P i) :
    ∃ C ⊆ D.hubs, D.Witness A val P i C := by
  obtain ⟨S,hS,hi,hP,hf⟩ := flower
  have cl := pinClosed_of_light (fun _ ha _ hb _ _ he ↦ typed (hS ha) (hS hb) he) hf
    (fun j hj ↦ hom j (hS hj)) hi light (hs.trans hP)
  obtain ⟨C,hC⟩ := D.resolve cl (fun r hr a ha b hb ↦ root r hr a (hS ha) b (hS hb))
    (exists_unpinned hf (by omega))
  exact ⟨C,hC.hubs,S,hS,hi,hP,hf,hC⟩

open Classical in
/-- The uniform positive-fraction batch classification, with exact finite
threshold (`2^#hubs` possible colours). No giant clean packing of the entire
batch is postulated. Each surviving row has its own witnesses through it. -/
theorem uniform_resolved {B : Type*} (A : Finset I) (key : I → B) (val : I → R → V)
    (s P E q : ℕ) (typed : TypedOn A val)
    (hom : ∀ i ∈ A, ∀ ⦃x y⦄, J.Adj x y → G.Adj (val i x) (val i y))
    (root : ∀ b r, r ∈ D.roots → Pinned (binAt A key b) val r)
    (light : ∀ i ∈ A, Light J G k s (val i)) (hs : s ≤ P) (htwo : 2 ≤ P)
    (mult : ∀ b t, ((binAt A key b).filter fun i ↦ support D.roles val i = t).card ≤ E)
    (large : (A.image key).card * (flowerCost P D.roles.card * E) + 2 ^ D.hubs.card * q < A.card) :
    ∃ C ⊆ D.hubs, C.Nonempty ∧ q < (A.filter fun i ↦ D.Witness (binAt A key (key i)) val P i C).card := by
  classical
  have memBin {b : B} {i} (hi : i ∈ binAt A key b) : i ∈ A := (mem_filter.mp hi).1
  obtain ⟨C,hC,hq⟩ := uniform_through A key (support D.roles val) D.roles.card P E q D.hubs.powerset
    (fun i C ↦ D.Witness (binAt A key (key i)) val P i C)
    (fun i hi ↦ support_card typed D.roles hi) mult (fun i hi flower ↦ by
      obtain ⟨C,hC,hw⟩ := D.resolve_through (fun _ ha _ hb _ _ he ↦ typed (memBin ha) (memBin hb) he)
        (fun j hj ↦ hom j (memBin hj)) (root (key i)) (light i hi) hs htwo flower
      exact ⟨C,mem_powerset.mpr hC,hw⟩) (by simpa using large)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le q |>.trans_lt hq)
  obtain ⟨_,_,_,_,_,res⟩ := (mem_filter.mp hi).2
  exact ⟨C,mem_powerset.mp hC,res.nonempty,hq⟩

end Shape

end Erdos571.Batch

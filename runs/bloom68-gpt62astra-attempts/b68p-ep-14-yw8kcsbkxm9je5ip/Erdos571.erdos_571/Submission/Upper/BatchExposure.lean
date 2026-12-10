import Submission.Upper.BatchInput

/-! # Exposure costs of a batch cut

An exposure script may start a new tree, extend from a known vertex by one
edge, or read an entire light path with both ends already known. The general
image bound counts bin keys as well as originals in a bin/image fibre. Thus a
disconnected cap forest is charged a host-vertex factor **per start**, while
a missing light link is not charged a degree for its last internal vertex.
-/

namespace Erdos571.Batch

open Finset SimpleGraph

variable {R I V B : Type*} {F : SimpleGraph R} {G : SimpleGraph V}

/-- Typed supports are lossless encodings of the indicated coordinates. -/
theorem eq_on_of_support_eq {A : Finset I} {val : I → R → V} (typed : TypedOn A val) {i j : I}
    (hi : i ∈ A) (hj : j ∈ A) {roles : Finset R} (eq : support roles val i = support roles val j)
    {r : R} (hr : r ∈ roles) : val i r = val j r := by
  classical
  have h : val i r ∈ support roles val j := eq ▸ mem_image_of_mem _ hr
  obtain ⟨u,-,hu⟩ := mem_image.mp h
  obtain rfl : u = r := typed hj hi hu
  exact hu.symm

open Classical in
/-- Counting *distinct ordered path traces*, even with arbitrarily many
original witnesses of each. No full-row extension bound enters this cost. -/
theorem light_trace_image_le {A : Finset I} {val : I → R → V} {n s : ℕ} (p : Segment F n)
    (typed : TypedOn A val) (hom : ∀ i ∈ A, ∀ ⦃x y⦄, F.Adj x y → G.Adj (val i x) (val i y))
    (light : ∀ i ∈ A, Light F G n s (val i)) (left : Pinned A val (p.get 0)) (right : Pinned A val (p.get n)) :
    (A.image (trace p val)).card ≤ flowerCost (max 2 s) (n+1) := by
  classical
  let f := trace p val
  obtain ⟨Z,hZA,inj,eq⟩ := exists_subset_injOn_image_eq_of_surjOn (A : Set I) (A.image f) (f := f)
    (by simpa using Set.surjOn_image f (A : Set I))
  let roles := univ.image p.vertex
  have hr : ∀ r, r ∈ roles ↔ ∃ a ≤ n, p.get a = r := by
    intro r
    constructor
    · intro h; obtain ⟨a,-,rfl⟩ := mem_image.mp h
      exact ⟨a,by omega,by simp [Segment.get, min_eq_left (show a.val ≤ n by omega)]⟩
    · rintro ⟨a,ha,rfl⟩; exact mem_image_of_mem _ (mem_univ _)
  have hm (img : Finset V) : (Z.filter fun i ↦ support roles val i = img).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨him,hei⟩ := mem_filter.mp hi
    obtain ⟨hjm,hej⟩ := mem_filter.mp hj
    apply inj him hjm
    exact funext fun a ↦ eq_on_of_support_eq typed (hZA him) (hZA hjm) (hei.trans hej.symm)
      (mem_image_of_mem p.vertex (mem_univ a))
  change (A.image f).card ≤ _
  rw [← eq, card_image_of_injOn inj]
  have h := fixed_trace_card_le (A := Z) p hr (fun _ hi _ hj _ _ he ↦ typed (hZA hi) (hZA hj) he)
    (fun i hi ↦ hom i (hZA hi)) (fun i hi ↦ light i (hZA hi))
    (fun i hi j hj ↦ left i (hZA hi) j (hZA hj)) (fun i hi j hj ↦ right i (hZA hi) j (hZA hj)) hm
  simpa [roles, card_image_of_injective _ p.vertex.injective] using h

/-- Instructions for reading part of a finite original row. Each instruction
has its own value type (in particular a link reads a whole ordered tuple). -/
inductive Read (F : SimpleGraph R) where
  | start (r : R)
  | edge (parent r : R) (adj : F.Adj parent r)
  | link (n : ℕ) (p : Segment F n)

namespace Read

/-- Coordinates whose values must already be known when the action is taken. -/
def need : Read F → Set R
  | .start _ => ∅
  | .edge a _ _ => {a}
  | .link n p => {p.get 0, p.get n}

/-- Coordinates learned by this action. -/
def learn : Read F → Set R
  | .start r | .edge _ r _ => {r}
  | .link _ p => Set.range p.vertex

def Value (V : Type*) : Read F → Type _
  | .start _ | .edge .. => V
  | .link n _ => Fin (n+1) → V

def value (val : I → R → V) : (a : Read F) → I → a.Value V
  | .start r | .edge _ r _ => (val · r)
  | .link _ p => trace p val

/-- `N` host vertices, maximum degree `D`, light cutoff `s`. -/
def cost (N D s : ℕ) : Read F → ℕ
  | .start _ => N
  | .edge .. => D
  | .link n _ => flowerCost (max 2 s) (n+1)

theorem value_eq {val : I → R → V} {i j : I} (a : Read F) (h : a.value val i = a.value val j) :
    ∀ r ∈ a.learn, val i r = val j r := by
  cases a with
  | start r | edge _ r _ => rintro _ ⟨⟩; exact h
  | link n p => rintro _ ⟨b,rfl⟩; exact congrFun h b

private theorem image_card_congr_decEq {Y : Type*} (A : Finset I) (f : I → Y) (u v : DecidableEq Y) :
    (@Finset.image I Y u f A).card = (@Finset.image I Y v f A).card := by rw [Subsingleton.elim u v]

open Classical in
/-- Reading a single action with its prerequisites pinned. Path hypotheses
are needed only for the `link` instruction, hence are vacuous for ordinary
forest exposure even before the light filter. -/
theorem image_le [Fintype V] [DecidableRel G.Adj] {A : Finset I} {val : I → R → V} (D s : ℕ)
    (deg : ∀ v, G.degree v ≤ D) (hom : ∀ i ∈ A, ∀ ⦃x y⦄, F.Adj x y → G.Adj (val i x) (val i y))
    (a : Read F) (known : ∀ r ∈ a.need, Pinned A val r)
    (path : ∀ n p, a = .link n p → TypedOn A val ∧ ∀ i ∈ A, Light F G n s (val i)) :
    (A.image (a.value val)).card ≤ a.cost (Fintype.card V) D s := by
  classical
  cases a with
  | start r => exact card_le_univ (α := V) _
  | edge u r e =>
    by_cases hA : A.Nonempty
    · obtain ⟨i,hi⟩ := hA
      have pin := known u (Set.mem_singleton u)
      refine (card_le_card (t := G.neighborFinset (val i u)) ?_).trans (deg _)
      rintro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      apply (G.mem_neighborFinset _ _).mpr
      rw [pin i hi j hj]; exact hom j hj e
    · simp [not_nonempty_iff_eq_empty.mp hA]
  | link n p =>
    obtain ⟨typed,light⟩ := path n p rfl
    convert! light_trace_image_le p typed hom light (known _ (Set.mem_insert ..))
      (known _ (Set.mem_insert_of_mem _ rfl)) using 1
    exact image_card_congr_decEq A (trace p val) _ _

/-- All required parents/endpoints precede the action reading from them. -/
def Legal (known : Set R) : List (Read F) → Prop
  | [] => True
  | a :: rest => a.need ⊆ known ∧ Legal (known ∪ a.learn) rest

def finalRoles (known : Set R) : List (Read F) → Set R
  | [] => known
  | a :: rest => finalRoles (known ∪ a.learn) rest

open Classical in
/-- Counts distinct keys determined by the exposed roles. Use a cap/root key
for counting bins; use `key = id` to count all full originals in a specified
bin and batch-image fibre. Any number of caps may have independent starts. -/
theorem script_bound [Fintype V] [DecidableRel G.Adj] (A : Finset I) (key : I → B) (val : I → R → V)
    (D s : ℕ) (deg : ∀ v, G.degree v ≤ D) (hom : ∀ i ∈ A, ∀ ⦃x y⦄, F.Adj x y → G.Adj (val i x) (val i y))
    (known : Set R) (fixed : ∀ r ∈ known, Pinned A val r) (script : List (Read F)) (legal : Legal known script)
    (path : ∀ n p, .link n p ∈ script → TypedOn A val ∧ ∀ i ∈ A, Light F G n s (val i))
    (decode : ∀ i ∈ A, ∀ j ∈ A, (∀ r ∈ finalRoles known script, val i r = val j r) → key i = key j) :
    (A.image key).card ≤ (script.map (cost (Fintype.card V) D s)).prod := by
  classical
  induction script generalizing A known with
  | nil =>
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact decode i hi j hj (fun r hr ↦ fixed r hr i hi j hj)
  | cons a rest ih =>
    let f := a.value val
    let fiber (w : a.Value V) := A.filter fun i ↦ f i = w
    have hcost := image_le D s deg hom a (fun r hr ↦ fixed r (legal.1 hr))
      (fun n p he ↦ path n p (he ▸ List.mem_cons_self ..))
    have hfiber (w : a.Value V) : ((fiber w).image key).card ≤ (rest.map (cost (Fintype.card V) D s)).prod := by
      have inc : fiber w ⊆ A := filter_subset ..
      apply ih (fiber w) (fun i hi ↦ hom i (inc hi)) (known ∪ a.learn) _ legal.2 _
        (fun i hi j hj he ↦ decode i (inc hi) j (inc hj) he)
      · rintro r (hr | hr) i hi j hj
        · exact fixed r hr i (inc hi) j (inc hj)
        · exact value_eq a ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) r hr
      · intro n p hp
        obtain ⟨ty,lt⟩ := path n p (List.mem_cons_of_mem _ hp)
        exact ⟨fun _ hi _ hj _ _ he ↦ ty (inc hi) (inc hj) he,fun i hi ↦ lt i (inc hi)⟩
    have cov : A.image key ⊆ (A.image f).biUnion (fun w ↦ (fiber w).image key) := by
      rintro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨f i,mem_image_of_mem _ hi,mem_image_of_mem _ (mem_filter.mpr ⟨hi,rfl⟩)⟩
    exact (card_le_card cov).trans ((card_biUnion_le_card_mul _ _ _ (fun w _ ↦ hfiber w)).trans
      (Nat.mul_le_mul_right _ hcost))

/-- Inspect the multiplicative cost without unfolding the exposure proof. -/
def isStart : Read F → Bool | .start _ => true | _ => false
def isEdge : Read F → Bool | .edge .. => true | _ => false
def isLink : Read F → Bool | .link .. => true | _ => false

theorem uniform_cost (N D s k : ℕ) (script : List (Read F))
    (lengths : ∀ n p, .link n p ∈ script → n = k) :
    (script.map (cost N D s)).prod = N ^ script.countP isStart * D ^ script.countP isEdge *
      flowerCost (max 2 s) (k+1) ^ script.countP isLink := by
  induction script with
  | nil => simp
  | cons a rest ih =>
    have h := ih (fun n p hp ↦ lengths n p (List.mem_cons_of_mem _ hp))
    cases a with
    | start r => simp [cost,h,List.countP_cons,isStart,isEdge,isLink,pow_succ]; ring
    | edge u r e => simp [cost,h,List.countP_cons,isStart,isEdge,isLink,pow_succ]; ring
    | link n p =>
      obtain rfl := lengths n p (List.mem_cons_self ..)
      simp [cost,h,List.countP_cons,isStart,isEdge,isLink,pow_succ]; ring

/-- Once a nonempty set of roles has been exposed in a connected template,
a spanning exposure uses exactly one ordinary edge for each remaining role.
This does not require the initially known set to be connected. -/
theorem exists_edge_script [Fintype R] (conn : F.Preconnected) (S : Finset R) (hne : S.Nonempty) :
    ∃ l : List (Read F), Legal S l ∧ finalRoles S l = Set.univ ∧
      (∀ a ∈ l, a.isEdge = true) ∧ l.length = Fintype.card R - S.card := by
  classical
  generalize hn : Fintype.card R - S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h : S = univ
    · subst S; exact ⟨[],trivial,by simp [finalRoles],by simp,by simpa using hn⟩
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy⟩ : ∃ y, y ∉ S := by simpa only [eq_univ_iff_forall,not_forall] using h
    obtain ⟨p⟩ := conn x y
    obtain ⟨d,-,hin,hout⟩ := p.exists_boundary_dart S hx hy
    let step := Read.edge d.fst d.snd d.adj
    have eq : (S : Set R) ∪ step.learn = (insert d.snd S : Finset R) := by ext; simp [step,learn]
    have hi := card_insert_of_notMem (s := S) (a := d.snd) hout
    have hsmall := card_le_univ (insert d.snd S)
    obtain ⟨l,hl,full,edges,len⟩ := ih _ (by omega) (insert d.snd S) (insert_nonempty ..) rfl
    refine ⟨step::l,⟨Set.singleton_subset_iff.mpr hin,eq ▸ hl⟩,?_,?_,?_⟩
    · simpa only [finalRoles,eq] using full
    · intro a ha; rcases List.mem_cons.mp ha with rfl | ha; rfl; exact edges _ ha
    · simp only [List.length_cons,len]; omega

open Classical in
/-- The ordinary connected-extension count for any ordered path of length
`n` in a finite template, prior to typing or the light filter. `A` consists
of distinct labelled originals (or is indexed without repetition). -/
theorem trace_extensions [Fintype R] [Fintype V] [DecidableRel G.Adj]
    (conn : F.Preconnected) (A : Finset I) (val : I → R → V) (distinct : Set.InjOn val A)
    (D : ℕ) (deg : ∀ v, G.degree v ≤ D)
    (draw : ∀ i ∈ A, ∀ ⦃a b⦄, F.Adj a b → G.Adj (val i a) (val i b))
    {n : ℕ} (p : Segment F n) (w : Fin (n+1) → V) :
    (A.filter fun i ↦ trace p val i = w).card ≤ D^(Fintype.card R - (n+1)) := by
  classical
  let Z := A.filter fun i ↦ trace p val i = w
  let S := univ.image p.vertex
  have hc : S.card = n+1 := by simp [S,card_image_of_injective _ p.vertex.injective]
  obtain ⟨l,legal,full,edges,len⟩ := exists_edge_script conn S ⟨_,mem_image_of_mem _ (mem_univ (0 : Fin (n+1)))⟩
  have price : ∀ a ∈ l, a.cost (Fintype.card V) D 0 = D := by
    intro a ha; have := edges a ha; cases a <;> simp_all [cost,isEdge]
  have eq : (l.map (cost (Fintype.card V) D 0)).prod = D^l.length := by
    have := List.map_congr_left price
    rw [this]; simp
  have sub : Z ⊆ A := filter_subset ..
  have h := script_bound Z id val D 0 deg (fun i hi ↦ draw i (sub hi)) S
    (fun r hr i hi j hj ↦ by
      obtain ⟨v,-,rfl⟩ := mem_image.mp hr
      exact congrFun ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) v) l legal
    (fun _ _ h ↦ by simpa [isEdge] using edges _ h)
    (fun i hi j hj he ↦ distinct (sub hi) (sub hj) (funext fun r ↦ he r (full ▸ Set.mem_univ _)))
  simpa only [image_id,eq,len,hc] using h

end Read

end Erdos571.Batch

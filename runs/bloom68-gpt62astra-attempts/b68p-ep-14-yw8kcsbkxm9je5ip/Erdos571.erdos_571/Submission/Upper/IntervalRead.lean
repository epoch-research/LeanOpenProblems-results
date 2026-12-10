import Submission.Upper.BatchExposure

/-! # Small composable physical forest exposures for interval cuts

`Grows F S T` means that propagation by physical edges within `T` from `S`
covers `T`. `edges` constructs a legal exposure with exactly `#T-#S` edge
charges. No tree enumeration or bound on host embeddings is an input. -/

namespace Erdos571.Hub.Interval.Forest
open Finset SimpleGraph Erdos571.Batch
variable {R : Type*} {F : SimpleGraph R} {k : ℕ}

def Grows (F : SimpleGraph R) (S T : Finset R) : Prop := ∀ U : Set R, ↑S ⊆ U →
  (∀ x ∈ U, ∀ y ∈ T, F.Adj x y → y ∈ U) → ↑T ⊆ U

/-- A script with its combinatorial price in the three currencies. -/
structure Script (F : SimpleGraph R) (k : ℕ) (S T : Set R) (n d c : ℕ) where
  ops : List (Read F)
  legal : Read.Legal S ops
  covers : T ⊆ Read.finalRoles S ops
  length_eq : ∀ m p, .link m p ∈ ops → m = k
  price : ∀ N D s, (ops.map (Read.cost N D s)).prod = N^n * D^d * flowerCost (max 2 s) (k+1)^c

private theorem bigger {S T : Set R} (sub : S ⊆ T) (ops : List (Read F)) :
    (Read.Legal S ops → Read.Legal T ops) ∧ Read.finalRoles S ops ⊆ Read.finalRoles T ops := by
  induction ops generalizing S T with
  | nil => exact ⟨id,sub⟩
  | cons a rest ih =>
    obtain ⟨hl,hf⟩ := ih (Set.union_subset_union_left _ sub)
    exact ⟨fun h ↦ ⟨h.1.trans sub,hl h.2⟩,hf⟩

private theorem join (S : Set R) (p q : List (Read F)) :
    (Read.Legal S p → Read.Legal (Read.finalRoles S p) q → Read.Legal S (p++q)) ∧
    Read.finalRoles S (p++q) = Read.finalRoles (Read.finalRoles S p) q := by
  induction p generalizing S with
  | nil => exact ⟨fun _ h ↦ h,rfl⟩
  | cons a p ih => obtain ⟨hl,hf⟩ := ih (S ∪ a.learn); exact ⟨fun h g ↦ ⟨h.1,hl h.2 g⟩,hf⟩

namespace Script
variable {S T U : Set R} {n d c n' d' c' : ℕ}

def seq (p : Script F k S T n d c) (q : Script F k T U n' d' c') :
    Script F k S U (n+n') (d+d') (c+c') where
  ops := p.ops ++ q.ops
  legal := (join ..).1 p.legal ((bigger p.covers _).1 q.legal)
  covers := by rw [(join ..).2]; exact q.covers.trans (bigger p.covers _).2
  length_eq m b h := (List.mem_append.mp h).elim (p.length_eq m b) (q.length_eq m b)
  price N D s := by simp only [List.map_append,List.prod_append,p.price,q.price,pow_add]; ac_rfl

def adapt (p : Script F k S T n d c) {S' T' : Set R} (hS : S ⊆ S') (hT : T' ⊆ T) : Script F k S' T' n d c :=
  ⟨p.ops,(bigger hS _).1 p.legal,hT.trans (p.covers.trans (bigger hS _).2),p.length_eq,p.price⟩

def nil (h : T ⊆ S) : Script F k S T 0 0 0 := ⟨[],trivial,h,by simp,by simp⟩

def light (p : Segment F k) (h0 : p.get 0 ∈ S) (hk : p.get k ∈ S) (cov : T ⊆ S ∪ Set.range p.vertex) :
    Script F k S T 0 0 1 where
  ops := [.link k p]
  legal := ⟨by rintro _ (h|h); exact h ▸ h0; exact (Set.mem_singleton_iff.mp h) ▸ hk,trivial⟩
  covers := cov
  length_eq m q h := by cases List.mem_singleton.mp h; rfl
  price := by simp [Read.cost]

/-- Count a key determined by the target of the script. The result works with
any decidable equality for keys, in particular the Pi instance on cap tuples. -/
theorem count {I V K : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] [dec : DecidableEq K]
    (p : Script F k S T n d c) (A : Finset I) (key : I → K) (val : I → R → V) (D s : ℕ)
    (deg : ∀ v, G.degree v ≤ D) (typed : TypedOn A val) (light : ∀ i ∈ A, Light F G k s (val i))
    (draw : ∀ i ∈ A, ∀ ⦃x y⦄, F.Adj x y → G.Adj (val i x) (val i y)) (fixed : ∀ r ∈ S, Pinned A val r)
    (decode : ∀ i ∈ A, ∀ j ∈ A, (∀ r ∈ T, val i r = val j r) → key i = key j) :
    (A.image key).card ≤ (Fintype.card V)^n * D^d * flowerCost (max 2 s) (k+1)^c := by
  have h := Read.script_bound A key val D s deg draw S fixed p.ops p.legal
    (fun m path hm ↦ ⟨typed,fun i hi j hj hjm u ↦ light i hi j hj (hjm.trans (p.length_eq m path hm).le) u⟩)
    (fun i hi j hj he ↦ decode i hi j hj (fun r hr ↦ he r (p.covers hr)))
  have he (u v : DecidableEq K) : (@Finset.image I K u key A).card = (@Finset.image I K v key A).card := by rw [Subsingleton.elim u v]
  exact (he dec _).le.trans (h.trans_eq (p.price ..))

end Script

private def startsList (S : Set R) (l : List R) : Script F k S (S ∪ {r | r ∈ l}) l.length 0 0 := by
  induction l generalizing S with
  | nil => exact Script.nil (by simp)
  | cons r rs ih =>
    let p : Script F k S (S ∪ {r}) 1 0 0 := ⟨[.start r],⟨Set.empty_subset _,trivial⟩,(fun _ hx ↦ hx),
      fun m q h ↦ by simp at h,by simp [Read.cost]⟩
    let q := p.seq (ih (S ∪ {r}))
    have inc : S ∪ {v | v ∈ r :: rs} ⊆ (S ∪ {r}) ∪ {v | v ∈ rs} := by
      intro x hx; rcases hx with hx|hx; exact Or.inl (Or.inl hx)
      rcases List.mem_cons.mp hx with he|h; exact Or.inl (Or.inr he); exact Or.inr h
    simpa only [List.length_cons,Nat.add_comm 1, Nat.zero_add] using q.adapt (fun _ hx ↦ hx) inc

noncomputable def starts (T : Finset R) : Script F k ∅ T T.card 0 0 := by
  classical
  simpa only [Finset.length_toList] using (startsList (F:=F) (k:=k) ∅ T.toList).adapt (fun _ hx ↦ hx)
    (fun _ hx ↦ Or.inr (Finset.mem_toList.mpr hx) : (↑T : Set R) ⊆ _)

open Classical in
private theorem edge_exists (S T : Finset R) (sub : S ⊆ T) (grows : Grows F S T) :
    Nonempty (Script F k S T 0 (T.card-S.card) 0) := by
  generalize hn : T.card-S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h : T ⊆ S
    · have he : n = 0 := by have := card_le_card h; omega
      rw [he]; exact ⟨Script.nil h⟩
    have boundary : ∃ x ∈ S, ∃ y ∈ T, y ∉ S ∧ F.Adj x y := by
      by_contra! fail
      exact h (grows S Subset.rfl (fun x hx y hy e ↦ by by_contra no; exact fail x hx y hy no e))
    obtain ⟨x,hx,y,hy,no,e⟩ := boundary
    let S' := insert y S
    have hs' : S' ⊆ T := insert_subset hy sub
    have hc : S'.card = S.card+1 := card_insert_of_notMem no
    have small := card_le_card hs'
    have he : n = 1 + (T.card-S'.card) := by omega
    obtain ⟨q⟩ := ih _ (by omega : T.card-S'.card < n) S' hs'
      (fun U inc close ↦ grows U (fun _ hx ↦ inc (mem_insert_of_mem hx)) close) rfl
    let p : Script F k S S' 0 1 0 := ⟨[.edge x y e],⟨Set.singleton_subset_iff.mpr hx,trivial⟩,
      by intro z hz; rcases mem_insert.mp hz with rfl|hz; exact Or.inr rfl; exact Or.inl hz,
      fun _ _ h ↦ by simp at h,by simp [Read.cost]⟩
    exact ⟨he ▸ p.seq q⟩

noncomputable def edges (S T : Finset R) (sub : S ⊆ T) (grows : Grows F S T) : Script F k S T 0 (T.card-S.card) 0 :=
  (edge_exists S T sub grows).some

end Erdos571.Hub.Interval.Forest

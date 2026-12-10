import Submission.Upper.BatchClassify

/-! # Finite input counts for the batch argument

Separate the sparsity of raw rich-ended paths from the number of extensions
of one specified ordered trace. Position typing is done *after* these losses.
-/

namespace Erdos571.Batch

open Finset SimpleGraph

variable {R I V : Type*} {J : SimpleGraph R} {G : SimpleGraph V}

namespace Segment

/-- Convert the ordered-position interface back to mathlib simple walks,
with equality of all indexed vertices (so interior-disjointness transfers). -/
theorem exists_walk {n : ℕ} (p : Segment J n) :
    ∃ w : J.Walk (p.get 0) (p.get n), w.IsPath ∧ w.length = n ∧ ∀ a ≤ n, w.getVert a = p.get a := by
  let l := List.ofFn p.vertex
  have hn : l ≠ [] := by simp [l]
  have chain : l.IsChain J.Adj := List.isChain_ofFn.mpr fun i hi ↦ p.edge ⟨i,by omega⟩
  let w := SimpleGraph.Walk.ofSupport l hn chain
  have hs : l.head hn = p.get 0 := by simp [l,get]
  have he : l.getLast hn = p.get n := (List.getLast_ofFn_succ p.vertex).trans (by simp [get,Fin.last])
  let q := w.copy hs he
  have supp : q.support = l := by simp [q,w]
  have len : q.length = n := by simp [q,w,l]
  refine ⟨q,q.isPath_def.mpr (supp ▸ List.nodup_ofFn_ofInjective p.vertex.injective),len,?_⟩
  intro a ha
  rw [q.getVert_eq_support_getElem (by omega : a ≤ q.length)]
  apply (getElem_congr_coll supp).trans
  simp only [l,List.getElem_ofFn,get,min_eq_left ha]

instance {n : ℕ} [Finite R] : Finite (Segment J n) :=
  Finite.of_injective Segment.vertex (by rintro ⟨f,_⟩ ⟨g,_⟩ h; cases h; rfl)

end Segment

/-- The raw-rich relation in the usual simple-walk interface. -/
theorem richEnds_iff_walks {s n : ℕ} {x y : V} : RichEnds G n s x y ↔
    ∃ w : Fin s → G.Walk x y, (∀ i, (w i).IsPath ∧ (w i).length = n) ∧
      ∀ i j, i ≠ j → ∀ a, 0 < a → a < n → ∀ b, 0 < b → b < n →
        (w i).getVert a ≠ (w j).getVert b := by
  constructor
  · rintro ⟨p,ends,sep⟩
    choose q simple len vert using fun i ↦ (p i).exists_walk
    refine ⟨fun i ↦ (q i).copy (ends i).1 (ends i).2,fun i ↦ ⟨by simpa using simple i,by simpa using len i⟩,?_⟩
    intro i j hij a ha han b hb hbn
    simpa only [SimpleGraph.Walk.getVert_copy,vert i a han.le,vert j b hbn.le] using sep i j hij a ha han b hb hbn
  · rintro ⟨w,hw,sep⟩
    let p (i : Fin s) : Segment G n := Segment.ofSeq (w i).getVert
      (fun a ha b hb h ↦ (hw i).1.getVert_injOn ((hw i).2 ▸ ha) ((hw i).2 ▸ hb) h)
      (fun j hj ↦ (w i).adj_getVert_succ ((hw i).2 ▸ hj))
    refine ⟨p,fun i ↦ ⟨by simp [p],by simp [p,← (hw i).2]⟩,?_⟩
    intro i j hij a ha han b hb hbn
    simpa [p,han.le,hbn.le] using sep i j hij a ha han b hb hbn

/-- Compatible assignments of position types to all host vertices. -/
def Respects (c : V → R) (f : R → V) : Prop := ∀ r, c (f r) = r

open Classical in
/-- One injective row fixes exactly one type at each of `#R` vertices and
leaves all other types unrestricted. -/
theorem typings_card [Fintype R] [Fintype V] [Nonempty R] (f : R → V) (hf : Function.Injective f) :
    (univ.filter fun c : V → R ↦ Respects c f).card = Fintype.card R ^ (Fintype.card V - Fintype.card R) := by
  classical
  let S : Finset V := univ.image f
  let inv := Function.invFun f
  have left : Function.LeftInverse inv f := Function.leftInverse_invFun hf
  let allowed (v : V) : Finset R := if v ∈ S then {inv v} else univ
  have eq : (univ.filter fun c : V → R ↦ Respects c f) = Fintype.piFinset allowed := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h v
      by_cases hv : v ∈ S
      · obtain ⟨r,-,rfl⟩ := mem_image.mp hv
        simp [allowed,hv,left r,h r]
      · simp [allowed,hv]
    · intro h r
      have hv : f r ∈ S := mem_image_of_mem _ (mem_univ r)
      simpa [allowed,hv,left r] using h (f r)
  have hc : S.card = Fintype.card R := (card_image_of_injective _ hf).trans card_univ
  rw [eq, Fintype.card_piFinset]
  have hAC (v : V) : (allowed v).card = if v ∈ S then 1 else Fintype.card R := by
    by_cases h : v ∈ S <;> simp [allowed,h]
  simp_rw [hAC]
  rw [prod_ite]
  simp [show (univ.filter fun v ↦ v ∉ S) = Sᶜ by ext; simp, card_compl, hc]

/-- Deterministic colour-coding loss `|R|^|R|` for a family of injective rows. -/
theorem exists_typed [Fintype R] [Fintype V] [Nonempty R] (A : Finset I) (val : I → R → V)
    (inj : ∀ i ∈ A, Function.Injective (val i)) :
    ∃ A' ⊆ A, TypedOn A' val ∧ A.card ≤ Fintype.card R ^ Fintype.card R * A'.card := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨a,ha⟩ := hA
    have hRV := Fintype.card_le_of_injective _ (inj a ha)
    let ok (i : I) (c : V → R) := Respects c (val i)
    let group (c : V → R) := A.filter (fun i ↦ ok i c)
    obtain ⟨c,-,hmax⟩ := (univ : Finset (V → R)).exists_max_image (fun c ↦ (group c).card) univ_nonempty
    let r := Fintype.card R
    let v := Fintype.card V
    have hr : 0 < r := Fintype.card_pos
    have hcount : A.card * r^(v-r) ≤ r^v * (group c).card := by
      simpa only [nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_fun,r,v] using
        (card_nsmul_le_card_nsmul (R := ℕ) (r := ok) (s := A) (t := univ)
          (m := r^(v-r)) (n := (group c).card)
          (fun i hi ↦ (typings_card _ (inj i hi)).ge) hmax)
    have hp : r^v = r^r * r^(v-r) := by rw [← pow_add, Nat.add_sub_of_le hRV]
    rw [hp] at hcount
    refine ⟨group c, filter_subset .., ?_, Nat.le_of_mul_le_mul_right ?_ (pow_pos hr (v-r))⟩
    · intro i hi j hj s t he
      exact ((mem_filter.mp hi).2 s).symm.trans ((congrArg c he).trans ((mem_filter.mp hj).2 t))
    · simpa only [r, v, mul_right_comm] using hcount
  · simp only [not_nonempty_iff_eq_empty.mp hA]; exact ⟨∅,Subset.rfl,by simp [TypedOn],by simp⟩

/-- An ordered path trace as a finite tuple of names, without hidden choices
of representation or packing multiplicity. -/
def trace {n : ℕ} (p : Segment J n) (val : I → R → V) (i : I) : Fin (n+1) → V := val i ∘ p.vertex

open Classical in
/-- For a designated template path, count full originals with rich ends. -/
noncomputable def richRows (A : Finset I) (val : I → R → V) (G : SimpleGraph V) (s : ℕ)
    (p : Σ n, Segment J n) : Finset I :=
  A.filter fun i ↦ RichEnds G p.1 s (val i (p.2.get 0)) (val i (p.2.get p.1))

/-- Exact number of distinct ordered traces at a designated bad path,
which can in turn be bounded by the count of all raw rich-ended host paths. -/
noncomputable def richTraceCount (A : Finset I) (val : I → R → V) (G : SimpleGraph V) (s : ℕ)
    (p : Σ n, Segment J n) : ℕ := by
  classical exact ((richRows A val G s p).image (trace p.2 val)).card

/-- All ordered simple rich-ended host paths; no position typing or extension
witness from a full template is required here. -/
noncomputable def rawRichPaths [Finite V] (G : SimpleGraph V) (n s : ℕ) : Finset (Segment G n) := by
  classical
  letI := Fintype.ofFinite (Segment G n)
  exact univ.filter fun p ↦ RichEnds G n s (p.get 0) (p.get n)

theorem richTraceCount_le_raw [Finite V] (A : Finset I) (val : I → R → V) (s : ℕ)
    (p : Σ n, Segment J n) (inj : ∀ i ∈ A, Function.Injective (val i))
    (draw : ∀ i ∈ A, ∀ ⦃a b⦄, J.Adj a b → G.Adj (val i a) (val i b)) :
    richTraceCount A val G s p ≤ (rawRichPaths G p.1 s).card := by
  classical
  let _ := Fintype.ofFinite (Segment G p.1)
  let f (q : Segment G p.1) : Fin (p.1+1) → V := q.vertex
  refine (card_le_card (t := (rawRichPaths G p.1 s).image f) ?_).trans card_image_le
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  obtain ⟨him,hends⟩ := mem_filter.mp hi
  let q := p.2.map (val i) (inj i him) (draw i him)
  exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,hends⟩,rfl⟩

/-- Canonical finite family of designated subpaths, including paths crossing a hub. -/
noncomputable def allTests [Finite R] (F : SimpleGraph R) (k : ℕ) : Finset (Σ n, Segment F n) :=
  (Icc 2 k).sigma fun n ↦ @univ (Segment F n) (Fintype.ofFinite _)

@[simp] theorem mem_allTests [Finite R] {k : ℕ} {p : Σ n, Segment J n} :
    p ∈ allTests J k ↔ 2 ≤ p.1 ∧ p.1 ≤ k := by simp [allTests]

/-- Raw host-path charge for the full length range with a per-trace extension
bound `E j`. The number of paths in the *fixed* template is a constant. -/
noncomputable def pathCharge [Finite R] [Finite V] (F : SimpleGraph R) (G : SimpleGraph V) (k s : ℕ)
    (E : ℕ → ℕ) := ∑ n ∈ Icc 2 k, Nat.card (Segment F n) * ((rawRichPaths G n s).card * E n)

theorem traceCharge_le [Finite R] [Finite V] (A : Finset I) (val : I → R → V) (k s : ℕ) (E : ℕ → ℕ)
    (inj : ∀ i ∈ A, Function.Injective (val i))
    (draw : ∀ i ∈ A, ∀ ⦃a b⦄, J.Adj a b → G.Adj (val i a) (val i b)) :
    (∑ p ∈ allTests J k, richTraceCount A val G s p * E p.1) ≤ pathCharge J G k s E := by
  classical
  let _ (n : ℕ) := Fintype.ofFinite (Segment J n)
  refine (sum_le_sum fun p _ ↦ Nat.mul_le_mul_right (E p.1) (richTraceCount_le_raw A val s p inj draw)).trans_eq ?_
  simp [allTests,pathCharge,sum_sigma,Nat.card_eq_fintype_card]

open Classical in
/-- Loss in filtering originals. `E p` bounds extensions of a *particular*
ordered trace of `p`; on a tree of `b` edges in maximum degree `D`, a
connected trace of length `j` uses `E = D^(b-j)`. -/
theorem nonlight_loss (A : Finset I) (val : I → R → V) (tests : Finset (Σ n, Segment J n))
    (k s : ℕ) (E : (Σ n, Segment J n) → ℕ)
    (cover : ∀ n, 2 ≤ n → n ≤ k → ∀ p : Segment J n, ⟨n,p⟩ ∈ tests)
    (exts : ∀ p ∈ tests, ∀ w, (A.filter fun i ↦ trace p.2 val i = w).card ≤ E p) :
    (A.filter fun i ↦ ¬Light J G k s (val i)).card ≤ ∑ p ∈ tests, richTraceCount A val G s p * E p := by
  classical
  let bad := richRows (J := J) A val G s
  have cov : (A.filter fun i ↦ ¬Light J G k s (val i)) ⊆ tests.biUnion bad := by
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    simp only [Light, not_forall, exists_prop, not_not] at hl
    obtain ⟨n,h2,hk,p,hp⟩ := hl
    exact mem_biUnion.mpr ⟨⟨n,p⟩,cover n h2 hk p, mem_filter.mpr ⟨hi,hp⟩⟩
  refine (card_le_card cov).trans (card_biUnion_le.trans (sum_le_sum fun p hp ↦ ?_))
  let f := trace p.2 val
  calc (bad p).card = _ := card_eq_sum_card_image f _
       _ ≤ ∑ _ ∈ (bad p).image f, E p := sum_le_sum fun w _ ↦
         (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (exts p hp w)
       _ = _ := by simp [richTraceCount,bad,f]

open Classical in
/-- From exact path counts and trace extension counts to the typed, light
*original* input for every subsequent state. -/
theorem light_typed_input [Fintype R] [Fintype V] [Nonempty R] (A : Finset I) (val : I → R → V)
    (inj : ∀ i ∈ A, Function.Injective (val i)) (tests : Finset (Σ n, Segment J n)) (k s : ℕ)
    (E : (Σ n, Segment J n) → ℕ)
    (cover : ∀ n, 2 ≤ n → n ≤ k → ∀ p : Segment J n, ⟨n,p⟩ ∈ tests)
    (exts : ∀ p ∈ tests, ∀ w, (A.filter fun i ↦ trace p.2 val i = w).card ≤ E p) :
    ∃ A' ⊆ A, TypedOn A' val ∧ (∀ i ∈ A', Light J G k s (val i)) ∧
      A.card ≤ (∑ p ∈ tests, richTraceCount A val G s p * E p) + Fintype.card R ^ Fintype.card R * A'.card := by
  classical
  let L := A.filter fun i ↦ Light J G k s (val i)
  obtain ⟨A',hsub,ty,hsize⟩ := exists_typed L val fun i hi ↦ inj i (mem_filter.mp hi).1
  refine ⟨A',hsub.trans (filter_subset ..),ty,fun i hi ↦ (mem_filter.mp (hsub hi)).2,?_⟩
  have he := card_filter_add_card_filter_not (s := A) (p := fun i ↦ Light J G k s (val i))
  have := nonlight_loss (G := G) A val tests k s E cover exts
  dsimp [L] at hsize
  omega

end Erdos571.Batch

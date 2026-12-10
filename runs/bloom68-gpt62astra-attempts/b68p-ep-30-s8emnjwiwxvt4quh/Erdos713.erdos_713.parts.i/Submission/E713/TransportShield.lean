import Submission.E713.TransportSampling

/-! # From ordered triples to reusable shields

The frequency test is relative to the successful triples of the individual
parent pair. Thus a shield need not include vertices that merely occur in
some certificate. We do not commit to a single certificate before erasures.
-/
namespace E713.Pack.Transport
open SimpleGraph Finset Gadget
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R K : ℕ}

def uses (G : SimpleGraph V) (E : Bottom G) (z : V) := anyOne (fun p => z ∈ E.parts G p)

noncomputable def usingLabel (G : SimpleGraph V) (E : Bottom G) (q : V × V) (z : V) :=
  (good G E q).filter (uses G E z)

noncomputable def shield (G : SimpleGraph V) (E : Bottom G) (q : V × V) :=
  insert q.1 (insert q.2 (univ.filter fun z => (good G E q).card ≤ 20000*(usingLabel G E q z).card))

omit [Fintype V] in
/-- A successful triple really assembles a `PlusAt`. Its private vertices
are precisely labels from its three whole child pins. -/
private theorem plus_of_good {E : Bottom G} {q : V × V} {t : Triple (V × V)} (ht : t ∈ good G E q)
    (Z : Finset V) (clean : ∀ z ∈ Z, ¬uses G E z t) :
    ∃ P : PlusAt G q.1 q.2, Disjoint (univ.map P.inside) Z := by
  classical
  obtain ⟨hm,hne,hoff,hdis⟩ := mem_filter.mp ht
  let p : Fin 3 → V × V := ![t.1,t.2.1,t.2.2]
  obtain ⟨ha,hbc⟩ := mem_product.mp hm
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  have member (i : Fin 3) : p i ∈ children G E q := by
    fin_cases i <;> first | exact ha | exact hb | exact hc
  have off (i : Fin 3) : ¬parentHit G E q (p i) := by
    intro hi; apply hoff; fin_cases i <;> first | exact Or.inl hi | exact Or.inr (Or.inl hi) | exact Or.inr (Or.inr hi)
  obtain ⟨d₁₂,d₁₃,d₂₃⟩ : Disjoint (E.parts G t.1) (E.parts G t.2.1) ∧
      Disjoint (E.parts G t.1) (E.parts G t.2.2) ∧ Disjoint (E.parts G t.2.1) (E.parts G t.2.2) := by
    simpa only [anyPair,clash,not_or,not_not] using hdis
  have sep (i j : Fin 3) (ne : i ≠ j) : Disjoint (E.parts G (p i)) (E.parts G (p j)) := by
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact d₁₂ | exact d₁₂.symm | exact d₁₃ | exact d₁₃.symm | exact d₂₃ | exact d₂₃.symm
  have bot (i) : p i ∈ E.rel := (mem_filter.mp (member i)).1
  let pin (i : Fin 3) := E.pin (p i) (bot i)
  have mem (i : Fin 3) (z : PinLabels) : (pin i).whole z ∈ E.parts G (p i) := by
    simp only [Bottom.parts,dif_pos (bot i)]; exact mem_map_of_mem _ (mem_univ _)
  let P : PlusAt G q.1 q.2 := {
    ends := fun i => pick (p i).1 (p i).2
    pins := pin
    terminals_ne := hne
    spoke := fun i e => by cases e; exact (mem_filter.mp (member i)).2.1; exact (mem_filter.mp (member i)).2.2
    fresh := fun i z => ⟨fun he => off i (Or.inl (he ▸ mem i z)),fun he => off i (Or.inr (he ▸ mem i z))⟩
    apart := fun i j hij z w h => disjoint_left.mp (sep i j hij) (mem i z) (h.symm ▸ mem j w) }
  refine ⟨P,disjoint_left.mpr ?_⟩
  intro x hx hz; obtain ⟨⟨i,z⟩,_,rfl⟩ := mem_map.mp hx
  apply clean _ hz
  change uses G E ((pin i).whole z) t
  have hi := mem i z
  fin_cases i <;> first | exact Or.inl hi | exact Or.inr (Or.inl hi) | exact Or.inr (Or.inr hi)

/-- Outside the shield a union bound loses at most half the successful
triples, including for an empty forbidden list. -/
theorem avoid_shield {E : Bottom G} {q : V × V} (pos : 0 < (good G E q).card)
    (Z : Finset V) (size : Z.card ≤ 10000) (dis : Disjoint Z (shield G E q)) :
    ∃ P : PlusAt G q.1 q.2, Disjoint (univ.map P.inside) Z := by
  classical
  have ex : ∃ t ∈ good G E q, ∀ z ∈ Z, ¬uses G E z t := by
    by_contra! h
    have sub : good G E q ⊆ Z.biUnion (usingLabel G E q) := by
      intro t ht; obtain ⟨z,hz,hu⟩ := h t ht
      exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨ht,hu⟩⟩
    have cost (z : V) (hz : z ∈ Z) : 20000*(usingLabel G E q z).card ≤ (good G E q).card := by
      apply le_of_lt; apply lt_of_not_ge; intro h
      exact disjoint_left.mp dis hz (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩)))
    have up : 20000*(∑ z ∈ Z, (usingLabel G E q z).card) ≤ Z.card*(good G E q).card := by
      simpa only [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum cost
    have lo := (card_le_card sub).trans card_biUnion_le
    nlinarith only [pos,Nat.mul_le_mul_left 20000 lo,up,Nat.mul_le_mul_right (good G E q).card size]
  obtain ⟨t,ht,clean⟩ := ex
  exact plus_of_good ht Z clean

/-- Mark the child using the requested label and forget all success constraints. -/
theorem using_bound (win : Window G R K) (E : Bottom G) (q : V × V) (z : V) :
    (usingLabel G E q z).card ≤ (3*(K*R)^4)*(users G E z q).card := by
  let S := children G E q
  have sub : usingLabel G E q z ⊆ (triples S).filter (uses G E z) :=
    filter_subset_filter _ (filter_subset ..)
  have b : ((triples S).filter (uses G E z)).card ≤ 3*(users G E z q).card*S.card^2 := by
    convert! one_bound S (fun p => z ∈ E.parts G p) using 1
    congr
    ext p; simp [users,S]
  have cap : S.card ≤ (K*R)^2 := children_cap win E q
  nlinarith only [card_le_card sub,b,Nat.mul_le_mul_left (3*(users G E z q).card) (Nat.pow_le_pow_left cap 2)]

end E713.Pack.Transport

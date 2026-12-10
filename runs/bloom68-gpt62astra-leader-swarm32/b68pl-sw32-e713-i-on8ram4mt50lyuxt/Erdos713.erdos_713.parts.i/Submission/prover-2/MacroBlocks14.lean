import FormalConjecturesUtil

/-! # Lifting a macro four-cycle to a large book

In a sparse host that forbids a book with `3 * k` pages, an approximate
blow-up into clusters with small inter-block defects has a genuinely
quadrangle-free quotient, up to deleting linearly many macro-edges.
-/
open Finset Fintype SimpleGraph
open scoped Classical

namespace Erdos713.MacroBlocks

variable {V : Type*}

/-- Number of missing ordered edges of a block. -/
noncomputable def miss (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  (Rel.interedges (fun x y ↦ ¬ G.Adj x y) A B).card

/-- Missing edges from a particular row. -/
noncomputable def holes (G : SimpleGraph V) (x : V) (B : Finset V) : Finset V :=
  B.filter fun y ↦ ¬G.Adj x y

lemma sum_card_holes (G : SimpleGraph V) (A B : Finset V) :
    ∑ x ∈ A, (holes G x B).card = miss G A B := by
  classical
  rw [miss, Rel.interedges_eq_biUnion, card_biUnion]
  · simp [holes]
  · intro x hx y hy hxy
    simp [Finset.disjoint_left]
    grind

lemma too_many_holes (G : SimpleGraph V) (A B : Finset V) (w : ℕ)
    (h : miss G A B ≤ w * w) :
    (A.filter fun x ↦ w < (holes G x B).card).card ≤ w := by
  classical
  let D := A.filter fun x ↦ w < (holes G x B).card
  have hsum : #D * (w+1) ≤ w*w := calc
    #D * (w+1) = ∑ _ ∈ D, (w+1) := by simp
    _ ≤ ∑ x ∈ D, (holes G x B).card := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ A, (holes G x B).card := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ w*w := (sum_card_holes ..).le.trans h
  change #D ≤ w
  by_contra! h'
  have hz := Nat.mul_le_mul_right (w+1) (show w+1 ≤ #D by omega)
  nlinarith

/-- Choose a simultaneously good row, avoiding a prescribed set. -/
lemma good_row {I : Type*} [Fintype I] (G : SimpleGraph V)
    (A : Finset V) (B : I → Finset V) (bad : Finset V) (w : ℕ)
    (h : ∀ i, miss G A (B i) ≤ w*w)
    (hc : Fintype.card I * w + bad.card < A.card) :
    ∃ x ∈ A, x ∉ bad ∧ ∀ i, (holes G x (B i)).card ≤ w := by
  classical
  let D (i : I) := A.filter fun x ↦ w < (holes G x (B i)).card
  let U := (univ.biUnion D) ∪ bad
  have hu : U.card ≤ Fintype.card I * w + bad.card := calc
    U.card ≤ (univ.biUnion D).card + bad.card := Finset.card_union_le ..
    _ ≤ (∑ i, (D i).card) + bad.card := by gcongr; exact card_biUnion_le
    _ ≤ _ := by gcongr; exact (sum_le_sum fun i _ ↦ too_many_holes G A (B i) w (h i)).trans_eq (by simp)
  have hex : ∃ x ∈ A, x ∉ U := by
    by_contra! hf
    exact (Nat.not_le_of_lt (hu.trans_lt hc)) (card_le_card hf)
  obtain ⟨x,hx,hx'⟩ := hex
  simp only [U, mem_union, mem_biUnion, mem_univ, true_and, not_or, not_exists] at hx'
  refine ⟨x,hx,hx'.2,fun i ↦ ?_⟩
  have := hx'.1 i
  simpa [D,hx] using this

/-- List `k` distinct elements from a finite set of size at least `k`. -/
private lemma exists_list (A : Finset V) (k : ℕ) (h : k ≤ A.card) :
    ∃ f : Fin k → V, Function.Injective f ∧ ∀ i, f i ∈ A := by
  classical
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq h
  let e := (Fintype.equivFinOfCardEq (show Fintype.card B = k from (Fintype.card_coe _).trans hB)).symm
  exact ⟨fun i ↦ (e i).val, Subtype.val_injective.comp e.injective, fun i ↦ hBA (e i).property⟩

/-- Match large subsets within a near-complete block. Each selected row
misses few columns, so even after restricting the column set we may apply
Hall's theorem with the crude lower bound `k` in every fiber. -/
lemma block_match (G : SimpleGraph V) {A B S T : Finset V} {k w : ℕ}
    (hA : S ⊆ A) (hB : T ⊆ B) (h : miss G A B ≤ w*w)
    (hS : k+w ≤ S.card) (hT : k+w ≤ T.card) :
    ∃ f g : Fin k → V, Function.Injective f ∧ Function.Injective g ∧
      ∀ i, f i ∈ S ∧ g i ∈ T ∧ G.Adj (f i) (g i) := by
  classical
  let D := A.filter fun x ↦ w < (holes G x B).card
  have hD : D.card ≤ w := too_many_holes _ _ _ _ h
  have hSc : k ≤ (S \ D).card := by
    have := card_le_card (show S ⊆ (S \ D) ∪ D by grind)
    have := card_union_le (S \ D) D
    omega
  obtain ⟨f, hf, hmf⟩ := exists_list _ _ hSc
  let P (i : Fin k) := T.filter fun y ↦ G.Adj (f i) y
  have hP (i) : k ≤ (P i).card := by
    have hm := mem_sdiff.mp (hmf i)
    have he : (holes G (f i) B).card ≤ w := by simpa [D,hA hm.1] using hm.2
    have hsub : T ⊆ P i ∪ holes G (f i) B := by
      intro y hy
      by_cases hxy : G.Adj (f i) y
      · simp [P,hy,hxy]
      · simp [holes,hB hy,hxy]
    have hcap := (card_le_card hsub).trans (card_union_le ..)
    omega
  have hall (I : Finset (Fin k)) : #I ≤ #(I.biUnion P) := by
    rcases I.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    · exact (show #I ≤ k by simpa using I.card_le_univ).trans <| (hP i).trans <|
        card_le_card (subset_biUnion_of_mem P hi)
  obtain ⟨g,hg,hmg⟩ := (all_card_le_biUnion_card_iff_exists_injective P).mp hall
  exact ⟨f,g,hf,hg,fun i ↦ ⟨(mem_sdiff.mp (hmf i)).1, (mem_filter.mp (hmg i))⟩⟩


/-- A book consists of internally disjoint length-three paths and the common
edge between their endpoints. No bipartition of the ambient host is needed. -/
def HasBook (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ a b : V, G.Adj a b ∧ ∃ f g : Fin r → V,
    Function.Injective f ∧ Function.Injective g ∧
    (∀ i j, f i ≠ g j) ∧ (∀ i, f i ≠ a ∧ f i ≠ b ∧ g i ≠ a ∧ g i ≠ b) ∧
    ∀ i, G.Adj a (f i) ∧ G.Adj (f i) (g i) ∧ G.Adj (g i) b

lemma HasBook.mono {G : SimpleGraph V} {r s : ℕ} (hrs : r ≤ s) :
    HasBook G s → HasBook G r := by
  rintro ⟨a,b,hab,f,g,hf,hg,hfg,hroot,hedge⟩
  let e := Fin.castLEEmb hrs
  exact ⟨a,b,hab,f ∘ e,g ∘ e,hf.comp e.injective, hg.comp e.injective,
    fun i j ↦ hfg (e i) (e j), fun i ↦ hroot (e i), fun i ↦ hedge (e i)⟩

private lemma card_ports (G : SimpleGraph V) (x : V) (A bad : Finset V)
    (k w : ℕ) (hs : k + 2*w + bad.card ≤ A.card)
    (hmiss : (holes G x A).card ≤ w) :
    k+w ≤ ((A.filter fun z ↦ G.Adj x z) \ bad).card := by
  classical
  let S := (A.filter fun z ↦ G.Adj x z) \ bad
  have hsub : A ⊆ (S ∪ holes G x A) ∪ bad := by
    intro z hz
    by_cases hbad : z ∈ bad
    · simp [hbad]
    by_cases hxz : G.Adj x z
    · simp [S,hbad,hxz,hz]
    · simp [holes,hz,hxz]
  have hh := (card_le_card hsub).trans (card_union_le ..)
  have hh' := card_union_le S (holes G x A)
  change k+w ≤ S.card
  omega

private lemma flatten_inj {I : Type*} {k : ℕ} (A : I → Finset V)
    (hA : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (f : I → Fin k → V) (hf : ∀ i, Function.Injective (f i))
    (hm : ∀ i j, f i j ∈ A i) :
    Function.Injective (fun z : I × Fin k ↦ f z.1 z.2) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  dsimp at h
  by_cases hij : i = j
  · subst j
    simpa using hf i h
  · exact False.elim ((Finset.disjoint_left.mp (hA hij)) (hm i p) (h ▸ hm j q))

/-- Six-cluster routing: the root edge joins `Y 0` to `X 1`, and its
pages are matchings between the three paired blocks `X i`, `Y i`.
Uniform few-missing-pairs bounds suffice, not actual complete blow-ups. -/
lemma book_of_six_blocks (G : SimpleGraph V) (X Y : Fin 3 → Finset V)
    (k w : ℕ)
    (hX : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (hY : Pairwise fun i j ↦ Disjoint (Y i) (Y j))
    (hXY : ∀ i j, Disjoint (X i) (Y j))
    (sizeX : ∀ i, max (4*w+1) (k+2*w+2) ≤ (X i).card)
    (sizeY : ∀ i, max (4*w+1) (k+2*w+2) ≤ (Y i).card)
    (ha : ∀ i, miss G (Y 0) (X i) ≤ w*w)
    (hb : ∀ i, miss G (X 1) (Y i) ≤ w*w)
    (hc : ∀ i, miss G (X i) (Y i) ≤ w*w) : HasBook G (3*k) := by
  classical
  obtain ⟨a,haY,_,hga⟩ := good_row G (Y 0) X ∅ w ha (by simpa using (show 3*w < (Y 0).card from by have := sizeY 0; omega))
  obtain ⟨b,hbX,hbad,hgb⟩ := good_row G (X 1) Y (holes G a (X 1)) w hb (by
    simp only [Fintype.card_fin]
    have := hga 1
    have := sizeX 1
    omega)
  have hab : G.Adj a b := by simpa [holes, hbX] using hbad
  let U : Finset V := {a,b}
  have hU : U.card ≤ 2 := card_le_two
  let S (i) := ((X i).filter fun z ↦ G.Adj a z) \ U
  let T (i) := ((Y i).filter fun z ↦ G.Adj b z) \ U
  have hsA (i) : S i ⊆ X i := sdiff_subset.trans (filter_subset ..)
  have hsB (i) : T i ⊆ Y i := sdiff_subset.trans (filter_subset ..)
  have hs (i) : k+w ≤ (S i).card := card_ports G a (X i) U k w (by have := sizeX i; omega) (hga i)
  have ht (i) : k+w ≤ (T i).card := card_ports G b (Y i) U k w (by have := sizeY i; omega) (hgb i)
  choose f g hf hg hm using fun i ↦ block_match G (hsA i) (hsB i) (hc i) (hs i) (ht i)
  let e : Fin (3*k) ≃ Fin 3 × Fin k := finProdFinEquiv.symm
  let f' (i : Fin (3*k)) := f (e i).1 (e i).2
  let g' (i : Fin (3*k)) := g (e i).1 (e i).2
  have hf' : ∀ i j, f i j ∈ X i := fun i j ↦ hsA i (hm i j).1
  have hg' : ∀ i j, g i j ∈ Y i := fun i j ↦ hsB i (hm i j).2.1
  refine ⟨a,b,hab,f',g',(flatten_inj X hX f hf hf').comp e.injective,
    (flatten_inj Y hY g hg hg').comp e.injective,?_,?_,?_⟩
  · intro i j heq
    have h₁ := hf' (e i).1 (e i).2
    have h₂ := hg' (e j).1 (e j).2
    dsimp [f',g'] at heq
    exact Finset.disjoint_left.mp (hXY ..) h₁ (heq ▸ h₂)
  · intro i
    rcases hm (e i).1 (e i).2 with ⟨h₁,h₂,_⟩
    have hu₁ := (mem_sdiff.mp h₁).2
    have hu₂ := (mem_sdiff.mp h₂).2
    simpa [U, f', g', not_or, and_assoc] using And.intro hu₁ hu₂
  · intro i
    rcases hm (e i).1 (e i).2 with ⟨h₁,h₂,h₃⟩
    exact ⟨(mem_filter.mp (mem_sdiff.mp h₁).1).2, h₃, (mem_filter.mp (mem_sdiff.mp h₂).1).2.symm⟩


private lemma exists_fresh {I : Type*} (S D : Finset I) (h : #D < #S) : ∃ x ∈ S, x ∉ D := by
  by_contra! ht
  exact h.not_ge (card_le_card ht)

/-- A genuine quadrangle in the macrograph, whose central endpoints have
large macrodegree, forces a large book before taking the quotient. -/
theorem book_of_quadrangle {I : Type*} [Fintype I] (G : SimpleGraph V) (Q : SimpleGraph I)
    (cl : I → Finset V) (hcl : Pairwise fun i j ↦ Disjoint (cl i) (cl j))
    (k w : ℕ) (hsize : ∀ i, max (4*w+1) (k+2*w+2) ≤ (cl i).card)
    (hdense : ∀ ⦃i j⦄, Q.Adj i j → miss G (cl i) (cl j) ≤ w*w)
    {a b c d : I} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : Q.Adj a b) (hcb : Q.Adj c b) (had : Q.Adj a d) (hcd : Q.Adj c d)
    (ha : 6 ≤ Q.degree a) (hb : 6 ≤ Q.degree b) : HasBook G (3*k) := by
  classical
  let W : Finset I := {a,b,c,d}
  have hW : #W ≤ 4 := by
    have := card_insert_le a ({b,c,d}:Finset I)
    have := card_insert_le b ({c,d}:Finset I)
    have := card_insert_le c ({d}:Finset I)
    simpa only [W] using (show #(insert a {b,c,d}) ≤ 4 by simp_all only [card_singleton]; omega)
  obtain ⟨u,hu,hu'⟩ := exists_fresh (Q.neighborFinset a) W (by simpa using hW.trans_lt (show 4 < Q.degree a by omega))
  obtain ⟨v,hv,hv'⟩ := exists_fresh (Q.neighborFinset b) (insert u W) (by
    rw [card_neighborFinset_eq_degree]
    have := card_insert_le u W
    omega)
  have hau := (Q.mem_neighborFinset a u).mp hu
  have hbv := (Q.mem_neighborFinset b v).mp hv
  simp [W, not_or] at hu' hv'
  let X : Fin 3 → I := ![u,b,d]
  let Y : Fin 3 → I := ![a,v,c]
  have hX : Function.Injective X := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [X]
  have hY : Function.Injective Y := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Y]
  have hXY : ∀ i j, X i ≠ Y j := by
    intro i j
    have := hab.ne
    have := hcb.ne
    have := hcd.ne
    have := had.ne
    fin_cases i <;> fin_cases j <;> simp_all [X,Y] <;> grind
  have hAX (i : Fin 3) : Q.Adj (Y 0) (X i) := by fin_cases i <;> simpa [X,Y]
  have hBY (i : Fin 3) : Q.Adj (X 1) (Y i) := by
    have hba := hab.symm
    have hbc := hcb.symm
    fin_cases i <;> simpa [X,Y]
  have hlinks (i : Fin 3) : Q.Adj (X i) (Y i) := by
    have := hau.symm
    have := hcd.symm
    fin_cases i <;> simpa [X,Y]
  exact book_of_six_blocks G (cl ∘ X) (cl ∘ Y) k w
    (fun _ _ hij ↦ hcl (hX.ne hij)) (fun _ _ hij ↦ hcl (hY.ne hij))
    (fun i j ↦ hcl (hXY i j)) (fun i ↦ hsize _) (fun i ↦ hsize _)
    (fun i ↦ hdense (hAX i)) (fun i ↦ hdense (hBY i)) (fun i ↦ hdense (hlinks i))

/-- Each pair of distinct vertices in the high minimum-degree quotient has
at most one common neighbor. The conclusion is `Chart28.BaseLinear Q` after
unfolding the latter definition. -/
theorem linear_of_blocks {I : Type*} [Fintype I] (G : SimpleGraph V) (Q : SimpleGraph I)
    (cl : I → Finset V) (hcl : Pairwise fun i j ↦ Disjoint (cl i) (cl j))
    (k w : ℕ) (hsize : ∀ i, max (4*w+1) (k+2*w+2) ≤ (cl i).card)
    (hdense : ∀ ⦃i j⦄, Q.Adj i j → miss G (cl i) (cl j) ≤ w*w)
    (hdeg : ∀ a, 6 ≤ Q.degree a) (hG : ¬ HasBook G (3*k)) :
    ∀ ⦃x y z t⦄, x ≠ y → Q.Adj x z → Q.Adj y z → Q.Adj x t → Q.Adj y t → z = t := by
  intro x y z t hxy hxz hyz hxt hyt
  by_contra hzt
  exact hG (book_of_quadrangle G Q cl hcl k w hsize hdense hxy hzt hxz hyz hxt hyt (hdeg x) (hdeg z))


/-- Numerical version with room to spare: defect fractions at most `1/20000`
are enough when cluster sizes lie very near `b`. The threshold in `b`
allows for an additive error `C` in the forbidden book width. -/
theorem linear_of_dense_blocks {I : Type*} [Fintype I] (G : SimpleGraph V) (Q : SimpleGraph I)
    (cl : I → Finset V) (hcl : Pairwise fun i j ↦ Disjoint (cl i) (cl j))
    (b C : ℕ) (hb : 100+8*C ≤ b) (ε : ℝ) (hε : ε ≤ 1/20000)
    (hsize : ∀ i, (1-ε) * b ≤ ((cl i).card:ℝ) ∧ ((cl i).card:ℝ) ≤ (1+ε) * b)
    (hdense : ∀ ⦃i j⦄, Q.Adj i j → (1-ε) * ((cl i).card:ℝ) * ((cl j).card:ℝ) ≤ (G.interedges (cl i) (cl j)).card)
    (hdeg : ∀ a, 6 ≤ Q.degree a) (hG : ¬ HasBook G (2*b+C+1)) :
    ∀ ⦃x y z t⦄, x ≠ y → Q.Adj x z → Q.Adj y z → Q.Adj x t → Q.Adj y t → z = t := by
  classical
  let w := b/32
  let k := 3*b/4
  have hw : b ≤ 64*w := by dsimp [w]; omega
  have h9 (i) : 9*b ≤ 10*(cl i).card := by
    have := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α:=ℝ) b)
    exact_mod_cast (show (9:ℝ)*b ≤ 10*(cl i).card by nlinarith only [(hsize i).1,this,Nat.cast_nonneg (α:=ℝ) b])
  have h2 (i) : (cl i).card ≤ 2*b := by
    have := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α:=ℝ) b)
    exact_mod_cast (show ((cl i).card:ℝ) ≤ 2*b by nlinarith only [(hsize i).2,this,Nat.cast_nonneg (α:=ℝ) b])
  apply linear_of_blocks G Q cl hcl k w
  · intro i
    have := h9 i
    dsimp [w,k]
    omega
  · intro i j hij
    have htotal : (G.interedges (cl i) (cl j)).card + miss G (cl i) (cl j) = (cl i).card * (cl j).card :=
      Rel.card_interedges_add_card_interedges_compl G.Adj _ _
    have heq : ((G.interedges (cl i) (cl j)).card:ℝ) + miss G (cl i) (cl j) = (cl i).card * ((cl j).card:ℝ) := by
      exact_mod_cast htotal
    have hscale := mul_le_mul_of_nonneg_right hε (show 0 ≤ ((cl i).card:ℝ)*(cl j).card by positivity)
    have hup : (cl i).card * (cl j).card ≤ (2*b) * (2*b) := Nat.mul_le_mul (h2 i) (h2 j)
    have hupr : ((cl i).card:ℝ) * (cl j).card ≤ (2*(b:ℝ)) * (2*b) := by exact_mod_cast hup
    have hww : (b:ℝ)*b ≤ (64*(w:ℝ))*(64*w) := by exact_mod_cast Nat.mul_le_mul hw hw
    exact_mod_cast (show (miss G (cl i) (cl j):ℝ) ≤ (w:ℝ)*w by nlinarith only [hdense hij,hscale,hupr,heq,hww, sq_nonneg (w:ℝ)])
  · exact hdeg
  · intro h
    exact hG (h.mono (by dsimp [k]; omega))

/-- Translate indexed-page certificates to a finite set of internally
disjoint pairs, using the convention `p.1` adjacent to `y`, `p.2` to `x`.
Thus the hypothesis here is directly furnished by `BookCount.BookFree`. -/
theorem not_hasBook_of_packing_bound (G : SimpleGraph V) (r : ℕ)
    (free : ∀ x y, G.Adj x y → ∀ P : Finset (V × V),
      (∀ p ∈ P, G.Adj y p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 x ∧ p.1 ≠ x ∧ p.2 ≠ y) →
      (P : Set (V × V)).Pairwise (fun p q ↦ Disjoint ({p.1,p.2}:Finset V) {q.1,q.2}) →
      P.card ≤ r) : ¬ HasBook G (r+1) := by
  classical
  rintro ⟨a,b,hab,f,g,hf,hg,hfg,hroot,hedge⟩
  let π (i : Fin (r+1)) : V × V := (f i,g i)
  let P := univ.image π
  have he := free b a hab.symm P (by
    intro p hp
    rcases mem_image.mp hp with ⟨i,_,rfl⟩
    rcases hroot i with ⟨_,hfb,hga,_⟩
    exact ⟨(hedge i).1,(hedge i).2.1,(hedge i).2.2,hfb,hga⟩) (by
    rintro p hp q hq hpq
    rcases mem_image.mp hp with ⟨i,_,rfl⟩
    rcases mem_image.mp hq with ⟨j,_,rfl⟩
    have hij : i ≠ j := fun h ↦ hpq (h ▸ rfl)
    simp only [π, Finset.disjoint_left, mem_insert, mem_singleton]
    grind only [hf (a₁:=i) (a₂:=j), hg (a₁:=i) (a₂:=j), hfg i j, hfg j i])
  have hi : Function.Injective π := fun _ _ h ↦ hf (congrArg Prod.fst h)
  simpa [P,card_image_of_injective _ hi] using he


/-- Delete edges incident to vertices of *original* quotient degree below
`d`. This does not require recursively peeling vertices or reducing the
number of macrovertices. -/
noncomputable def clip {I : Type*} [Fintype I] (Q : SimpleGraph I) (d : ℕ) : SimpleGraph I where
  Adj i j := Q.Adj i j ∧ d ≤ Q.degree i ∧ d ≤ Q.degree j
  symm := ⟨fun _ _ ⟨h,hi,hj⟩ ↦ ⟨h.symm,hj,hi⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

lemma clip_le {I : Type*} [Fintype I] (Q : SimpleGraph I) (d : ℕ) : clip Q d ≤ Q :=
  fun _ _ h ↦ h.1

lemma clip_edge_loss {I : Type*} [Fintype I] (Q : SimpleGraph I) (d : ℕ) :
    Q.edgeFinset.card ≤ (clip Q d).edgeFinset.card + Fintype.card I * d := by
  classical
  let L := univ.filter fun i ↦ Q.degree i < d
  let E := L.biUnion (fun i ↦ Q.incidenceFinset i)
  have hu : Q.edgeFinset ⊆ (clip Q d).edgeFinset ∪ E := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf i j =>
      have hQ : Q.Adj i j := by simpa using he
      by_cases hi : d ≤ Q.degree i <;> by_cases hj : d ≤ Q.degree j
      · exact mem_union_left _ (by simpa using (show (clip Q d).Adj i j from ⟨hQ,hi,hj⟩))
      all_goals
        apply mem_union_right
        apply mem_biUnion.mpr
        first
        | exact ⟨i,by simpa [L] using Nat.lt_of_not_ge hi, by simp [Q.incidenceFinset_eq_filter, he]⟩
        | exact ⟨j,by simpa [L] using Nat.lt_of_not_ge hj, by simp [Q.incidenceFinset_eq_filter, he]⟩
  have hE : E.card ≤ Fintype.card I * d := calc
    E.card ≤ ∑ i ∈ L, (Q.incidenceFinset i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ L, d := sum_le_sum fun i hi ↦ by simpa using (show Q.degree i < d from (mem_filter.mp hi).2).le
    _ ≤ _ := by simpa using Nat.mul_le_mul_right d L.card_le_univ
  exact (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_left hE _))

/-- Same-vertex-set variant, with no minimum-degree assumption on the input.
After the loss bound `clip_edge_loss`, the host quotient is exactly linear. -/
theorem clipped_linear_of_blocks {I : Type*} [Fintype I] (G : SimpleGraph V) (Q : SimpleGraph I)
    (cl : I → Finset V) (hcl : Pairwise fun i j ↦ Disjoint (cl i) (cl j))
    (k w : ℕ) (hsize : ∀ i, max (4*w+1) (k+2*w+2) ≤ (cl i).card)
    (hdense : ∀ ⦃i j⦄, Q.Adj i j → miss G (cl i) (cl j) ≤ w*w)
    (hG : ¬ HasBook G (3*k)) :
    ∀ ⦃x y z t⦄, x ≠ y → (clip Q 6).Adj x z → (clip Q 6).Adj y z →
      (clip Q 6).Adj x t → (clip Q 6).Adj y t → z = t := by
  intro x y z t hxy hxz hyz hxt hyt
  by_contra hzt
  exact hG (book_of_quadrangle G Q cl hcl k w hsize hdense hxy hzt hxz.1 hyz.1 hxt.1 hyt.1 hxz.2.1 hxz.2.2)

end Erdos713.MacroBlocks


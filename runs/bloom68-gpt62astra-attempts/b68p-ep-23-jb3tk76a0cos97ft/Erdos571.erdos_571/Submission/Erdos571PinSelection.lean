import Submission.Erdos571CleanReindex

/-!
# A finite pinning dichotomy for overlap families

No graph-theoretic input is assumed here. Coordinates are the nonroot roles
of an embedding, and rows are distinct labelled extensions of the same roots.
A large family has a large subfamily in which the pinned coordinates agree,
and the images of the remaining nonempty set of roles are pairwise disjoint.
See `Erdos571Indirect.md` for the application and its limitations.
-/

namespace Erdos571PinSelection
open Finset
variable {A V : Type*}

def FixedOutside (S : Finset A) (F : Finset (A → V)) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ i ∉ S, f i = g i

def Packed (S : Finset A) (F : Finset (A → V)) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ i ∈ S, ∀ j ∈ S, f i ≠ g j

private theorem maximalPack (S : Finset A) (hs : S.Nonempty) (F : Finset (A → V)) :
    ∃ P ⊆ F, Packed S P ∧ ∀ f ∈ F, ∃ g ∈ P, ∃ i ∈ S, ∃ j ∈ S, f i = g j := by
  classical
  let C := F.powerset.filter (Packed S)
  have h₀ : (∅ : Finset (A → V)) ∈ C := by simp [C, Packed]
  obtain ⟨P, hP, hm⟩ := C.exists_max_image card ⟨_, h₀⟩
  have hh := mem_filter.mp hP
  have hsub : P ⊆ F := mem_powerset.mp hh.1
  have hpack : Packed S P := hh.2
  refine ⟨P, hsub, hpack, ?_⟩
  intro f hf
  by_contra hn
  push Not at hn
  have hnf : f ∉ P := by
    obtain ⟨i, hi⟩ := hs
    exact fun hfp => hn f hfp i hi i hi rfl
  have hpi : Packed S (insert f P) := by
    intro u hu v hv hne i hi j hj
    rcases mem_insert.mp hu with huf | huP <;> rcases mem_insert.mp hv with hvf | hvP
    · exact (hne (huf.trans hvf.symm)).elim
    · rw [huf]; exact hn v hvP i hi j hj
    · rw [hvf]; exact Ne.symm (hn u huP j hj i hi)
    · exact hpack u huP v hvP hne i hi j hj
  have hc : insert f P ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hf hsub), hpi⟩
  have hc' := hm _ hc
  simp [hnf] at hc'

/-- If every row agrees off `S` and the number of distinct rows exceeds
`(m*m*q)^|S|`, there are `q` rows agreeing off a nonempty `U ⊆ S` and
pairwise disjoint on `U`, including collisions in different roles. -/
theorem pin_extract (S : Finset A) (F : Finset (A → V)) (m q : ℕ)
    (hS : S.card ≤ m) (hfix : FixedOutside S F)
    (hmany : (m * (m * q)) ^ S.card < F.card) :
    ∃ U ⊆ S, U.Nonempty ∧ ∃ P ⊆ F, q ≤ P.card ∧ FixedOutside U P ∧ Packed U P := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨P, hpF, hp, hh⟩ := maximalPack S hs F
    by_cases hq : q ≤ P.card
    · exact ⟨S, Subset.rfl, hs, P, hpF, hq,
        fun f hf g hg => hfix f (hpF hf) g (hpF hg), hp⟩
    · let D := S ×ˢ (S ×ˢ P)
      let K := m * (m * q)
      let B (w : A × A × (A → V)) := F.filter fun f => f w.1 = w.2.2 w.2.1
      have hD : D.card ≤ K := by
        simp only [D, K, card_product]
        exact Nat.mul_le_mul hS (Nat.mul_le_mul hS (by omega))
      have hcov : F ⊆ D.biUnion B := by
        intro f hf
        obtain ⟨g, hg, i, hi, j, hj, he⟩ := hh f hf
        exact mem_biUnion.mpr ⟨(i,j,g), mem_product.mpr ⟨hi, mem_product.mpr ⟨hj,hg⟩⟩,
          mem_filter.mpr ⟨hf, he⟩⟩
      have hpos : 0 < S.card := card_pos.mpr hs
      have hbig : ∃ w ∈ D, K ^ (S.card - 1) < (B w).card := by
        by_contra hn
        push Not at hn
        have hpow : S.card - 1 + 1 = S.card := by omega
        have hle := (card_le_card hcov).trans (card_biUnion_le_card_mul D B _ hn)
        have ht : F.card ≤ K ^ S.card := calc
          F.card ≤ D.card * K ^ (S.card - 1) := hle
          _ ≤ K * K ^ (S.card - 1) := Nat.mul_le_mul_right _ hD
          _ = K ^ S.card := by rw [← pow_succ', hpow]
        exact (not_lt_of_ge ht) hmany
      obtain ⟨w, hw, hB⟩ := hbig
      have hw₁ : w.1 ∈ S := (mem_product.mp hw).1
      have hcard := card_erase_of_mem hw₁
      have hBF : B w ⊆ F := filter_subset _ _
      have hfix' : FixedOutside (S.erase w.1) (B w) := by
        intro f hf g hg i hi
        by_cases hiw : i = w.1
        · subst i
          exact (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
        · exact hfix f (hBF hf) g (hBF hg) i (fun his => hi (mem_erase.mpr ⟨hiw, his⟩))
      obtain ⟨U, hU, hu, P', hP', hq', hfix'', hpack⟩ :=
        pin_extract (S.erase w.1) (B w) m q (by omega) hfix' (by simpa [hcard, K] using hB)
      exact ⟨U, hU.trans (erase_subset _ _), hu, P', hP'.trans hBF, hq', hfix'', hpack⟩
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hs
    subst S
    have hle : F.card ≤ 1 := card_le_one.mpr fun f hf g hg =>
      funext fun i => hfix f hf g hg i (notMem_empty _)
    simp at hmany
    omega
termination_by S.card

open SimpleGraph Erdos571Clean
variable [Fintype A] [DecidableEq A]

/-- Translate a packed set of labelled rows to ordinary, unlabelled copy
containment. No same-side or role-colouring hypothesis on the host. -/
theorem contains_of_packed (T : SimpleGraph A) (G : SimpleGraph V) (U : Finset A)
    (P : Finset (A → V)) (t : ℕ) (ht : 0 < t) (hsize : t ≤ P.card)
    (hinj : ∀ f ∈ P, Function.Injective f) (hadj : ∀ f ∈ P, ∀ {v w}, T.Adj v w → G.Adj (f v) (f w))
    (hfix : FixedOutside U P) (hpack : Packed U P) : cleanPower T Uᶜ t ⊑ G := by
  classical
  obtain ⟨sel⟩ : Nonempty (Fin t ↪ ↥P) := Function.Embedding.nonempty_of_card_le (by simpa)
  let row (i : Fin t) := (sel i).val
  have hr (i : Fin t) : row i ∈ P := (sel i).property
  have hrinj : Function.Injective row := Subtype.val_injective.comp sel.injective
  let z : Fin t := ⟨0, ht⟩
  let φ : RootPowerVertex Uᶜ t → V := Sum.elim (fun r => row z r.val) (fun p => row p.1 p.2.val)
  have hφ (i : Fin t) (v : A) : φ (rootSlice Uᶜ i v) = row i v := by
    by_cases hv : v ∈ Uᶜ
    · simpa [φ, rootSlice, hv] using hfix (row z) (hr z) (row i) (hr i) v (mem_compl.mp hv)
    · simp [φ, rootSlice, hv]
  have cross (r : ↥(Uᶜ)) (i : Fin t) (v : {x : A // x ∉ Uᶜ}) : row z r.val ≠ row i v.val := by
    intro he
    have hx := hinj _ (hr i) ((hfix _ (hr i) _ (hr z) r.val (mem_compl.mp r.property)).trans he)
    exact v.property (hx ▸ r.property)
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩⟩
  · rintro _ _ ⟨i,v,w,h,rfl,rfl⟩; simpa only [hφ] using hadj _ (hr i) h
  · intro x y he
    change φ x = φ y at he
    rcases x with r | ⟨i,v⟩ <;> rcases y with r' | ⟨j,w⟩
    · exact congrArg Sum.inl (Subtype.ext (hinj _ (hr z) he))
    · exact (cross r j w he).elim
    · exact (cross r' i v he.symm).elim
    · by_cases hij : i = j
      · subst j
        exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext (hinj _ (hr i) he)))
      · exact (hpack _ (hr i) _ (hr j) (hrinj.ne hij) v.val (by simpa using v.property)
          w.val (by simpa using w.property) he).elim

/-- A graph containing sufficiently many rooted copies of `T` contains a
clean power, but possibly with *extra roots*. `S` is the original interior.
The output is genuine `SimpleGraph.IsContained`. -/
theorem overlap_contains_power (T : SimpleGraph A) (G : SimpleGraph V) (S : Finset A)
    (F : Finset (A → V)) (t : ℕ) (ht : 0 < t)
    (hinj : ∀ f ∈ F, Function.Injective f) (hadj : ∀ f ∈ F, ∀ {v w}, T.Adj v w → G.Adj (f v) (f w))
    (hfix : FixedOutside S F) (hmany : (S.card * (S.card * t)) ^ S.card < F.card) :
    ∃ U ⊆ S, U.Nonempty ∧ cleanPower T Uᶜ t ⊑ G := by
  obtain ⟨U, hus, hu, P, hpf, hsize, hfix', hp⟩ := pin_extract S F S.card t le_rfl hfix hmany
  exact ⟨U, hus, hu, contains_of_packed T G U P t ht hsize (fun f hf => hinj f (hpf hf))
    (fun f hf => hadj f (hpf hf)) hfix' hp⟩

end Erdos571PinSelection

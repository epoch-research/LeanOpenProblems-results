import FormalConjecturesUtil

/-!
# Finite vector families of bounded hereditary density

A finite family of evaluation rows with at most `k` times their rank in every subfamily
can be partitioned into `k` independent packets.  We first prove the more general
linear independent-representatives theorem, by splitting off saturated proper subfamilies.
-/

open Finset Submodule Module Set
namespace Erdos1083.RankColor

variable {ι V K : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private abbrev spaces (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (X : ι → Set V) (S : Finset ι) : Submodule K V :=
  S.sup fun i => span K (X i)

private abbrev rows (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (f : ι → V) (S : Finset ι) : Submodule K V :=
  S.sup fun i => K ∙ f i

private theorem rows_eq (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (f : ι → V) (S : Finset ι) : rows K f S = span K (f '' (S : Set ι)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rows]
  | insert i S hi ih => simp only [rows, Finset.sup_insert, Finset.coe_insert, Set.image_insert_eq,
      Submodule.span_insert, ← ih]

private theorem merge_rows [DecidableEq ι] {T U : Finset ι} (hdis : Disjoint T U)
    (f g : ι → V) : rows K (T.piecewise f g) (T ∪ U) = rows K f T ⊔ rows K g U := by
  classical
  rw [rows, Finset.sup_union]
  congr 1
  · apply Finset.sup_congr rfl
    intro i hi
    simp [Finset.piecewise, hi]
  · apply Finset.sup_congr rfl
    intro i hi
    have : i ∉ T := (Finset.disjoint_left.mp hdis.symm) hi
    simp [Finset.piecewise, this]

private theorem rado_aux [FiniteDimensional K V] (X : ι → Set V) (S : Finset ι)
    (W : Submodule K V)
    (h : ∀ T ⊆ S, finrank K W + T.card ≤ finrank K (W ⊔ spaces K X T : Submodule K V)) :
    ∃ f : ι → V, (∀ i ∈ S, f i ∈ X i) ∧
      finrank K W + S.card ≤ finrank K (W ⊔ rows K f S : Submodule K V) := by
  classical
  induction S using Finset.strongInductionOn generalizing W with
  | _ S ih =>
    by_cases hS : S = ∅
    · subst S
      refine ⟨0, by simp, ?_⟩
      rw [rows, Finset.sup_empty, sup_bot_eq]; simp
    -- A routine splice, used in both branches of the induction.
    suffices hex : ∃ T ⊆ S, T.Nonempty ∧ ∃ f : ι → V,
        (∀ i ∈ T, f i ∈ X i) ∧
        (finrank K W + T.card = finrank K (W ⊔ rows K f T : Submodule K V)) ∧
        ∀ U ⊆ S \ T, finrank K (W ⊔ rows K f T : Submodule K V) + U.card ≤
          finrank K ((W ⊔ rows K f T) ⊔ spaces K X U : Submodule K V) by
      obtain ⟨T, hTS, hT, f, hf, hr, ht⟩ := hex
      obtain ⟨g, hg, hr'⟩ := ih (S \ T) (Finset.sdiff_ssubset hTS hT) (W ⊔ rows K f T) ht
      let F := T.piecewise f g
      refine ⟨F, fun i hi => ?_, ?_⟩
      · by_cases hiT : i ∈ T
        · simpa [F, Finset.piecewise, hiT] using hf i hiT
        · simpa [F, Finset.piecewise, hiT] using hg i (Finset.mem_sdiff.mpr ⟨hi, hiT⟩)
      · have hrows : rows K F S = rows K f T ⊔ rows K g (S \ T) := by
          simpa [F, Finset.union_sdiff_of_subset hTS] using
            merge_rows (K := K) (T := T) (U := S \ T) Finset.disjoint_sdiff f g
        rw [hrows, ← sup_assoc]
        rw [← hr] at hr'
        have hc := Finset.card_sdiff_add_card_eq_card hTS
        omega
    by_cases hsat : ∃ T : Finset ι, T ⊂ S ∧ T.Nonempty ∧
        finrank K W + T.card = finrank K (W ⊔ spaces K X T : Submodule K V)
    · obtain ⟨T, hTS, hne, htight⟩ := hsat
      obtain ⟨f, hf, hr⟩ := ih T hTS W fun U hU => h U (hU.trans hTS.subset)
      have hle : rows K f T ≤ spaces K X T := by
        refine Finset.sup_le_iff.mpr fun i hi => ?_
        exact (Submodule.span_mono (Set.singleton_subset_iff.mpr (hf i hi))).trans
          (Finset.le_sup (f := fun i => span K (X i)) hi)
      have heq : W ⊔ rows K f T = W ⊔ spaces K X T :=
        Submodule.eq_of_le_of_finrank_le (sup_le_sup_left hle W) (htight ▸ hr)
      refine ⟨T, hTS.subset, hne, f, hf, heq ▸ htight, fun U hU => ?_⟩
      have hd : Disjoint T U := Finset.disjoint_sdiff.mono_right hU
      have hTU := h (T ∪ U) (Finset.union_subset hTS.subset (hU.trans Finset.sdiff_subset))
      rw [Finset.card_union_of_disjoint hd, spaces, Finset.sup_union, ← sup_assoc] at hTU
      rw [heq, ← htight]
      exact (Nat.add_assoc _ _ _ ▸ hTU)
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hsing : {i} ⊆ S := Finset.singleton_subset_iff.mpr hi
      have hv : ∃ v ∈ X i, v ∉ W := by
        by_contra! hall
        have hx : span K (X i) ≤ W := Submodule.span_le.mpr hall
        have := h {i} hsing
        rw [spaces, Finset.sup_singleton, sup_eq_left.mpr hx, Finset.card_singleton] at this
        omega
      obtain ⟨v, hvX, hvW⟩ := hv
      let f : ι → V := fun _ => v
      have hr : finrank K (W ⊔ rows K f {i} : Submodule K V) = finrank K W + 1 := by
        rw [rows, Finset.sup_singleton]; exact Submodule.finrank_sup_span_singleton hvW
      refine ⟨{i}, hsing, Finset.singleton_nonempty _, f, ?_, ?_, fun U hU => ?_⟩
      · simpa [f] using hvX
      · simpa using hr.symm
      · by_cases hU0 : U = ∅
        · subst U; rw [spaces, Finset.sup_empty, sup_bot_eq]; simp
        have hUS : U ⊂ S := Finset.ssubset_of_subset_of_ssubset hU
          (Finset.sdiff_ssubset hsing (Finset.singleton_nonempty _))
        have he := h U hUS.subset
        have hne : finrank K W + U.card ≠ finrank K (W ⊔ spaces K X U : Submodule K V) :=
          fun bad => hsat ⟨U, hUS, Finset.nonempty_iff_ne_empty.mpr hU0, bad⟩
        have hm : finrank K (W ⊔ spaces K X U : Submodule K V) ≤
            finrank K ((W ⊔ rows K f {i}) ⊔ spaces K X U : Submodule K V) :=
          Submodule.finrank_mono (sup_le_sup_right le_sup_left _)
        rw [hr]
        omega

/-- Linear independent representatives, also known as the linear Hall--Rado theorem. -/
theorem exists_independent_representatives [FiniteDimensional K V]
    (X : ι → Set V) (S : Finset ι)
    (h : ∀ T ⊆ S, T.card ≤ finrank K ((T.sup fun i => span K (X i)) : Submodule K V)) :
    ∃ f : ι → V, (∀ i ∈ S, f i ∈ X i) ∧ LinearIndepOn K f (S : Set ι) := by
  classical
  obtain ⟨f, hf, hr⟩ := rado_aux X S (⊥ : Submodule K V) (by
    intro T hT
    rw [bot_sup_eq, finrank_bot, zero_add]; exact h T hT)
  rw [bot_sup_eq, finrank_bot, zero_add, rows_eq] at hr
  refine ⟨f, hf, linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
  change Fintype.card S ≤ finrank K (span K (Set.range ((↑S : Set ι).domRestrict f)))
  rwa [Set.range_domRestrict, Fintype.card_coe]

private def univPiEquiv {k : ℕ} (U : Submodule K V) :
    (Submodule.pi Set.univ fun _ : Fin k => U) ≃ₗ[K] (Fin k → U) where
  toFun x i := ⟨x.val i, x.property i (Set.mem_univ i)⟩
  invFun x := ⟨fun i => x i, fun i _ => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The finite Rado--Horn theorem, in the vector-family form of Edmonds' partition criterion. -/
theorem exists_rank_coloring [FiniteDimensional K V]
    (S : Finset ι) (v : ι → V) (k : ℕ) (hk : 0 < k)
    (hd : ∀ T ⊆ S, T.card ≤ k * finrank K (span K (v '' (T : Set ι)))) :
    ∃ col : ι → Fin k, ∀ c, LinearIndepOn K v ((S : Set ι) ∩ col ⁻¹' {c}) := by
  classical
  let e := fun c : Fin k => LinearMap.single K (fun _ : Fin k => V) c
  let X : ι → Set (Fin k → V) := fun i => Set.range (fun c => e c (v i))
  have hbig : ∀ T ⊆ S, T.card ≤ finrank K ((T.sup fun i => span K (X i)) : Submodule K (Fin k → V)) := by
    intro T hTS
    let U := span K (v '' (T : Set ι))
    have hle : Submodule.pi Set.univ (fun _ : Fin k => U) ≤ spaces K X T := by
      rw [← Submodule.iSup_map_single]
      refine iSup_le fun c => ?_
      change Submodule.map (e c) (span K (v '' (T : Set ι))) ≤ _
      rw [Submodule.map_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact (Finset.le_sup (f := fun i => span K (X i)) hi) (Submodule.subset_span ⟨c, rfl⟩)
    have heq := (univPiEquiv (k := k) U).finrank_eq
    rw [finrank_pi_fintype] at heq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at heq
    exact (hd T hTS).trans (heq.ge.trans (Submodule.finrank_mono hle))
  obtain ⟨f, hf, hli⟩ := exists_independent_representatives X S hbig
  let col : ι → Fin k := fun i => if hi : i ∈ S then (hf i hi).choose else ⟨0, hk⟩
  have hcol (i : ι) (hi : i ∈ S) : f i = e (col i) (v i) := by
    simpa [col, hi] using (hf i hi).choose_spec.symm
  refine ⟨col, fun c => LinearIndepOn.of_comp (e c) ?_⟩
  apply (hli.mono (Set.inter_subset_left)).congr
  intro i hi
  exact (hcol i hi.1).trans (congrArg (fun c => e c (v i)) hi.2)

/-- Bounded-size independent packets. Peeling a packet of size `L` costs a single additional
color. This yields at most `k + #S / L` packets, with no logarithmic losses. -/
theorem exists_independent_packets [DecidableEq ι] [FiniteDimensional K V]
    (S : Finset ι) (v : ι → V) (k L : ℕ) (hk : 0 < k) (hL : 0 < L)
    (hd : ∀ T ⊆ S, T.card ≤ k * finrank K (span K (v '' (T : Set ι)))) :
    ∃ P : Finpartition S, P.parts.card ≤ k + S.card / L ∧
      ∀ T ∈ P.parts, T.card ≤ L ∧ LinearIndepOn K v (T : Set ι) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨col, hcol⟩ := exists_rank_coloring S v k hk hd
    let block (j : Fin k) := S.filter fun i => col i = j
    have hblock (j : Fin k) : LinearIndepOn K v (block j : Set ι) :=
      (hcol j).mono fun _ hi => ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
    by_cases hlarge : ∃ j, L < (block j).card
    · obtain ⟨j, hj⟩ := hlarge
      obtain ⟨T, hT, hsize⟩ := Finset.exists_subset_card_eq hj.le
      have hTS : T ⊆ S := hT.trans (Finset.filter_subset _ _)
      have hTne : T.Nonempty := Finset.card_pos.mp (hsize ▸ hL)
      obtain ⟨P, hP, hPin⟩ := ih (S \ T) (Finset.sdiff_ssubset hTS hTne) fun U hU =>
        hd U (hU.trans Finset.sdiff_subset)
      refine ⟨P.extend hTne.ne_empty Finset.disjoint_sdiff.symm (Finset.sdiff_union_of_subset hTS), ?_, ?_⟩
      · rw [Finpartition.card_extend]
        have hh := Finset.card_sdiff_add_card_eq_card hTS
        rw [hsize] at hh
        rw [← hh, Nat.add_div_right _ hL]
        omega
      · intro U hU
        rcases Finset.mem_insert.mp hU with rfl | h
        · exact ⟨hsize.le, (hblock j).mono hT⟩
        · exact hPin U h
    · let P : Finpartition S := Finpartition.ofSetSetoid (Setoid.ker col) S
      have hparts {T : Finset ι} (hT : T ∈ P.parts) : ∃ j, T = block j := by
        rw [Finpartition.ofSetSetoid_parts] at hT
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hT
        refine ⟨col i, ?_⟩
        ext t
        simp [block, eq_comm]
      refine ⟨P, ?_, ?_⟩
      · have hsub : P.parts ⊆ Finset.univ.image block := by
          intro T hT
          obtain ⟨j, rfl⟩ := hparts hT
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
      · intro T hT
        obtain ⟨j, rfl⟩ := hparts hT
        exact ⟨Nat.le_of_not_gt (fun hj => hlarge ⟨j, hj⟩), hblock _⟩

end Erdos1083.RankColor

import FormalConjecturesUtil

/-! # A common labeled triple pattern for arbitrarily small clusters of rich unit centers

The number of possible site labels and the number of marked centers are bounded in advance.
After choosing three sites at each center and discarding unused sites, an elementary finite
pigeonhole argument makes the labeled incidence pattern independent of the cluster diameter.
-/

open Finset Filter Topology

namespace Erdos104.Collapse

abbrev Pt := ℝ × ℝ

/-- The (ordinary Euclidean) unit-distance equation in product coordinates. -/
def circum (p q : Pt) : Prop := (p.1-q.1)^2 + (p.2-q.2)^2 = 1

noncomputable instance (p q : Pt) : Decidable (circum p q) := inferInstanceAs (Decidable (_ + _ = (1:ℝ)))

/-- At most `N` site labels, and a set of sites marked by each of the `M` centers. -/
abbrev Pattern (N M : ℕ) := Σ n : Fin (N+1), Fin M → Finset (Fin n.val)

variable {N M : ℕ}

/-- The markings are triples and every site label is genuinely used. -/
def Populated (A : Pattern N M) : Prop :=
  (∀ j, (A.2 j).card=3) ∧ ∀ i, ∃ j, i ∈ A.2 j

/-- An injective realization at scale `η`, with center coordinates given relative to an origin. -/
def Realized (A : Pattern N M) (η : ℝ) : Prop :=
  ∃ (pt : Fin A.1.val → Pt) (ct : Fin M → Pt), Function.Injective pt ∧ Function.Injective ct ∧
    (∀ j, |(ct j).1| + |(ct j).2| ≤ η) ∧ (∀ j i, i ∈ A.2 j → circum (pt i) (ct j))

/-- Bounded-size unlabeled rich configurations whose marked centers have `ℓ¹` diameter at most `η`. -/
def SmallConfiguration (N M : ℕ) (η : ℝ) : Prop :=
  ∃ P Q : Finset Pt, P.card ≤ N ∧ M ≤ Q.card ∧
    (∀ q ∈ Q, ∀ r ∈ Q, |q.1-r.1|+|q.2-r.2| ≤ η) ∧
    ∀ q ∈ Q, 3 ≤ (P.filter (fun p => circum p q)).card

/-- A finite configuration supplies an injective realization of one of the finitely many patterns. -/
theorem relabel {η : ℝ} (hM : 0 < M) (H : SmallConfiguration N M η) :
    ∃ A : Pattern N M, Populated A ∧ Realized A η := by
  classical
  obtain ⟨P,Q,hP,hQ,hdiam,hhit⟩ := H
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hQ
  let c : Fin M ≃ T := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have he (j : Fin M) := exists_subset_card_eq (hhit (c j) (hT (c j).property))
  choose E hE hk using he
  let U := univ.biUnion E
  have hu (j : Fin M) : E j ⊆ U := fun _ hi => mem_biUnion.mpr ⟨j,mem_univ j,hi⟩
  have huP : U ⊆ P := biUnion_subset_iff_forall_subset.mpr
    (fun j _ => (hE j).trans (filter_subset ..))
  let b := U.equivFin
  let e (j : Fin M) : Finset (Fin U.card) :=
    (E j).attach.map ((Subtype.impEmbedding _ _ (hu j)).trans b.toEmbedding)
  have hem {j : Fin M} {i : Fin U.card} : i ∈ e j ↔ ↑(b.symm i) ∈ E j := by
    constructor
    · intro hi
      obtain ⟨u,_,heq⟩ := mem_map.mp hi
      change b ⟨_,_⟩ = i at heq
      subst i
      simpa using u.property
    · intro hi
      apply Finset.mem_map.mpr
      let u : E j := ⟨↑(b.symm i),hi⟩
      refine ⟨u,mem_attach _ _,?_⟩
      exact b.apply_symm_apply i
  let A : Pattern N M := ⟨⟨U.card, by have hh := (card_le_card huP).trans hP; omega⟩,e⟩
  let j0 : Fin M := ⟨0,hM⟩
  let o : Pt := c j0
  refine ⟨A,?_,?_⟩
  · constructor
    · intro j; simpa [A,e] using hk j
    · intro i
      obtain ⟨j,_,hu⟩ := mem_biUnion.mp (b.symm i).property
      exact ⟨j,hem.mpr hu⟩
  · refine ⟨fun i => ((b.symm i : U) : Pt)-o, fun j => ((c j : T) : Pt)-o,?_,?_,?_,?_⟩
    · intro i k h; exact b.symm.injective (Subtype.ext (sub_left_inj.mp h))
    · intro i k h; exact c.injective (Subtype.ext (sub_left_inj.mp h))
    · exact fun j => hdiam _ (hT (c j).property) _ (hT (c j0).property)
    · intro j i h
      have hi := (mem_filter.mp (hE j (hem.mp h))).2
      simpa only [circum, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right] using hi


theorem Realized.mono {A : Pattern N M} {r s : ℝ} (h : Realized A r) (hrs : r ≤ s) :
    Realized A s := by
  obtain ⟨p,c,hi,hj,hbd,he⟩ := h
  exact ⟨p,c,hi,hj,fun j => (hbd j).trans hrs,he⟩

private noncomputable def scale (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
private lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
private lemma scale_le_one (n : ℕ) : scale n ≤ 1 := by
  unfold scale; apply (div_le_iff₀ (by positivity)).mpr; simp
private lemma scale_tends : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- A single marked pattern occurs arbitrarily close to a common center. -/
theorem fixed_pattern (hM : 0 < M) (h : ∀ η > 0, SmallConfiguration N M η) :
    ∃ A : Pattern N M, Populated A ∧ ∀ η > 0, Realized A η := by
  classical
  have hF : ∃ᶠ (n : ℕ) in atTop, ∃ A : Pattern N M, Populated A ∧ Realized A (scale n) :=
    (Eventually.of_forall fun n => relabel hM (h _ (scale_pos n))).frequently
  obtain ⟨A,hA⟩ := frequently_exists.mp hF
  refine ⟨A,hA.exists.choose_spec.1,?_⟩
  intro η hη
  have hs : ∀ᶠ n in atTop, scale n < η := scale_tends (Iio_mem_nhds hη)
  obtain ⟨n,hn,hle⟩ := (hA.and_eventually hs).exists
  exact hn.2.mono hle.le

private lemma coord_le {p q : Pt} (h : circum p q) : |p.1-q.1| ≤ 1 ∧ |p.2-q.2| ≤ 1 := by
  unfold circum at h
  have ax : (p.1-q.1)^2 ≤ (1:ℝ)^2 := by nlinarith [sq_nonneg (p.2-q.2)]
  have ay : (p.2-q.2)^2 ≤ (1:ℝ)^2 := by nlinarith [sq_nonneg (p.1-q.1)]
  exact ⟨by simpa using sq_le_sq.mp ax,by simpa using sq_le_sq.mp ay⟩

/-- A sequence of proper realizations with coalescing centers and converging site positions;
the limiting unit sites are not asserted distinct. -/
def HasLimit (A : Pattern N M) : Prop :=
  ∃ (p : ℕ → Fin A.1.val → Pt) (c : ℕ → Fin M → Pt) (u : Fin A.1.val → Pt),
    (∀ n, Function.Injective (p n)) ∧ (∀ n, Function.Injective (c n)) ∧
    (∀ n j i, i ∈ A.2 j → circum (p n i) (c n j)) ∧
    Tendsto p atTop (𝓝 u) ∧ Tendsto c atTop (𝓝 0) ∧ ∀ i, circum (u i) 0

/-- The common center at the boundary may be taken as the origin and all limiting directions
are genuine unit vectors. -/
theorem hasLimit_of_realized {A : Pattern N M} (hA : Populated A) (H : ∀ η > 0, Realized A η) :
    HasLimit A := by
  classical
  have hall (n : ℕ) := H _ (scale_pos n)
  choose p c hpi hci hc he using hall
  have hc0 : Tendsto c atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr (fun j => ?_)
    change Tendsto (fun n => c n j) atTop (𝓝 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds scale_tends
      (fun n => norm_nonneg _) (fun n => ?_)
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    have h := hc n j
    exact ⟨by linarith [abs_nonneg (c n j).2],by linarith [abs_nonneg (c n j).1]⟩
  let box := Set.Icc (-2:ℝ) 2 ×ˢ Set.Icc (-2:ℝ) 2
  let S : Set (Fin A.1.val → Pt) := {v | ∀ i, v i ∈ box}
  have hs : IsCompact S := isCompact_pi_infinite (fun _ => isCompact_Icc.prod isCompact_Icc)
  have hpS n : p n ∈ S := by
    intro i
    obtain ⟨j,hij⟩ := hA.2 i
    have h1 := (hc n j).trans (scale_le_one n)
    have hx : |(c n j).1| ≤ 1 := by linarith [abs_nonneg (c n j).2]
    have hy : |(c n j).2| ≤ 1 := by linarith [abs_nonneg (c n j).1]
    obtain ⟨hx',hy'⟩ := coord_le (he n j i hij)
    exact ⟨by obtain ⟨h₁,h₂⟩ := abs_le.mp hx; obtain ⟨h₃,h₄⟩ := abs_le.mp hx';
              exact ⟨by linarith,by linarith⟩,
           by obtain ⟨h₁,h₂⟩ := abs_le.mp hy; obtain ⟨h₃,h₄⟩ := abs_le.mp hy';
              exact ⟨by linarith,by linarith⟩⟩
  obtain ⟨u,_,k,hk,hpu⟩ := hs.tendsto_subseq hpS
  refine ⟨p ∘ k,c ∘ k,u,fun n => hpi _,fun n => hci _,fun n => he _,hpu,hc0.comp hk.tendsto_atTop,?_⟩
  intro i
  obtain ⟨j,hij⟩ := hA.2 i
  have hp' := tendsto_pi_nhds.mp hpu i
  have hc' := tendsto_pi_nhds.mp (hc0.comp hk.tendsto_atTop) j
  have hp1 := (continuous_fst.tendsto (u i)).comp hp'
  have hp2 := (continuous_snd.tendsto (u i)).comp hp'
  have hc1 := (continuous_fst.tendsto (0:Pt)).comp hc'
  have hc2 := (continuous_snd.tendsto (0:Pt)).comp hc'
  apply tendsto_nhds_unique (((hp1.sub hc1).pow 2).add ((hp2.sub hc2).pow 2))
  exact tendsto_const_nhds.congr (fun n => (he (k n) j i hij).symm)

/-- Stable labeled pattern and an actual convergent sequence of proper realizations. -/
theorem limiting_pattern (hM : 0 < M) (h : ∀ η > 0, SmallConfiguration N M η) :
    ∃ A : Pattern N M, Populated A ∧ HasLimit A := by
  obtain ⟨A,ha,hA⟩ := fixed_pattern hM h
  exact ⟨A,ha,hasLimit_of_realized ha hA⟩

end Erdos104.Collapse

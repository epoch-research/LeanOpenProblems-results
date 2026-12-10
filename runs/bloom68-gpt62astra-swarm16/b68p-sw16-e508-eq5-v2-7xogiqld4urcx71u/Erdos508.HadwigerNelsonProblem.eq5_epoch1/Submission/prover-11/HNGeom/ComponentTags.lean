import Mathlib
/-! # Finite component tags for unit-distance independent open sets
Tag a compact subset of the closure of an independent open hue by finitely many
clopen pieces of diameter less than any prescribed bound greater than one.
The partition can distinguish actual connected components on any finite marked set.
-/
noncomputable section
open Set Topology
namespace ComponentTags

section Metric
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A finite partition of a compact metric space, coarsening connected components but
not merging any two given marked points from distinct components. -/
theorem finite_tags {r d : ℝ} (hd : r < d)
    (hdiam : ∀ x y : X, y ∈ connectedComponent x → dist x y ≤ r)
    {S : Set X} (hS : S.Finite) :
    ∃ (n : ℕ) (c : X → Fin n) (δ : ℝ), Continuous c ∧ 0 < δ ∧
      (∀ x y, dist x y < δ → c x = c y) ∧ (∀ x y, c x = c y → dist x y < d) ∧
      (∀ x ∈ S, ∀ y ∈ S, c x = c y → y ∈ connectedComponent x) := by
  classical
  let B : Set (X × X) := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.2 ∉ connectedComponent p.1}
  let D : Set (X × X) := {p | d ≤ dist p.1 p.2} ∪ B
  have hb : B.Finite := (hS.prod hS).subset fun p hp => ⟨hp.1,hp.2.1⟩
  have hc : IsCompact D := (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact.union hb.isCompact
  let T := {U : Set X // IsClopen U}
  let V (U : T) : Set (X×X) := (U : Set X) ×ˢ (U : Set X)ᶜ
  have hcov : D ⊆ ⋃ U, V U := by
    rintro ⟨x,y⟩ hp
    have hy : y ∉ connectedComponent x := by rcases hp with hp|hp; exact fun hy => hd.not_ge (le_trans hp (hdiam x y hy)); exact hp.2.2
    rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at hy
    push Not at hy
    obtain ⟨U,hU⟩ := hy
    exact mem_iUnion.mpr ⟨⟨U.1,U.2.1⟩,U.2.2,hU⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover V (fun U => U.2.isOpen.prod U.2.isClosed.isOpen_compl) hcov
  let code (x : X) (U : t) := U.val.val.boolIndicator x
  have hcode : Continuous code := continuous_pi (fun U => (continuous_boolIndicator_iff_isClopen _).mpr U.val.2)
  let e := Fintype.equivFin (t → Bool)
  let c (x : X) := e (code x)
  have hc' : Continuous c := continuous_of_discreteTopology.comp hcode
  have hgood {x y : X} (he : c x = c y) : (x,y) ∉ D := by
    intro hn
    obtain ⟨U,hU,hx,hy⟩ := mem_iUnion₂.mp (ht hn)
    have H := congrFun (e.injective he) (⟨U,hU⟩ : t)
    change U.1.boolIndicator x = U.1.boolIndicator y at H
    exact hy <| (U.1.mem_iff_boolIndicator y).mpr (H ▸ (U.1.mem_iff_boolIndicator x).mp hx)
  have hsep : IsClosed {z : X×X | c z.1 ≠ c z.2} := (isClosed_discrete ({p : Fin (Fintype.card (t → Bool)) × Fin (Fintype.card (t → Bool)) | p.1 ≠ p.2})).preimage ((hc'.comp continuous_fst).prodMk (hc'.comp continuous_snd))
  obtain ⟨δ,hδ,Hδ⟩ := hsep.isCompact.exists_forall_le' (f := fun p => dist p.1 p.2) (continuous_fst.dist continuous_snd).continuousOn (a := 0)
    (fun p hp => dist_pos.mpr fun h => hp (congrArg c h))
  refine ⟨_,c,δ,hc',hδ,fun x y h => by_contra fun hn => h.not_ge (Hδ (x,y) hn),
    fun x y h => lt_of_not_ge (fun h' => hgood h (Or.inl h')),?_⟩
  exact fun x hx y hy h => not_not.mp fun hn => hgood h (Or.inr ⟨hx,hy,hn⟩)
end Metric

section Normed
variable {E : Type*} [NormedAddCommGroup E] {O C K : Set E}
variable (hO : IsOpen O) (hI : ∀ a ∈ O, ∀ b ∈ O, dist a b ≠ 1)

include hO hI in
theorem avoids_closure {x y : E} (hx : x ∈ O) (hy : y ∈ closure O) : dist x y ≠ 1 := by
  intro h
  let f (t : E) := t-y+x
  have hf : Continuous f := (continuous_id.sub continuous_const).add continuous_const
  have hyf : y ∈ f ⁻¹' O := by simpa [f] using hx
  obtain ⟨q,hq₁,hq₂⟩ := mem_closure_iff.mp hy (f ⁻¹' O) (hO.preimage hf) hyf
  apply hI (f q) hq₁ q hq₂
  change dist (q-y+x) q = 1
  rw [dist_eq_norm, show q-y+x-q=x-y by abel,← dist_eq_norm,h]

include hO hI in
theorem no_crossing (hC : IsPreconnected C) (hCO : C ⊆ closure O) {p x y : E}
    (hp : p ∈ O) (hx : x ∈ C) (hy : y ∈ C) (hpx : dist p x < 1) : dist p y < 1 := by
  by_contra! hn
  obtain ⟨z,hz,he⟩ := hC.intermediate_value hx hy (continuous_const.dist continuous_id).continuousOn (show 1 ∈ Icc (dist p x) (dist p y) from ⟨hpx.le,hn⟩)
  exact avoids_closure hO hI hp (hCO hz) he

include hO hI in
theorem dist_le_one (hC : IsPreconnected C) (hCO : C ⊆ closure O) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) : dist x y ≤ 1 := by
  by_contra! hn
  let ε := min 1 (dist x y - 1)
  have hε : 0 < ε := lt_min zero_lt_one (sub_pos.mpr hn)
  obtain ⟨p,hp,hpx⟩ := Metric.mem_closure_iff.mp (hCO hx) ε hε
  have hpy := no_crossing hO hI hC hCO hp hx hy (by rw [dist_comm]; exact hpx.trans_le (min_le_left ..))
  linarith [dist_triangle x p y, hpx.trans_le (min_le_right 1 (dist x y-1))]

include hO hI in
theorem hue_tags (hK : IsCompact K) (hKO : K ⊆ closure O) {S : Set K} (hS : S.Finite)
    {d : ℝ} (hd : 1 < d) :
    ∃ (n : ℕ) (c : K → Fin n) (δ : ℝ), Continuous c ∧ 0 < δ ∧
      (∀ x y, dist x y < δ → c x = c y) ∧ (∀ x y, c x = c y → dist x y < d) ∧
      (∀ x ∈ S, ∀ y ∈ S, c x = c y → y ∈ connectedComponent x) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply finite_tags hd _ hS
  intro x y hy
  apply dist_le_one hO hI (isPreconnected_connectedComponent.image (fun t : K => (t : E)) continuous_subtype_val.continuousOn) (fun _ ⟨t,_,h⟩ => h ▸ hKO t.2) _ (mem_image_of_mem Subtype.val hy)
  exact mem_image_of_mem Subtype.val mem_connectedComponent

/-- All-hues version. `tag i` is an ordinary natural-valued function on the ambient
space; it is only used on `K i`, where the single scale `δ` works uniformly.
For marked points the result returns an actual connected witness in `K i`. -/
theorem all_hue_tags {ι : Type*} [Fintype ι] [Nonempty ι]
    (O K : ι → Set E) (ho : ∀ i, IsOpen (O i))
    (hi : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    (hk : ∀ i, IsCompact (K i)) (hko : ∀ i, K i ⊆ closure (O i))
    {S : Set E} (hS : S.Finite) {d : ℝ} (hd : 1 < d) :
    ∃ (tag : ι → E → ℕ) (N : ι → ℕ) (δ : ℝ), 0 < δ ∧
      (∀ i x, tag i x ≤ N i) ∧
      (∀ i, ∀ x ∈ K i, ∀ y ∈ K i, dist x y < δ → tag i x = tag i y) ∧
      (∀ i, ∀ x ∈ K i, ∀ y ∈ K i, tag i x = tag i y → dist x y < d) ∧
      (∀ i, ∀ x ∈ K i, ∀ y ∈ K i, x ∈ S → y ∈ S → tag i x = tag i y →
        ∃ C ⊆ K i, IsPreconnected C ∧ x ∈ C ∧ y ∈ C) := by
  classical
  have hf (i : ι) : (((↑) : K i → E) ⁻¹' S).Finite := hS.preimage Subtype.coe_injective.injOn
  choose n c ds hc hds hsmall hlarge hmark using
    fun i => hue_tags (ho i) (hi i) (hk i) (hko i) (hf i) hd
  let tag (i : ι) (x : E) : ℕ := if h : x ∈ K i then c i ⟨x,h⟩ else n i
  let δ := Finset.univ.inf' Finset.univ_nonempty ds
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ => hds i
  have hδi (i : ι) : δ ≤ ds i := Finset.inf'_le ds (Finset.mem_univ i)
  have htag (i : ι) (x : E) (hx : x ∈ K i) : tag i x = (c i ⟨x,hx⟩ : ℕ) := dif_pos hx
  refine ⟨tag,n,δ,hδ,fun i x => ?_,fun i x hx y hy h => ?_,fun i x hx y hy h => ?_,fun i x hx y hy hxs hys h => ?_⟩
  · by_cases hx : x ∈ K i
    · rw [htag i x hx]; exact (c i _).isLt.le
    · simp [tag,hx]
  · rw [htag i x hx,htag i y hy]; exact congrArg Fin.val (hsmall i ⟨x,hx⟩ ⟨y,hy⟩ (h.trans_le (hδi i)))
  · rw [htag i x hx,htag i y hy] at h; exact hlarge i ⟨x,hx⟩ ⟨y,hy⟩ (Fin.ext h)
  · rw [htag i x hx,htag i y hy] at h
    let X := connectedComponent (⟨x,hx⟩ : K i)
    have hC : IsPreconnected X := isPreconnected_connectedComponent
    have hyc := hmark i ⟨x,hx⟩ hxs ⟨y,hy⟩ hys (Fin.ext h)
    exact ⟨Subtype.val '' X,fun _ ⟨t,_,ht⟩ => ht ▸ t.property,hC.image _ continuous_subtype_val.continuousOn,
      ⟨⟨x,hx⟩,mem_connectedComponent,rfl⟩,⟨⟨y,hy⟩,hyc,rfl⟩⟩

end Normed
#print axioms all_hue_tags
end ComponentTags

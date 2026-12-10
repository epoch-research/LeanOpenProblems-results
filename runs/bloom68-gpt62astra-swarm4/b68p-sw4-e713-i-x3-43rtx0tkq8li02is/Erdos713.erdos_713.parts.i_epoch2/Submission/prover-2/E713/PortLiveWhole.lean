import Submission.E713.PortLivePin

/-! # Macro-live endpoint fibers and their taboo bound

A fiber records a reachable live pair only once, regardless of the number of
available `z`. The same taboo is used for every member of a nonarc fiber.
-/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port.LiveProof
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

abbrev M : ℕ := taboo + 2

def locs (G : SimpleGraph V) (t : ℕ) (a b y : V) : Finset V := ports G t a b \ close G t y

def roots (G : SimpleGraph V) (t : ℕ) (a b y : V) : Finset V :=
  univ.filter fun x => x ≠ y ∧ ∃ z ∈ locs G t a b y, G.Adj x z

def fiber (G : SimpleGraph V) (T k t : ℕ) (x y : V) : Finset (V×V) :=
  (Live G T k).filter fun p => y ∈ ports G t p.1 p.2 ∧ x ∈ roots G t p.1 p.2 y

theorem mem_live {T k : ℕ} {p : V×V} (h : p ∈ Live G T k) :
    p.1 ≠ p.2 ∧ T ≤ C G p.1 p.2 ∧ k ≤ (Eligible G 7 p.1 p.2).card := (mem_filter.mp h).2

theorem ports_adj {t : ℕ} {a b y : V} (h : y ∈ ports G t a b) : G.Adj y a ∧ G.Adj y b :=
  let hh := mem_matchCommon.mp (mem_filter.mp h).1
  ⟨hh.1.symm,hh.2.symm⟩

set_option maxHeartbeats 900000 in
/-- Any failure of whole-certificate extension is accounted for by an endpoint
collision, a neighbor of `b` far from `y`, or a large `a,w` codegree. -/
theorem whole_of_clear {T k t : ℕ} {u : ℝ} (hu : 0 ≤ u) (hk : 2*(M : ℝ)*(1+u) < k)
    {a b x y z : V} (hl : (a,b) ∈ Live G T k) (hy : y ∈ ports G t a b)
    (hz : z ∈ locs G t a b y) (hxz : G.Adj x z)
    {W U : Finset V} (hWU : W ⊆ U) (hxU : x ∈ U) (hyU : y ∈ U) (hU : U.card ≤ M)
    (ha : a ∉ U) (hb : b ∉ U)
    (hclear : ∀ w ∈ U, w ∉ close G t y → ¬G.Adj w b ∧ (C G a w : ℝ) ≤ u) :
    Nonempty (Whole (G := G) x y W) := by
  classical
  obtain ⟨hab,_,hsize⟩ := mem_live hl
  change a ≠ b at hab
  obtain ⟨hz',hzfar⟩ := mem_sdiff.mp hz
  obtain ⟨hza,hzb⟩ := ports_adj hz'
  obtain ⟨hya,hyb⟩ := ports_adj hy
  have hzU : z ∉ U := fun h => (hclear _ h hzfar).1 hzb
  let E := Eligible G 7 a b
  let D := U \ close G t y
  let F := D.biUnion (matchCommon G a)
  have hF : (F.card : ℝ) ≤ M*u := calc
    _ ≤ ∑ w ∈ D, (C G a w : ℝ) := by exact_mod_cast (card_biUnion_le (s := D) (t := matchCommon G a))
    _ ≤ ∑ _ ∈ D, u := sum_le_sum fun w hw => (hclear _ (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2).2
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card sdiff_subset).trans hU) hu
  let A := spoiled G t a b y ∪ spoiled G t a b z ∪ U ∪ F
  have hA : A.card < E.card := by
    have h1 := card_union_le (spoiled G t a b y) (spoiled G t a b z)
    have h2 := card_union_le (spoiled G t a b y ∪ spoiled G t a b z) U
    have h3 := card_union_le (spoiled G t a b y ∪ spoiled G t a b z ∪ U) F
    have hy' := (mem_filter.mp hy).2
    have hz'' := (mem_filter.mp hz').2
    change _ ≤ E.card at hy' hz'' hsize
    change A.card ≤ _ at h3
    have h0 : 2*A.card ≤ E.card + 2*U.card + 2*F.card := by omega
    have hr : (2:ℝ)*A.card ≤ E.card + 2*U.card + 2*F.card := by exact_mod_cast h0
    have hU' : (U.card : ℝ) ≤ M := by exact_mod_cast hU
    have hs' : (k : ℝ) ≤ E.card := by exact_mod_cast hsize
    exact Nat.cast_lt.mp (show (A.card : ℝ) < E.card by linarith)
  obtain ⟨c,hc,hcA⟩ := exists_mem_notMem_of_card_lt_card hA
  have hm : c ∉ spoiled G t a b y ∧ c ∉ spoiled G t a b z ∧ c ∉ U ∧ c ∉ F := by
    simpa only [A,mem_union,not_or,and_assoc] using hcA
  change c ∈ Eligible G 7 a b at hc
  let s := pick hc
  obtain ⟨hcb,hac,_⟩ := (mem_filter.mp hc).2
  have avoid (v : V) (hv : v ∈ s.labels) {j : V} (hj : c ∉ spoiled G t a b j) : v ∉ close G t j := by
    have hd : Disjoint (bundle G a b c) (close G t j) := not_not.mp fun H => hj (mem_filter.mpr ⟨hc,H⟩)
    exact disjoint_left.mp hd (by simpa only [bundle,dif_pos hc] using hv)
  have clin : c ∈ s.labels := mem_insert_self ..
  have flin (i) : s.f i ∈ s.labels := mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have glin (i) : s.g i ∈ s.labels := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have hcz : c ≠ z := fun e => avoid c clin hm.2.1 (e ▸ self_close _ _)
  have hfar (v : V) (hv : v ∈ s.labels) (hvU : v ∈ U) : v ∈ D := mem_sdiff.mpr ⟨hvU,avoid v hv hm.1⟩
  have hfU (i) : s.f i ∉ U := fun hi =>
    (hclear _ hi (avoid _ (flin i) hm.1)).1 (s.path i).1.symm
  have hgU (i) : s.g i ∉ U := fun hi => hm.2.2.2 (mem_biUnion.mpr
    ⟨_,hfar _ (glin i) hi,mem_matchCommon.mpr ⟨hac,(s.path i).2.2⟩⟩)
  have tailprop (v : V) (hv : v ∈ List.ofFn s.f ++ List.ofFn s.g) :
      v ∉ U ∧ v ≠ z ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c := by
    rcases List.mem_append.mp hv with hv|hv <;> obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    · exact ⟨hfU i,fun e => avoid _ (flin i) hm.2.1 (e ▸ self_close _ _),
        (s.avoid i).1,(s.avoid i).2.2.1,(s.avoid i).2.2.2.1⟩
    · exact ⟨hgU i,fun e => avoid _ (glin i) hm.2.1 (e ▸ self_close _ _),
        (s.avoid i).2.1,(s.avoid i).2.2.2.2.1,(s.avoid i).2.2.2.2.2⟩
  obtain ⟨hf,hg,hfg⟩ := Sum.elim_injective.mp s.inj
  have htail : (List.ofFn s.f ++ List.ofFn s.g).Nodup := List.nodup_append'.mpr
    ⟨List.nodup_ofFn.mpr hf,List.nodup_ofFn.mpr hg, by
      intro v h1 h2
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h1
      obtain ⟨j,he⟩ := List.mem_ofFn.mp h2
      exact hfg i j he.symm⟩
  have hhead : [z,a,b,c].Nodup := by simp [hza.ne,hzb.ne,hcz.symm,hab,hac.ne,hcb.symm]
  refine ⟨⟨z,a,b,c,s.f,s.g,?_,?_,hxz,hza,hzb,hya,hyb,hac,s.path⟩⟩
  · rw [List.append_assoc]
    refine List.nodup_append'.mpr ⟨hhead,htail,?_⟩
    intro v h1 h2
    have hh := (tailprop v h2).2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    rcases h1 with he|he|he|he
    exacts [hh.1 he,hh.2.1 he,hh.2.2.1 he,hh.2.2.2 he]
  · intro v hv
    rw [List.append_assoc] at hv
    have hn : v ∉ U := by
      rcases List.mem_append.mp hv with hv|hv
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl|rfl|rfl
        exacts [hzU,ha,hb,hm.2.2.1]
      · exact (tailprop _ hv).1
    exact ⟨fun hw => hn (hWU hw),fun e => hn (e ▸ hxU),fun e => hn (e ▸ hyU)⟩

/-- Restrict one coordinate of any subfamily of live pairs. -/
theorem fst_bound {T k B : ℕ} (hB : ∀ v, (nearF G v T).card ≤ B)
    {P : Finset (V×V)} (hP : P ⊆ Live G T k) (A : Finset V) :
    (P.filter fun p => p.1 ∈ A).card ≤ B*A.card := by
  classical
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun p hp => (mem_filter.mp hp).2)
  intro a _
  apply (card_le_card_of_injOn (t := nearF G a T) Prod.snd ?_ ?_).trans (hB a)
  · intro p hp
    have e := (mem_filter.mp hp).2
    obtain ⟨hn,hC,_⟩ := mem_live (hP (mem_filter.mp (mem_filter.mp hp).1).1)
    subst_vars
    exact mem_filter.mpr ⟨mem_univ _,hn,hC⟩
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he

theorem snd_bound {T k B : ℕ} (hB : ∀ v, (nearF G v T).card ≤ B)
    {P : Finset (V×V)} (hP : P ⊆ Live G T k) (A : Finset V) :
    (P.filter fun p => p.2 ∈ A).card ≤ B*A.card := by
  classical
  apply card_le_mul_card_image_of_maps_to (f := Prod.snd) (fun p hp => (mem_filter.mp hp).2)
  intro b _
  apply (card_le_card_of_injOn (t := nearF G b T) Prod.fst ?_ ?_).trans (hB b)
  · intro p hp
    have e := (mem_filter.mp hp).2
    obtain ⟨hn,hC,_⟩ := mem_live (hP (mem_filter.mp (mem_filter.mp hp).1).1)
    subst_vars
    exact mem_filter.mpr ⟨mem_univ _,hn.symm,(C_swap G p.1 p.2) ▸ hC⟩
  · intro p hp q hq he
    exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

end E713.Port.LiveProof

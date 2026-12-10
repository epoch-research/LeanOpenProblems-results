import FormalConjecturesUtil

/-!
# Rounding approximate translations of a separated finite set

The metric is only a pseudometric on the ambient group. Separation is used on
finite sets of representatives, not on the whole space.
-/

namespace Erdos713.RoundGroup

variable {α : Type*} [Group α] [PseudoMetricSpace α]

/-- A permutation extending a partial matching for left translation by `g`.
On a proportion at least `q` of the points it makes an error at most `r`. -/
private def Matches (A : Finset α) (g : α) (r q : ℝ) : Prop :=
  ∃ p : Equiv.Perm A, ∃ S : Finset A, q * A.card ≤ S.card ∧
    ∀ u ∈ S, dist (g * (u : α)) (p u : α) ≤ r

private lemma matches_of_close
    (hl : ∀ x y z : α, dist (x * y) (x * z) = dist y z)
    {A : Finset α} (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (0.9 : ℝ) ≤ dist x y)
    {a : α} {U : Finset α} (hU : U ⊆ A) (hcard : (0.99 : ℝ) * A.card ≤ U.card)
    (hc : ∀ u ∈ U, ∃ v ∈ A, dist (a * u) v ≤ (0.001 : ℝ)) :
    Matches A a 0.001 0.99 := by
  classical
  have hv (u : U) : ∃ v : A, dist (a * (u : α)) (v : α) ≤ 0.001 := by
    obtain ⟨v, hv, h⟩ := hc u u.property
    exact ⟨⟨v, hv⟩, h⟩
  choose f hf using hv
  let i : U ↪ A := ⟨fun u => ⟨u, hU u.property⟩, fun x y h => Subtype.ext (congrArg (fun z : A => (z : α)) h)⟩
  have hinj : Function.Injective f := by
    intro x y he
    by_contra hne
    have hxy := hs x (hU x.property) y (hU y.property) (fun e => hne (Subtype.ext e))
    have ht := dist_triangle_right (a * (x : α)) (a * (y : α)) (f y : α)
    rw [hl] at ht
    have hx := hf x
    rw [he] at hx
    linarith [hf y]
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair i f i.injective hinj
  refine ⟨p, Finset.univ.map i, ?_, ?_⟩
  · simpa using hcard
  · intro u hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hu
    rw [hp]
    exact hf w

private lemma matches_inv
    (hl : ∀ x y z : α, dist (x * y) (x * z) = dist y z)
    {A : Finset α} {g : α} {r q : ℝ} (h : Matches A g r q) : Matches A g⁻¹ r q := by
  classical
  obtain ⟨p, S, hS, hp⟩ := h
  refine ⟨p.symm, S.map p.toEmbedding, by simpa using hS, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  rw [← hl g, mul_inv_cancel_left, dist_comm]
  exact hp u hu

private lemma card_inter_lower {β : Type*} [Fintype β] [DecidableEq β] (S T : Finset β) :
    (S.card : ℝ) + T.card - Fintype.card β ≤ (S ∩ T).card := by
  rw [Finset.cast_card_inter]
  have h : ((S ∪ T).card : ℝ) ≤ Fintype.card β := by exact_mod_cast Finset.card_le_univ _
  linarith

private lemma matches_mul
    (hl : ∀ x y z : α, dist (x * y) (x * z) = dist y z)
    {A : Finset α} {g h : α} {r s q t : ℝ} (hg : Matches A g r q) (hh : Matches A h s t) :
    Matches A (g*h) (s+r) (q+t-1) := by
  classical
  obtain ⟨p, S, hS, hp⟩ := hg
  obtain ⟨k, T, hT, hk⟩ := hh
  refine ⟨k.trans p, T ∩ S.map k.symm.toEmbedding, ?_, ?_⟩
  · have hi := card_inter_lower T (S.map k.symm.toEmbedding)
    simp only [Finset.card_map, Fintype.card_coe] at hi
    linarith only [hi, hS, hT]
  · intro u hu
    obtain ⟨huT, huS⟩ := Finset.mem_inter.mp hu
    obtain ⟨v, hv, he⟩ := Finset.mem_map.mp huS
    have hku : k u = v := by rw [← he]; simp
    change dist ((g * h) * (u : α)) (p (k u) : α) ≤ s + r
    calc
      _ ≤ dist (g * (h * (u : α))) (g * (k u : α)) + dist (g * (k u : α)) (p (k u) : α) := by
        rw [mul_assoc]; apply dist_triangle
      _ ≤ s + r := by rw [hl]; exact add_le_add (hk u huT) (hp (k u) (hku ▸ hv))

/-- The difference set. -/
private noncomputable def diffs (A : Finset α) : Finset α := by
  classical
  exact Finset.image₂ (fun x y : α => x * y⁻¹) A A

omit [PseudoMetricSpace α] in
private lemma mem_diffs {A : Finset α} {g : α} :
    g ∈ diffs A ↔ ∃ a ∈ A, ∃ b ∈ A, a * b⁻¹ = g := by
  classical
  apply Finset.mem_image₂

private lemma diffs_matches
    (hl : ∀ x y z : α, dist (x * y) (x * z) = dist y z)
    {A : Finset α} (hm : ∀ a ∈ A, Matches A a 0.001 0.99)
    {g : α} (hg : g ∈ diffs A) : Matches A g 0.002 0.98 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_diffs.mp hg
  convert matches_mul hl (hm a ha) (matches_inv hl (hm b hb)) using 1 <;> norm_num

private lemma diffs_approx_mul
    (hl : ∀ x y z : α, dist (x * y) (x * z) = dist y z)
    (hr : ∀ x y z : α, dist (y * x) (z * x) = dist y z)
    {A : Finset α} (hn : 0 < A.card)
    {g h : α} (hg : Matches A g 0.002 0.98) (hh : Matches A h 0.002 0.98) :
    ∃ t ∈ diffs A, dist (g * h) t ≤ 0.004 := by
  classical
  obtain ⟨p, S, hS, hp⟩ := matches_mul hl hg hh
  have hn' : (0 : ℝ) < A.card := by exact_mod_cast hn
  have hS' : (0 : ℝ) < S.card := by linarith
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < S.card by exact_mod_cast hS')
  refine ⟨(p u : α) * (u : α)⁻¹, mem_diffs.mpr ⟨p u, (p u).property, u, u.property, rfl⟩, ?_⟩
  rw [← hr (u : α) (g*h), inv_mul_cancel_right]
  linarith [hp u hu]

/-- Distances in the difference set cannot fall between `.004` and `.5`: two
matches at a common source must then have identical targets by separation. -/
private lemma diffs_gap
    (hr : ∀ x y z : α, dist (y * x) (z * x) = dist y z)
    {A : Finset α} (hn : 0 < A.card)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (0.9 : ℝ) ≤ dist x y)
    {g h : α} (hg : Matches A g 0.002 0.98) (hh : Matches A h 0.002 0.98)
    (hd : dist g h < 0.5) : dist g h ≤ 0.004 := by
  classical
  obtain ⟨p, S, hS, hp⟩ := hg
  obtain ⟨k, T, hT, hk⟩ := hh
  have hST := card_inter_lower S T
  rw [Fintype.card_coe] at hST
  have hn' : (0 : ℝ) < A.card := by exact_mod_cast hn
  have hST' : (0 : ℝ) < (S ∩ T).card := by linarith
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (S ∩ T).card by exact_mod_cast hST')
  have h₁ := hp u (Finset.mem_inter.mp hu).1
  have h₂ := hk u (Finset.mem_inter.mp hu).2
  have he : (p u : α) = (k u : α) := by
    by_contra hne
    have hsep := hs (p u) (p u).property (k u) (k u).property hne
    have htri := dist_triangle4 (p u : α) (g * (u : α)) (h * (u : α)) (k u : α)
    rw [dist_comm (p u : α) (g * (u : α)), hr] at htri
    linarith
  rw [he] at h₁
  have htri := dist_triangle_right (g * (u : α)) (h * (u : α)) (k u : α)
  rw [hr] at htri
  linarith

omit [Group α] in
/-- A finite separated cover (one representative per cluster when there is a gap). -/
private lemma separated_cover (T : Finset α) :
    ∃ C : Finset α, C ⊆ T ∧ (C : Set α).Pairwise (fun x y => (0.5 : ℝ) ≤ dist x y) ∧
      ∀ t ∈ T, ∃ c ∈ C, dist t c < (0.5 : ℝ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert t T _ ih =>
    obtain ⟨C, hsub, hsep, hcov⟩ := ih
    by_cases h : ∃ c ∈ C, dist t c < (0.5 : ℝ)
    · refine ⟨C, hsub.trans (Finset.subset_insert ..), hsep, ?_⟩
      exact (Finset.forall_mem_insert ..).mpr ⟨h, hcov⟩
    · refine ⟨insert t C, Finset.insert_subset_insert t hsub, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hsep, fun c hc _ => ?_⟩
        have htc : 0.5 ≤ dist t c := le_of_not_gt (fun e => h ⟨c, hc, e⟩)
        exact ⟨htc, dist_comm t c ▸ htc⟩
      · refine (Finset.forall_mem_insert ..).mpr ⟨⟨t, Finset.mem_insert_self .., by norm_num⟩, ?_⟩
        intro x hx
        obtain ⟨c, hc, hxc⟩ := hcov x hx
        exact ⟨c, Finset.mem_insert_of_mem hc, hxc⟩

/-- Realize the quotient by the `.004`-clusters as a set of representatives.
Rounding once for the product in the difference set and once to a representative
costs `.008`.  All group laws have error strictly below the separation. -/
private lemma induce_group
    (hl : ∀ x y z : α, dist (x * y) (x * z) = dist y z)
    (hr : ∀ x y z : α, dist (y * x) (z * x) = dist y z)
    (C : Finset α) (huniq : ∀ x y : C, dist (x : α) (y : α) < 0.5 → x = y)
    (hone : ∃ e : C, dist (e : α) 1 ≤ 0.004)
    (hinv : ∀ x : C, ∃ y : C, dist (y : α) (x : α)⁻¹ ≤ 0.004)
    (hmul : ∀ x y : C, ∃ z : C, dist (z : α) ((x : α) * (y : α)) ≤ 0.008) :
    ∃ gr : Group C, letI := gr
                    dist ((1 : C) : α) 1 ≤ 0.004 ∧
                    ∀ x y : C, dist ((x * y : C) : α) ((x : α) * (y : α)) ≤ 0.008 := by
  classical
  obtain ⟨e, he⟩ := hone
  choose i hi using hinv
  choose m hm using hmul
  have hassoc (x y z : C) : m (m x y) z = m x (m y z) := by
    apply huniq
    have h₁ := dist_triangle (m (m x y) z : α) ((m x y : α) * (z : α)) (((x : α) * (y : α)) * z)
    have h₂ := dist_triangle (m x (m y z) : α) ((x : α) * (m y z : α)) ((x : α) * ((y : α) * z))
    rw [hr, mul_assoc] at h₁
    rw [hl] at h₂
    linarith only [dist_triangle_right (m (m x y) z : α) (m x (m y z) : α) ((x : α) * ((y : α) * z)),
      h₁, h₂, hm x y, hm y z, hm (m x y) z, hm x (m y z)]
  have hunit (x : C) : m e x = x := by
    apply huniq
    have hr' := hr (x : α) (e : α) 1
    rw [one_mul] at hr'
    linarith only [he, hr', hm e x, dist_triangle (m e x : α) ((e : α) * (x : α)) (x : α)]
  have hcancel (x : C) : m (i x) x = e := by
    apply huniq
    have hr' := hr (x : α) (i x : α) (x : α)⁻¹
    rw [inv_mul_cancel] at hr'
    have h₁ := dist_triangle (m (i x) x : α) ((i x : α) * (x : α)) 1
    linarith only [he, hr', hi x, h₁, hm (i x) x, dist_triangle_right (m (i x) x : α) (e : α) 1]
  let _ : Mul C := ⟨m⟩
  let _ : One C := ⟨e⟩
  let _ : Inv C := ⟨i⟩
  exact ⟨Group.ofLeftAxioms (G := C) hassoc hunit hcancel, he, hm⟩

/-- Distinct representatives have disjoint sets of ordered matches in `A × A`. -/
private lemma representatives_card
    (hr : ∀ x y z : α, dist (y * x) (z * x) = dist y z)
    {A C : Finset α} (hn : 0 < A.card)
    (huniq : ∀ x y : C, dist (x : α) (y : α) < 0.5 → x = y)
    (hm : ∀ c : C, Matches A (c : α) 0.002 0.98) :
    (C.card : ℝ) ≤ 1.1 * A.card := by
  classical
  choose p S hS hp using hm
  let F : (Σ c : C, ↥(S c)) → A × A := fun ⟨c, u⟩ => (u.val, p c u.val)
  have hinj : Function.Injective F := by
    rintro ⟨c,u⟩ ⟨d,v⟩ he
    have huv : u.val = v.val := congrArg Prod.fst he
    have hpuv : p c u.val = p d v.val := congrArg Prod.snd he
    have h₁ := hp c u.val u.property
    have h₂ := hp d v.val v.property
    rw [← huv] at hpuv h₂
    rw [hpuv] at h₁
    have h₃ := dist_triangle_right ((c : α) * (u.val : α)) ((d : α) * (u.val : α)) (p d u.val : α)
    rw [hr] at h₃
    have hcd := huniq c d (by linarith only [h₁, h₂, h₃])
    subst d
    exact congrArg (Sigma.mk c) (Subtype.ext huv)
  have hbound := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe] at hbound
  have hbound' : ∑ c : C, ((S c).card : ℝ) ≤ A.card * (A.card : ℝ) := by exact_mod_cast hbound
  have hcount : (C.card : ℝ) * (0.98 * A.card) ≤ A.card * (A.card : ℝ) := calc
    _ = ∑ _ : C, (0.98 : ℝ) * A.card := by simp
    _ ≤ ∑ c : C, ((S c).card : ℝ) := Finset.sum_le_sum fun c _ => hS c
    _ ≤ _ := hbound'
  have hn' : (0 : ℝ) < A.card := by exact_mod_cast hn
  have hcount' : 0.98 * C.card ≤ (A.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hn').mp
    linarith only [hcount]
  linarith

/-- Build the rounded group and the injection `a ↦ [a*b⁻¹]`. -/
private lemma rounding_model
    (hl : ∀ x y z : α, dist (x * y) (x * z) = dist y z)
    (hr : ∀ x y z : α, dist (y * x) (z * x) = dist y z)
    {A : Finset α} (hn : 0 < A.card)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (0.9 : ℝ) ≤ dist x y)
    (hm : ∀ a ∈ A, Matches A a 0.001 0.99) {b : α} (hb : b ∈ A) :
    ∃ (C : Finset α) (gr : Group C), letI := gr
      ∃ f : A ↪ C, (C.card : ℝ) ≤ 1.1 * A.card ∧
        (∀ a : A, dist (f a : α) ((a : α) * b⁻¹) ≤ 0.004) ∧
        (∀ x y : C, dist (x : α) (y : α) < 0.5 → x = y) ∧
        dist ((1 : C) : α) 1 ≤ 0.004 ∧
        ∀ x y : C, dist ((x * y : C) : α) ((x : α) * (y : α)) ≤ 0.008 := by
  classical
  have hT := fun (t : α) (ht : t ∈ diffs A) => diffs_matches hl hm ht
  obtain ⟨C, sub, sep, cov⟩ := separated_cover (diffs A)
  have uniq (x y : C) (h : dist (x : α) (y : α) < 0.5) : x = y := by
    by_contra hh
    exact h.not_ge (sep x.property y.property (fun e => hh (Subtype.ext e)))
  have cover (t : α) (ht : t ∈ diffs A) : ∃ c : C, dist (c : α) t ≤ 0.004 := by
    obtain ⟨c, hc, hd⟩ := cov t ht
    refine ⟨⟨c, hc⟩, diffs_gap hr hn hs (hT c (sub hc)) (hT t ht) ?_⟩
    rwa [dist_comm]
  have oneC : ∃ e : C, dist (e : α) 1 ≤ 0.004 :=
    cover 1 (mem_diffs.mpr ⟨b, hb, b, hb, mul_inv_cancel b⟩)
  have invC (x : C) : ∃ y : C, dist (y : α) (x : α)⁻¹ ≤ 0.004 := by
    apply cover
    obtain ⟨u, hu, v, hv, he⟩ := mem_diffs.mp (sub x.property)
    exact mem_diffs.mpr ⟨v, hv, u, hu, by rw [← he, mul_inv_rev, inv_inv]⟩
  have hmC (x : C) := hT x (sub x.property)
  have mulC (x y : C) : ∃ z : C, dist (z : α) ((x : α) * (y : α)) ≤ 0.008 := by
    obtain ⟨t, ht, hd⟩ := diffs_approx_mul hl hr hn (hmC x) (hmC y)
    obtain ⟨z, hz⟩ := cover t ht
    exact ⟨z, by linarith only [hd, hz, dist_triangle_right (z : α) ((x : α) * (y : α)) t]⟩
  obtain ⟨gr, hgr⟩ := induce_group hl hr C uniq oneC invC mulC
  have emb (a : A) := cover ((a : α) * b⁻¹) (mem_diffs.mpr ⟨a, a.property, b, hb, rfl⟩)
  choose f hf using emb
  have inj : Function.Injective f := by
    intro x y hxy
    by_contra hh
    have hsep := hs x x.property y y.property (fun e => hh (Subtype.ext e))
    have htri := dist_triangle_left ((x : α) * b⁻¹) ((y : α) * b⁻¹) (f y : α)
    rw [hr] at htri
    have hx := hf x
    rw [hxy] at hx
    linarith only [hx, hf y, htri, hsep]
  exact ⟨C, gr, ⟨f, inj⟩, representatives_card hr hn uniq hmC, hf, uniq, hgr⟩

/-- A set occupying more than half of a finite group has full difference set. -/
private lemma full_diffs {G : Type*} [Group G] [Fintype G] {S : Finset G}
    (h : Fintype.card G < 2 * S.card) (g : G) :
    ∃ x ∈ S, ∃ y ∈ S, g = x * y⁻¹ := by
  classical
  let p := Equiv.mulLeft g
  have hsum : (Finset.univ : Finset G).card < S.card + (S.map p.toEmbedding).card := by
    simp only [Finset.card_univ, Finset.card_map]
    omega
  obtain ⟨x, hx⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ S) (Finset.subset_univ _) hsum
  obtain ⟨hx, hx'⟩ := Finset.mem_inter.mp hx
  obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx'
  change g * y = x at he
  exact ⟨x, hx, y, hy, by rw [← he, mul_inv_cancel_right]⟩

/-- If more than three quarters of a finite group square to one, it is
abelian of exponent dividing two. The strict inequality matters. -/
theorem elementary_of_three_quarters {G : Type*} [Group G] [Fintype G]
    (I : Finset G) (hsize : 3 * Fintype.card G < 4 * I.card)
    (hsq : ∀ x ∈ I, x ^ 2 = 1) : (∀ x y : G, Commute x y) ∧ ∀ x : G, x ^ 2 = 1 := by
  classical
  have hIH : Fintype.card G < 2 * I.card := by omega
  have hi (x : G) (hx : x ∈ I) : x⁻¹ = x :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsq x hx)
  have hcent (a : G) (ha : a ∈ I) (g : G) : Commute a g := by
    let p := Equiv.mulLeft a
    let S := I ∩ I.map p.symm.toEmbedding
    have hS : Fintype.card G < 2 * S.card := by
      have h₁ := Finset.card_union_add_card_inter I (I.map p.symm.toEmbedding)
      have h₂ := Finset.card_le_univ (I ∪ I.map p.symm.toEmbedding)
      simp only [Finset.card_map] at h₁
      dsimp only [S]
      omega
    have hc (z : G) (hz : z ∈ S) : Commute a z := by
      obtain ⟨hz, hz'⟩ := Finset.mem_inter.mp hz
      have haz : a * z ∈ I := by
        obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hz'
        change p z ∈ I
        rw [← he]
        simpa using hw
      change a * z = z * a
      calc
        _ = (a * z)⁻¹ := (hi _ haz).symm
        _ = _ := by rw [mul_inv_rev, hi z hz, hi a ha]
    obtain ⟨x, hx, y, hy, rfl⟩ := full_diffs hS g
    exact (hc x hx).mul_right (hc y hy).inv_right
  constructor
  · intro g z
    obtain ⟨x, hx, y, hy, rfl⟩ := full_diffs hIH g
    exact ((hcent x hx z).symm.mul_right (hcent y hy z).symm.inv_right).symm
  · intro g
    obtain ⟨x, hx, y, hy, rfl⟩ := full_diffs hIH g
    rw [hi y hy, (hcent x hx y).mul_pow, hsq x hx, hsq y hy, one_mul]

/-- Quantitative finite group rounding for a bi-invariant pseudometric. -/
theorem round_card {α : Type*} [Group α] [PseudoMetricSpace α]
    (hleft : ∀ x y z : α, dist (x * y) (x * z) = dist y z)
    (hright : ∀ x y z : α, dist (y * x) (z * x) = dist y z)
    (A : Finset α) (hpos : 0 < A.card)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (0.9 : ℝ) ≤ dist x y)
    (hclose : ∀ a ∈ A, ∃ U : Finset α, U ⊆ A ∧
      (0.99 : ℝ) * A.card ≤ U.card ∧
      ∀ u ∈ U, ∃ v ∈ A, dist (a * u) v ≤ (0.001 : ℝ))
    (b : α) (hb : b ∈ A)
    (hsq : ∃ U : Finset α, U ⊆ A ∧ (0.99 : ℝ) * A.card ≤ U.card ∧
      ∀ a ∈ U, dist ((a * b⁻¹)^2) 1 ≤ (0.001 : ℝ)) :
    ∃ k : ℕ, (A.card : ℝ) ≤ (2^k : ℕ) ∧ (2^k : ℝ) ≤ 1.1 * A.card := by
  classical
  have hm (a : α) (ha : a ∈ A) : Matches A a 0.001 0.99 := by
    obtain ⟨U, hU, hc, hh⟩ := hclose a ha
    exact matches_of_close hleft hsep hU hc hh
  obtain ⟨C, gr, f, hupper, hf, uniq, he, hmul⟩ := rounding_model hleft hright hpos hsep hm hb
  let _ : Group C := gr
  have hsqf (a : A) (h : dist (((a : α) * b⁻¹)^2) 1 ≤ 0.001) : f a ^ 2 = 1 := by
    let t := (a : α) * b⁻¹
    have ht : dist (f a : α) t ≤ 0.004 := hf a
    have hprod := dist_triangle ((f a : α) * (f a : α)) (t * (f a : α)) (t * t)
    rw [hright, hleft] at hprod
    change dist (t^2) 1 ≤ _ at h
    rw [pow_two] at h
    rw [pow_two]
    apply uniq
    have h₁ := dist_triangle4 ((f a * f a : C) : α) ((f a : α) * (f a : α)) (t*t) 1
    have h₂ := dist_triangle_right ((f a * f a : C) : α) ((1 : C) : α) 1
    linarith only [hmul (f a) (f a), ht, he, hprod, h, h₁, h₂]
  obtain ⟨U, hU, hfrac, hgood⟩ := hsq
  let i : U ↪ A := ⟨fun u => ⟨u, hU u.property⟩, fun x y e =>
    Subtype.ext (congrArg (fun z : A => (z : α)) e)⟩
  let I := Finset.univ.map (i.trans f)
  have hI : I.card = U.card := by simp [I]
  have enough : 3 * Fintype.card C < 4 * I.card := by
    rw [Fintype.card_coe, hI]
    have hn : (0 : ℝ) < A.card := by exact_mod_cast hpos
    exact_mod_cast (show (3 : ℝ) * C.card < 4 * U.card by linarith only [hupper, hfrac, hn])
  have hinv : ∀ x ∈ I, x ^ 2 = 1 := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact hsqf (i a) (hgood a a.property)
  have hexp := (elementary_of_three_quarters I enough hinv).2
  have htwo : IsPGroup 2 C := isPGroup_iff_pow_pow_eq_one.mpr fun x => ⟨1, by simpa using hexp x⟩
  obtain ⟨k, hk⟩ := htwo.exists_card_eq
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hk
  have hlow : A.card ≤ C.card := by simpa using Fintype.card_le_of_injective f f.injective
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast hk ▸ hlow
  · simpa only [hk, Nat.cast_pow, Nat.cast_ofNat] using hupper

/-- Bare-distance version for applications (for example a normalized Hamming
distance) with no registered metric or topology. Nonnegativity follows from
`dself`, `dsymm` and `dtri`, so need not be supplied. -/
theorem round_card_of_dist {α : Type*} [Group α] (d : α → α → ℝ)
    (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)
    (dtri : ∀ x y z, d x z ≤ d x y + d y z)
    (hleft : ∀ x y z : α, d (x * y) (x * z) = d y z)
    (hright : ∀ x y z : α, d (y * x) (z * x) = d y z)
    (A : Finset α) (hpos : 0 < A.card)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (0.9 : ℝ) ≤ d x y)
    (hclose : ∀ a ∈ A, ∃ U : Finset α, U ⊆ A ∧
      (0.99 : ℝ) * A.card ≤ U.card ∧
      ∀ u ∈ U, ∃ v ∈ A, d (a * u) v ≤ (0.001 : ℝ))
    (b : α) (hb : b ∈ A)
    (hsq : ∃ U : Finset α, U ⊆ A ∧ (0.99 : ℝ) * A.card ≤ U.card ∧
      ∀ a ∈ U, d ((a * b⁻¹)^2) 1 ≤ (0.001 : ℝ)) :
    ∃ k : ℕ, (A.card : ℝ) ≤ (2^k : ℕ) ∧ (2^k : ℝ) ≤ 1.1 * A.card := by
  let _ : PseudoMetricSpace α := { dist := d, dist_self := dself, dist_comm := dsymm, dist_triangle := dtri }
  exact round_card hleft hright A hpos hsep hclose b hb hsq

end Erdos713.RoundGroup


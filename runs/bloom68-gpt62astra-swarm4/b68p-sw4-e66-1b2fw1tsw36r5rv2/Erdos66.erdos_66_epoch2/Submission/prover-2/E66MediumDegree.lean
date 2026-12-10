import Submission.E66MediumWindow

/-! # Actual Bernoulli-key degree of the realized medium edges

One top reading per new epoch suffices, shared by all its possible old partners. It
recovers the reflected old-grid quotient, not the old tag. In particular this proof
does not count a single uniform right key as one physical site.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66BiGate E66Near E66NearCaps E66Certificate Finset
open scoped Classical
namespace E66Medium

/-- Installs the one raw top slab without changing any table, price or layout. -/
def withTop (P : SitePlan) (span : ℕ → ℕ) : SitePlan :=
  {P with extra := fun t ↦ insert (topSlot P span t) (P.extra t)}

@[simp] theorem top_mem_withTop (P : SitePlan) (span : ℕ → ℕ) (t : ℕ) :
    topSlot (withTop P span) span t ∈ (withTop P span).extra t := mem_insert_self ..

variable {P : SitePlan} {n k M B : ℕ} {S T : Finset ℕ} {del : Address → Address → Finset Link}

lemma addr_of_key {a b : ℕ} (h : P.key a = P.key b) : P.addr a = P.addr b := by
  obtain ⟨ht,hj,hi⟩ := SitePlan.keyAt_info h
  exact Prod.ext ht (Prod.ext hj hi)

/-- Equality of the **encoded naturals** reads a specified raw field by its injective
physical slot ID (not by position in a list or a tag-recovery hypothesis). -/
lemma extra_of_keyAt {t a b : ℕ} {s : Slot} (hk : P.keyAt t a = P.keyAt t b) (hs : s ∈ P.extra t) :
    s.value a = s.value b := by
  have ho := congrArg (fun o : Observation ↦ o.2.2.2.2.2) ((P.keyAt_eq_iff ..).mp hk)
  change (P.extra t).image (fun s ↦ (s.id,s.value a)) = (P.extra t).image (fun s ↦ (s.id,s.value b)) at ho
  have hval := mem_image_of_mem (fun z : Slot ↦ (z.id,z.value a)) hs
  rw [ho] at hval
  obtain ⟨z,_,he⟩ := mem_image.mp hval
  obtain rfl := Slot.id_injective (congrArg Prod.fst he : z.id = s.id)
  exact (congrArg Prod.snd he).symm

/-- High quotient plus the slab modulo its radix reconstructs the absolute integer
quotient at the slab bottom. Any higher old-grid division follows by division again. -/
theorem div_old_of_keyAt {t l b b' : ℕ} {span : ℕ → ℕ} (hk : P.keyAt t b = P.keyAt t b')
    (hm : topSlot P span t ∈ P.extra t) (hl : (topSlot P span t).start ≤ 2*(P.layout l).half) :
    b/(P.layout l).period = b'/(P.layout l).period := by
  let s := topSlot P span t
  have hstop : s.start+s.bits = 2*(P.layout t).half := Nat.add_sub_of_le (Nat.sub_le ..)
  have hval : b/2^s.start % 2^s.bits = b'/2^s.start % 2^s.bits := extra_of_keyAt hk hm
  have hj : b/2^s.start/2^s.bits = b'/2^s.start/2^s.bits := by
    simp only [Nat.div_div_eq_div_mul,← pow_add,hstop]
    exact (SitePlan.keyAt_info hk).2.1
  have hbase : b/2^s.start = b'/2^s.start := calc
    _ = _ := (Nat.mod_add_div (b/2^s.start) (2^s.bits)).symm
    _ = _ := by rw [hval,hj,Nat.mod_add_div]
  have he : 2*(P.layout l).half = s.start + (2*(P.layout l).half - s.start) := (Nat.add_sub_of_le hl).symm
  unfold Layout.period
  rw [he,pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,hbase]

/-- Separation of the *two whole key sets*, stronger than absence of coin loops. -/
theorem keys_separated (hs : Sites P n S) : ∀ a ∈ S, ∀ b ∈ S, P.key a ≠ P.key (n-b) :=
  fun a ha b hb he ↦ (disjoint_iff ..).mp hs.sep a ha b hb (addr_of_key he)

abbrev realized (P : SitePlan) (n : ℕ) (S : Finset ℕ) (x : P.Master) := S ∩ (P.host (P.shift x)).pool n

/-- The `f100`-shaped frozen bound also counts *raw realized records* at a fixed pair
of addresses. This use is pointwise on the master table, with no independence or units. -/
theorem card_realized_cell (hc : Cap P n S del (C_B P n S B)) (x : P.Master) (d e : Address) :
    (cell P n (realized P n S x) d e).card ≤ B := by
  by_cases hocc : (cell P n (realized P n S x) d e).Nonempty
  · obtain ⟨a,ha⟩ := hocc
    obtain ⟨hs,hd,he⟩ := mem_cell.mp ha
    have hs' := (mem_inter.mp hs).1
    have hK := K_le hc (hd ▸ mem_image_of_mem P.addr hs') (he ▸ mem_image_of_mem (fun b ↦ P.addr (n-b)) hs') (x d) (x e)
    have hne : (cell P n S d e).Nonempty := ⟨a,mem_cell.mpr ⟨hs',hd,he⟩⟩
    rw [C_B,if_pos hne] at hK
    apply le_trans (card_le_card ?_) hK
    intro b hb
    obtain ⟨hb',rfl,rfl⟩ := mem_cell.mp hb
    obtain ⟨hbS,hpool⟩ := mem_inter.mp hb'
    have hh := (mem_filter.mp hpool).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_cell.mpr ⟨hbS,rfl,rfl⟩,(P.mem_carrier_shift x _).mp hh.2.2⟩,
      (P.mem_carrier_shift x _).mp hh.2.1⟩
  · simp [not_nonempty_iff_eq_empty.mp hocc]

/-- Reflected sites with ONE fixed quotient on grid `q_t` and fixed old era `t` hit at
most two old macros, and at most `M` true tags per macro. -/
theorem card_lefts_of_quot {A : Finset ℕ} {j t : ℕ} (h : ∀ a ∈ A, a ≤ n ∧ P.era a = t ∧
    (n-a)/(P.layout t).period = j ∧ TagOK P M a) : (lefts P A).card ≤ 2*M := by
  let q := (P.layout t).period
  let lo := n - (j+1)*q
  let decode (z : ℕ × ℕ) : Address := (t,lo/q+z.1,z.2)
  suffices (lefts P A).card ≤ (range 2 ×ˢ range M).card by simpa using this
  apply card_le_card_of_surjOn decode
  intro d hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  obtain ⟨han,ht,hj,hM⟩ := h a ha
  have hq : 0 < q := (P.layout t).period_pos
  have hb := (Nat.div_eq_iff hq).mp hj
  have hlo : lo ≤ a ∧ a ≤ lo+q := by dsimp only [lo]; rw [add_mul,one_mul]; omega
  have h₀ : lo/q ≤ a/q := Nat.div_le_div_right hlo.1
  have h₁ : a/q ≤ lo/q+1 := (Nat.div_le_div_right hlo.2).trans_eq (Nat.add_div_right _ hq)
  refine ⟨(a/q-lo/q,P.tag (P.era a) a),mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_range.mpr ((Nat.mod_lt _ hM.1).trans_le hM.2)⟩,?_⟩
  change (t,lo/q+(a/q-lo/q),_) = (P.era a,P.idx (P.era a) a,_)
  rw [Nat.add_sub_of_le h₀,ht]; rfl

/-- All records of a fixed left key use one old address, including across both new eras. -/
theorem card_left_key (hc : Cap P n S del (C_B P n S B)) (x : P.Master)
    (hnbr : ∀ d, (rowNbr P n S d).card ≤ 4*M) (u : ℕ) :
    ((realized P n S x).filter (fun a ↦ P.key a = u)).card ≤ B*(4*M) := by
  let A := (realized P n S x).filter (fun a ↦ P.key a = u)
  by_cases hA : A.Nonempty
  · obtain ⟨a,ha⟩ := hA
    have hd (b : ℕ) (hb : b ∈ A) : P.addr b = P.addr a :=
      addr_of_key ((mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm)
    have hsub : rights P n A ⊆ rowNbr P n S (P.addr a) := by
      rintro e he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp he
      exact mem_rowNbr.mpr ⟨b,mem_cell.mpr ⟨(mem_inter.mp (mem_filter.mp hb).1).1,hd b hb,rfl⟩⟩
    apply (A.card_le_mul_card_image (f := fun b ↦ P.addr (n-b)) B _).trans
    · exact Nat.mul_le_mul_left _ ((card_le_card hsub).trans (hnbr _))
    · intro e _
      apply le_trans (card_le_card ?_) (card_realized_cell hc x (P.addr a) e)
      intro b hb; obtain ⟨hb,he⟩ := mem_filter.mp hb
      exact mem_cell.mpr ⟨(mem_filter.mp hb).1,hd b hb,he⟩
  · change A.card ≤ _; simp [not_nonempty_iff_eq_empty.mp hA]

/-- One right key costs at most `2*M` left addresses *per old era*. The same top
reading works even if different old eras have different periods. -/
theorem card_right_key {span : ℕ → ℕ} (hc : Cap P n S del (C_B P n S B)) (x : P.Master)
    (han : ∀ a ∈ S, a ≤ n) (hT : ∀ a ∈ S, P.era a ∈ T) (ht : ∀ a ∈ S, TagOK P M a)
    (htop : ∀ a ∈ S, topSlot P span (P.era (n-a)) ∈ P.extra (P.era (n-a)) ∧
      (topSlot P span (P.era (n-a))).start ≤ 2*(P.layout (P.era a)).half) (u : ℕ) :
    ((realized P n S x).filter (fun a ↦ P.key (n-a) = u)).card ≤ T.card * (B*(2*M)) := by
  let A := (realized P n S x).filter (fun a ↦ P.key (n-a) = u)
  have hAS : A ⊆ S := fun _ h ↦ (mem_inter.mp (mem_filter.mp h).1).1
  change A.card ≤ _
  rw [card_eq_sum_card_fiberwise (f := P.era) (t := T) (fun a ha ↦ hT a (hAS ha))]
  apply (sum_le_sum (g := fun _ ↦ B*(2*M)) _).trans_eq (by simp)
  intro t _
  let F := A.filter (fun a ↦ P.era a = t)
  by_cases hF : F.Nonempty
  · obtain ⟨a,ha⟩ := hF
    have has := hAS (mem_filter.mp ha).1
    have hk (b : ℕ) (hb : b ∈ F) : P.key (n-b) = P.key (n-a) :=
      (mem_filter.mp (mem_filter.mp hb).1).2.trans (mem_filter.mp (mem_filter.mp ha).1).2.symm
    have hq (b : ℕ) (hb : b ∈ F) : (n-b)/(P.layout t).period = (n-a)/(P.layout t).period := by
      have H := hk b hb
      have he := (SitePlan.keyAt_info H).1
      unfold SitePlan.key at H; rw [he] at H
      apply div_old_of_keyAt H (htop a has).1
      rw [← (mem_filter.mp ha).2]; exact (htop a has).2
    have hleft := card_lefts_of_quot (P := P) (A := F) (M := M) (fun b hb ↦
      ⟨han b (hAS (mem_filter.mp hb).1),(mem_filter.mp hb).2,hq b hb,ht b (hAS (mem_filter.mp hb).1)⟩)
    apply (F.card_le_mul_card_image (f := P.addr) B _).trans
    · exact Nat.mul_le_mul_left _ hleft
    · intro d _
      apply le_trans (card_le_card ?_) (card_realized_cell hc x d (P.addr (n-a)))
      intro b hb; obtain ⟨hb,hd⟩ := mem_filter.mp hb
      exact mem_cell.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,hd,addr_of_key (hk b hb)⟩
  · change F.card ≤ _; simp [not_nonempty_iff_eq_empty.mp hF]

/-- Positive certified overlap bound (it includes the record itself). -/
def degree (M B E : ℕ) := 1 + (4+2*E)*M*B

lemma degree_pos (M B E : ℕ) : 0 < degree M B E := by unfold degree; omega

theorem medium_degree {span : ℕ → ℕ} (hm : Monotone P.era) (g : Dyad P k T) (hlo : 2^k ≤ n) (hi : n < 2^(k+1))
    (hS : S ⊆ window P n k) (hM : ∀ a ∈ S, TagOK P M a ∧ TagOK P M (n-a))
    (hfew : ∀ a ∈ S, slabFew P span (P.era a) (P.era (n-a)))
    (hex : ∀ a ∈ S, topSlot P span (P.era (n-a)) ∈ P.extra (P.era (n-a)))
    (hc : Cap P n S del (C_B P n S B)) (x : P.Master) {a : ℕ} (ha : a ∈ realized P n S x) :
    overlap (P.host (P.shift x)) n (realized P n S x) a ≤ degree M B T.card := by
  let A := realized P n S x
  have hsep := keys_separated (sites hm hS)
  have hL := card_left_key hc x (g.row_card hlo hi hS (fun a ha ↦ (hM a ha).2) (fun a ha ↦ slabFew_period (hfew a ha))) (P.key a)
  have hR := card_right_key hc x (fun a ha ↦ (ordered (hS ha)).le.trans (Nat.sub_le ..))
    (fun a ha ↦ g.old a (mem_Ico.mp (hS ha)).1 ((ordered (hS ha)).trans ((Nat.sub_le ..).trans_lt hi)))
    (fun a ha ↦ (hM a ha).1) (fun a ha ↦ ⟨hex a ha,(hfew a ha).2⟩) (P.key (n-a))
  let L := A.filter (fun b ↦ P.key b = P.key a)
  let R := A.filter (fun b ↦ P.key (n-b) = P.key (n-a))
  suffices overlap (P.host (P.shift x)) n A a ≤ (L ∪ R).card by
    exact ((this.trans (card_union_le ..)).trans (Nat.add_le_add hL hR)).trans (by unfold degree; ring_nf; omega)
  apply card_le_card
  intro b hb
  obtain ⟨hb,hi⟩ := mem_filter.mp hb
  obtain ⟨u,hu,hv⟩ := not_disjoint_iff.mp hi
  change u ∈ ({P.key a,P.key (n-a)} : Finset ℕ) at hu
  change u ∈ ({P.key b,P.key (n-b)} : Finset ℕ) at hv
  simp only [mem_insert,mem_singleton] at hu hv
  obtain h | h := hu <;> obtain hh | hh := hv
  · exact mem_union_left _ (mem_filter.mpr ⟨hb,hh.symm.trans h⟩)
  · exact (hsep a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 (h.symm.trans hh)).elim
  · exact (hsep b (mem_inter.mp hb).1 a (mem_inter.mp ha).1 (hh.symm.trans h)).elim
  · exact mem_union_right _ (mem_filter.mpr ⟨hb,hh.symm.trans h⟩)
end E66Medium

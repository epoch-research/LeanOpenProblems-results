import Submission.E66BiGate

/-!
# Sparse candidate matrices on actual site addresses

These bounds have no near-window, era-spacing, tiling, or price hypotheses. Reflect the
*literal macro interval*, then count possible quotient indices and reduced tags. In the
column estimate keep the old era fixed: its period will cancel against its own price.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66BiGate Finset
open scoped Classical
namespace E66NearCaps

/-- A raw bound before the deleted tests, charged only on nonempty physical cells. -/
def C_B (P : SitePlan) (n : ℕ) (S : Finset ℕ) (B : ℕ) (d e : Address) : ℕ :=
  if (cell P n S d e).Nonempty then B else 0

def rowNbr (P : SitePlan) (n : ℕ) (S : Finset ℕ) (d : Address) :=
  (rights P n S).filter (fun e ↦ (cell P n S d e).Nonempty)

def colNbr (P : SitePlan) (n : ℕ) (S : Finset ℕ) (e : Address) :=
  (lefts P S).filter (fun d ↦ (cell P n S d e).Nonempty)

def colEra (P : SitePlan) (n : ℕ) (S : Finset ℕ) (e : Address) (t : ℕ) :=
  (colNbr P n S e).filter (fun d ↦ d.1 = t)

variable {P : SitePlan} {n M B : ℕ} {S : Finset ℕ} {d e : Address} {t : ℕ}
  {del : Address → Address → Finset Link}

theorem mem_rowNbr : e ∈ rowNbr P n S d ↔ (cell P n S d e).Nonempty := by
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨a,ha⟩ := h
  obtain ⟨hs,_,rfl⟩ := mem_cell.mp ha
  exact mem_image_of_mem _ hs

theorem mem_colNbr : d ∈ colNbr P n S e ↔ (cell P n S d e).Nonempty := by
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨a,ha⟩ := h
  obtain ⟨hs,rfl,_⟩ := mem_cell.mp ha
  exact mem_image_of_mem _ hs

theorem cap_sparse_of_incident (h : ∀ d e, (cell P n S d e).Nonempty → ∀ r u,
    E66Far.frozenCount P d.1 (del d e) (rightSites P n S d e u) r ≤ B) :
    Cap P n S del (C_B P n S B) :=
  cap_of_incident fun d e hi r u ↦ by simpa only [C_B, if_pos hi] using h d e hi r u

/-- Retain sparsity after a further deterministic cut (e.g. the geometrically bad sites). -/
theorem cap_sparse_mono {T : Finset ℕ} (hc : Cap P n S del (C_B P n S B)) (hT : T ⊆ S) :
    Cap P n T del (C_B P n T B) := by
  apply cap_sparse_of_incident
  intro d e hi r u
  have hd := (mem_filter.mp (mem_colNbr.mpr hi)).1
  have he := (mem_filter.mp (mem_rowNbr.mpr hi)).1
  exact (hc.mono hT d hd e he r u).trans (by unfold C_B; split <;> omega)

theorem rowCap_sparse : rowCap P n S (C_B P n S B) d =
    ∑ e ∈ rowNbr P n S d, weight P d e * B := by
  rw [rowCap, rowNbr, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : (cell P n S d e).Nonempty <;> simp [C_B,h]

theorem colCap_sparse : colCap P S del (C_B P n S B) e =
    ∑ d ∈ colNbr P n S e, weight P d e * B / E66Far.testedProduct P d.1 (del d e) := by
  rw [colCap, colNbr, sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases h : (cell P n S d e).Nonempty <;> simp [C_B,h]

theorem colCap_sparse_eras {T : Finset ℕ} (hT : ∀ d ∈ colNbr P n S e, d.1 ∈ T) :
    colCap P S del (C_B P n S B) e = ∑ t ∈ T, ∑ d ∈ colEra P n S e t,
      weight P d e * B / E66Far.testedProduct P d.1 (del d e) :=
  colCap_sparse.trans (sum_fiberwise_of_maps_to hT _).symm

/-- Image of an entire macro under natural subtraction, including a truncated macro. -/
private theorem reflected_range {x p j n : ℕ} (hp : 0 < p) (hx : x/p = j) :
    n-(j+1)*p ≤ n-x ∧ n-x ≤ (n-(j+1)*p)+p := by
  have hs := (Nat.div_eq_iff hp).1 hx
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- One old address hits at most two right macros per right era. The tag hypotheses are
needed only on represented sites. In particular, the two-pitch case needs no divisibility. -/
theorem card_rowNbr_le {T : Finset ℕ}
    (hT : ∀ a ∈ S, P.addr a = d → P.era (n-a) ∈ T)
    (hM : ∀ a ∈ S, P.addr a = d → 0 < P.tagMod (P.era (n-a)) ∧ P.tagMod (P.era (n-a)) ≤ M)
    (hQ : ∀ a ∈ S, P.addr a = d → (P.layout d.1).period ≤ (P.layout (P.era (n-a))).period) :
    (rowNbr P n S d).card ≤ T.card * (2*M) := by
  let p := (P.layout d.1).period
  let lo := n-(d.2.1+1)*p
  let decode (z : ℕ × ℕ × ℕ) : Address := (z.1, lo/(P.layout z.1).period + z.2.1, z.2.2)
  suffices (rowNbr P n S d).card ≤ (T ×ˢ (range 2 ×ˢ range M)).card by simpa using this
  apply card_le_card_of_surjOn decode
  rintro e he
  obtain ⟨a,ha⟩ := mem_rowNbr.mp he
  obtain ⟨hs,hd,rfl⟩ := mem_cell.mp ha
  let t := P.era (n-a)
  let q := (P.layout t).period
  have ht : P.era a = d.1 := congrArg Prod.fst hd
  have hj : a/p = d.2.1 := by
    simpa only [p, ← ht, SitePlan.addr, addrAt, SitePlan.idx, Layout.macroIdx] using congrArg (fun z : Address ↦ z.2.1) hd
  have hl := reflected_range (n := n) (P.layout d.1).period_pos hj
  change lo ≤ n-a ∧ n-a ≤ lo+p at hl
  have h₀ : lo/q ≤ (n-a)/q := Nat.div_le_div_right hl.1
  have h₁ : (n-a)/q ≤ lo/q+1 := calc
    _ ≤ (lo+q)/q := Nat.div_le_div_right (hl.2.trans (Nat.add_le_add_left (hQ a hs hd) _))
    _ = _ := Nat.add_div_right _ (P.layout t).period_pos
  have hm := hM a hs hd
  refine ⟨(t,(n-a)/q-lo/q,P.tag t (n-a)), mem_product.mpr ⟨hT a hs hd,
    mem_product.mpr ⟨mem_range.mpr (show (n-a)/q-lo/q < 2 by omega), mem_range.mpr ((Nat.mod_lt _ hm.1).trans_le hm.2)⟩⟩, ?_⟩
  exact Prod.ext rfl (Prod.ext (Nat.add_sub_of_le h₀) rfl)

/-- Reflecting the right macro into an old grid hits at most `2 + Qright / Qold`
quotients (floor division), with at most `M` literal reduced tags per quotient. -/
theorem card_colEra_le_add_two (hn : ∀ a ∈ S, a ≤ n)
    (hM : ∀ a ∈ S, P.era a = t → P.addr (n-a) = e → 0 < P.tagMod t ∧ P.tagMod t ≤ M) :
    (colEra P n S e t).card ≤ (2 + (P.layout e.1).period / (P.layout t).period)*M := by
  let p := (P.layout e.1).period
  let q := (P.layout t).period
  let lo := n-(e.2.1+1)*p
  let decode (z : ℕ × ℕ) : Address := (t,lo/q+z.1,z.2)
  suffices (colEra P n S e t).card ≤ (range (2+p/q) ×ˢ range M).card by simpa using this
  apply card_le_card_of_surjOn decode
  rintro d hd
  obtain ⟨hd,ht⟩ := mem_filter.mp hd
  obtain ⟨a,ha⟩ := mem_colNbr.mp hd
  obtain ⟨hs,rfl,he⟩ := mem_cell.mp ha
  change P.era a = t at ht
  have he' : P.era (n-a) = e.1 := congrArg Prod.fst he
  have hj : (n-a)/p = e.2.1 := by
    simpa only [p, ← he', SitePlan.addr, addrAt, SitePlan.idx, Layout.macroIdx] using congrArg (fun z : Address ↦ z.2.1) he
  have hl := reflected_range (n := n) (P.layout e.1).period_pos hj
  rw [Nat.sub_sub_self (hn a hs)] at hl
  change lo ≤ a ∧ a ≤ lo+p at hl
  have h₀ : lo/q ≤ a/q := Nat.div_le_div_right hl.1
  have hq : 0 < q := (P.layout t).period_pos
  have hp : p ≤ (p/q+1)*q := by simpa only [Nat.add_mul,Nat.one_mul] using (Nat.lt_div_mul_add (a := p) hq).le
  have h₁ : a/q ≤ lo/q+(p/q+1) := calc
    _ ≤ (lo+(p/q+1)*q)/q := Nat.div_le_div_right (hl.2.trans (Nat.add_le_add_left hp _))
    _ = _ := Nat.add_mul_div_right _ _ hq
  have hm := hM a hs ht he
  refine ⟨(a/q-lo/q,P.tag t a), mem_product.mpr ⟨mem_range.mpr (show a/q-lo/q < 2+p/q by omega),
    mem_range.mpr ((Nat.mod_lt _ hm.1).trans_le hm.2)⟩, ?_⟩
  change (t, lo/q+(a/q-lo/q), P.tag t a) = (P.era a, P.idx (P.era a) a, P.tag (P.era a) a)
  rw [ht, Nat.add_sub_of_le h₀]
  rfl

theorem card_colEra_le (hn : ∀ a ∈ S, a ≤ n)
    (hM : ∀ a ∈ S, P.era a = t → P.addr (n-a) = e → 0 < P.tagMod t ∧ P.tagMod t ≤ M) :
    (colEra P n S e t).card ≤ 2*M*(1+(P.layout e.1).period/(P.layout t).period) :=
  (card_colEra_le_add_two hn hM).trans (by nlinarith only [Nat.zero_le (M*((P.layout e.1).period/(P.layout t).period))])

end E66NearCaps

import FormalConjecturesUtil

/-! # Ascending intrinsic-order peeling with proper-cut and rectangle accounting

Each label `t` indexes a container, of excess order `grade t`, in the family of
admissible cap tests. The container family may be infinite. A while loop implemented
by finite cardinality induction removes the **entire** current trace of a violating
container of least order. Only this node's own true container names are reported.
-/

namespace Erdos1083.OwnPeel

open Finset

universe u v w z
variable {α : Type u} {T : Type v} {β : Type w} {U : Type z}

/-- Sites of the actual finite input in a test. -/
noncomputable def trace (test : T → α → Prop) (P : Finset α) (t : T) : Finset α := by
  classical exact P.filter (test t)

@[simp] theorem mem_trace {test : T → α → Prop} {P : Finset α} {t : T} {x : α} :
    x ∈ trace test P t ↔ x ∈ P ∧ test t x := by classical simp [trace]

theorem trace_subset (test : T → α → Prop) (P : Finset α) (t : T) : trace test P t ⊆ P :=
  fun _ hx => (mem_trace.mp hx).1

theorem trace_mono (test : T → α → Prop) {P Q : Finset α} (h : P ⊆ Q) (t : T) :
    trace test P t ⊆ trace test Q t := by
  intro x hx
  exact mem_trace.mpr ⟨h (mem_trace.mp hx).1, (mem_trace.mp hx).2⟩

/-- `cap` may vary by order, degree tier, or individual container. -/
def Good (test : T → α → Prop) (cap : T → ℕ) (P : Finset α) : Prop :=
  ∀ t, (trace test P t).card ≤ cap t

/-- At a removal, every lower-order container is already light on the current set. -/
def GoodBelow (test : T → α → Prop) (cap : T → ℕ) (grade : T → ℕ) (k : ℕ)
    (P : Finset α) : Prop := ∀ t, grade t < k → (trace test P t).card ≤ cap t

/-- Finite current-node record. The support for name `t` is recovered by taking
`trace test (before t) t`, not by replacing a sparse trace by the whole container. -/
structure Cert (test : T → α → Prop) (cap grade : T → ℕ) (P : Finset α) where
  rest : Finset α
  names : Finset T
  before : T → Finset α
  rest_subset : rest ⊆ P
  before_subset : ∀ t ∈ names, before t ⊆ P
  good : Good test cap rest
  rich : ∀ t ∈ names, cap t < (trace test (before t) t).card
  lower_good : ∀ t ∈ names, GoodBelow test cap grade (grade t) (before t)
  disj : (names : Set T).PairwiseDisjoint (fun t => trace test (before t) t)
  rest_disj : ∀ t ∈ names, Disjoint rest (trace test (before t) t)
  cover : ∀ x ∈ P, x ∈ rest ∨ ∃ t ∈ names, x ∈ trace test (before t) t

namespace Cert

variable {test : T → α → Prop} {cap grade : T → ℕ} {P : Finset α}

noncomputable abbrev support (C : Cert test cap grade P) (t : T) := trace test (C.before t) t

theorem inside (C : Cert test cap grade P) {t : T} (ht : t ∈ C.names) : C.support t ⊆ P :=
  (trace_subset ..).trans (C.before_subset t ht)

theorem names_eq_empty_of_good (C : Cert test cap grade P) (h : Good test cap P) :
    C.names = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  exact (C.rich t ht).not_ge <| (card_le_card (trace_mono test (C.before_subset t ht) t)).trans (h t)

theorem rest_eq_of_good (C : Cert test cap grade P) (h : Good test cap P) : C.rest = P := by
  apply Subset.antisymm C.rest_subset
  intro x hx
  rcases C.cover x hx with hx | ⟨t,ht,_⟩
  · exact hx
  · simp [C.names_eq_empty_of_good h] at ht

end Cert

/-- An ascending intrinsic peel exists for arbitrary cap thresholds and arbitrarily
many (possibly uncountably many) container tests. -/
theorem exists_cert (test : T → α → Prop) (cap grade : T → ℕ) (P : Finset α) :
    Nonempty (Cert test cap grade P) := by
  classical
  induction P using Finset.strongInductionOn
  rename_i P ih
  by_cases good : Good test cap P
  · exact ⟨{rest := P, names := ∅, before := fun _ => ∅, rest_subset := Subset.rfl,
            before_subset := by simp, good := good, rich := by simp, lower_good := by simp,
            disj := by simp, rest_disj := by simp, cover := fun _ hx => Or.inl hx}⟩
  · have bad : ∃ k, ∃ t, grade t = k ∧ cap t < (trace test P t).card := by
      unfold Good at good
      push Not at good
      rcases good with ⟨t, ht⟩
      exact ⟨grade t, t, rfl, ht⟩
    obtain ⟨p, hp, hpRich⟩ := Nat.find_spec bad
    have oldGood : GoodBelow test cap grade (grade p) P := by
      intro t ht
      by_contra! hc
      exact Nat.find_min bad (hp ▸ ht) ⟨t,rfl,hc⟩
    let A := trace test P p
    let Q := P \ A
    have hAQ : Disjoint A Q := Finset.disjoint_sdiff
    have hQP : Q ⊂ P := by
      refine ⟨sdiff_subset, fun h' => ?_⟩
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt hpRich)
      exact Finset.disjoint_left.mp hAQ hx (h' ((trace_subset _ _ _ hx)))
    obtain ⟨C⟩ := ih Q hQP
    have hCp : p ∉ C.names := by
      intro hp'
      have hne := card_pos.mp <| lt_of_le_of_lt (Nat.zero_le _) (C.rich p hp')
      obtain ⟨x,hx⟩ := hne
      exact Finset.disjoint_left.mp hAQ (mem_trace.mpr ⟨hQP.le ((C.inside hp') hx),
        (mem_trace.mp hx).2⟩) (C.inside hp' hx)
    let pre := Function.update C.before p P
    have pre_p : pre p = P := Function.update_self ..
    have pre_old {i : T} (hi : i ∈ C.names) : pre i = C.before i :=
      Function.update_of_ne (show i ≠ p from fun h => hCp (h ▸ hi)) ..
    refine ⟨⟨C.rest, insert p C.names, pre, C.rest_subset.trans hQP.le, ?_, C.good,
      ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa only [pre_p] using (Subset.rfl : P ⊆ P)
      · exact pre_old hi ▸ (C.before_subset _ hi).trans hQP.le
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa only [pre_p] using hpRich
      · simpa only [pre_old hi] using C.rich _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa only [pre_p] using oldGood
      · simpa only [pre_old hi] using C.lower_good _ hi
    · intro i hi j hj hij
      change Disjoint (trace test (pre i) i) (trace test (pre j) j)
      rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
      · exact (hij rfl).elim
      · simpa only [pre_p,pre_old hj] using hAQ.mono_right (C.inside hj)
      · simpa only [pre_old hi,pre_p] using hAQ.symm.mono_left (C.inside hi)
      · simpa only [pre_old hi,pre_old hj] using C.disj hi hj hij
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa only [pre_p] using hAQ.symm.mono_left C.rest_subset
      · simpa only [pre_old hi] using C.rest_disj _ hi
    · intro x hx
      by_cases ha : x ∈ A
      · exact Or.inr ⟨p,mem_insert_self ..,by simpa only [pre_p] using ha⟩
      · rcases C.cover x (mem_sdiff.mpr ⟨hx,ha⟩) with hx | ⟨i,hi,hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨i,mem_insert_of_mem hi,by simpa only [pre_old hi] using hx⟩

namespace Cert

variable {test : T → α → Prop} {cap grade : T → ℕ} {P : Finset α} (C : Cert test cap grade P)

/-- Proper (nonuniversal) point rows. This definition keeps all actual neighboring sites
of an inexpensive query, not only a hand-picked representative. -/
noncomputable def cheapSites (edge : α → β → Prop) (full : T → β → Prop) (t : T) (y : β) :
    Finset α := by classical exact (C.support t).filter (fun x => edge x y ∧ ¬full t y)

@[simp] theorem mem_cheapSites {edge : α → β → Prop} {full : T → β → Prop}
    {t : T} {y : β} {x : α} : x ∈ C.cheapSites edge full t y ↔
        x ∈ C.support t ∧ edge x y ∧ ¬full t y := by classical simp [cheapSites]

noncomputable def cheapEdges (Y : Finset β) (edge : α → β → Prop) (full : T → β → Prop) :
    Finset (α × β) := by
  classical exact C.names.biUnion fun t => Y.biUnion fun y => (C.cheapSites edge full t y) ×ˢ {y}

@[simp] theorem mem_cheapEdges {Y : Finset β} {edge : α → β → Prop} {full : T → β → Prop}
    {x : α} {y : β} : (x,y) ∈ C.cheapEdges Y edge full ↔
      y ∈ Y ∧ ∃ t ∈ C.names, x ∈ C.support t ∧ edge x y ∧ ¬full t y := by
  classical
  simp only [cheapEdges, mem_biUnion, mem_product, mem_singleton, mem_cheapSites]
  grind

/-- The source belongs to a reported block at which the target's query contains the
whole container. With a geometric full-test implication these are true complete rectangles. -/
def Recorded (full : T → β → Prop) (x : α) (y : β) : Prop :=
  ∃ t ∈ C.names, x ∈ C.support t ∧ full t y

theorem split_edge {Y : Finset β} {edge : α → β → Prop} (full : T → β → Prop)
    {x : α} {y : β} (hx : x ∈ P) (hy : y ∈ Y) (hxy : edge x y) :
    x ∈ C.rest ∨ C.Recorded full x y ∨ (x,y) ∈ C.cheapEdges Y edge full := by
  classical
  rcases C.cover x hx with hx | ⟨t,ht,hx⟩
  · exact Or.inl hx
  · rcases Classical.em (full t y) with hf | hf
    · exact Or.inr <| Or.inl ⟨t,ht,hx,hf⟩
    · exact Or.inr <| Or.inr <| (C.mem_cheapEdges).mpr ⟨hy,t,ht,hx,hxy,hf⟩

theorem support_sum_le : (∑ t ∈ C.names, (C.support t).card) ≤ P.card := by
  classical
  rw [← card_biUnion C.disj]
  exact card_le_card <| biUnion_subset.mpr fun _ ht => C.inside ht

/-- Sum by actual block **mass**, so the proper-cut bill has no factor for the number
of different orders visited, even when the threshold depends on the order. -/
theorem cheapEdges_bound (Y : Finset β) (edge : α → β → Prop) (full : T → β → Prop)
    (R L : ℕ) (h : ∀ t ∈ C.names, ∀ y ∈ Y,
      R * (C.cheapSites edge full t y).card ≤ L * (C.support t).card) :
    R * (C.cheapEdges Y edge full).card ≤ L * P.card * Y.card := by
  classical
  have hle : (C.cheapEdges Y edge full).card ≤
      ∑ t ∈ C.names, ∑ y ∈ Y, (C.cheapSites edge full t y).card := by
    refine card_biUnion_le.trans (sum_le_sum fun t _ => ?_)
    simpa only [card_product, card_singleton, mul_one] using card_biUnion_le (s := Y)
      (t := fun y => (C.cheapSites edge full t y) ×ˢ ({y} : Finset β))
  calc
    R * (C.cheapEdges Y edge full).card ≤ R *
        ∑ t ∈ C.names, ∑ y ∈ Y, (C.cheapSites edge full t y).card := Nat.mul_le_mul_left _ hle
    _ = ∑ t ∈ C.names, ∑ y ∈ Y, R * (C.cheapSites edge full t y).card := by simp [mul_sum]
    _ ≤ ∑ t ∈ C.names, ∑ _y ∈ Y, L * (C.support t).card :=
      sum_le_sum fun t ht => sum_le_sum fun y hy => h t ht y hy
    _ = (Y.card * L) * ∑ t ∈ C.names, (C.support t).card := by
      simp only [sum_const, Nat.nsmul_eq_mul, ← Nat.mul_assoc, mul_sum]
    _ ≤ (Y.card * L) * P.card := Nat.mul_le_mul_left _ C.support_sum_le
    _ = _ := by ac_rfl

end Cert

/-- Geometric input to the peel: the actual proper cut of a positive-order container
is covered by at most `L` **strictly lower-order** containers. The unprocessed
order-zero case will be required light on the parent. All quantifiers here concern
single containers and sites, never a putative global incidence or list bound. -/
def LowerCut (test : T → α → Prop) (grade : T → ℕ) (edge : α → β → Prop)
    (full : T → β → Prop) (L : ℕ) : Prop :=
  ∀ t, 0 < grade t → ∀ y, ¬full t y → ∃ J : Finset T, J.card ≤ L ∧
    (∀ j ∈ J, grade j < grade t) ∧ ∀ x, test t x → edge x y → ∃ j ∈ J, test j x

theorem Cert.cheapEdges_bound_pow {test : T → α → Prop} {grade : T → ℕ} {P : Finset α}
    {R : ℕ} (hR : 0 < R) (C : Cert test (fun t => R ^ grade t) grade P) (Y : Finset β)
    (edge : α → β → Prop) (full : T → β → Prop) (L : ℕ)
    (hzero : ∀ t, grade t = 0 → (trace test P t).card ≤ 1)
    (hcut : LowerCut test grade edge full L) :
    R * (C.cheapEdges Y edge full).card ≤ L * P.card * Y.card := by
  classical
  apply C.cheapEdges_bound
  intro t ht y _hy
  by_cases hfull : full t y
  · have hemp : C.cheapSites edge full t y = ∅ := by ext; simp [hfull]
    simp [hemp]
  have hpos : 0 < grade t := by
    by_contra! hn
    have h0 := Nat.eq_zero_of_le_zero hn
    have hμ := hzero t h0
    have hRich := C.rich t ht
    have hle := card_le_card (trace_mono test (C.before_subset t ht) t)
    simp only [h0,pow_zero] at hRich
    omega
  obtain ⟨J,hJL,hJg,hJ⟩ := hcut t hpos y hfull
  have hcover : C.cheapSites edge full t y ⊆ J.biUnion (trace test (C.before t)) := by
    intro x hx
    obtain ⟨hw,hedge,_hn⟩ := (C.mem_cheapSites).mp hx
    obtain ⟨hbefore,hprimary⟩ := mem_trace.mp hw
    obtain ⟨j,hj,hxj⟩ := hJ x hprimary hedge
    exact mem_biUnion.mpr ⟨j,hj,mem_trace.mpr ⟨hbefore,hxj⟩⟩
  have hbound : (C.cheapSites edge full t y).card ≤ L * R ^ (grade t - 1) := calc
    _ ≤ (J.biUnion (trace test (C.before t))).card := card_le_card hcover
    _ ≤ ∑ j ∈ J, (trace test (C.before t) j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ J, R ^ (grade t - 1) := sum_le_sum fun j hj =>
      (C.lower_good t ht j (hJg j hj)).trans <| Nat.pow_le_pow_right hR (by have := hJg j hj; omega)
    _ ≤ _ := by simpa only [sum_const,Nat.nsmul_eq_mul] using
                  Nat.mul_le_mul_right (R^(grade t - 1)) hJL
  calc
    R * _ ≤ R * (L * R ^ (grade t - 1)) := Nat.mul_le_mul_left _ hbound
    _ = L * (R ^ (grade t - 1) * R) := by ac_rfl
    _ = L * R ^ grade t := by rw [← pow_succ, Nat.sub_add_cancel hpos]
    _ ≤ _ := Nat.mul_le_mul_left _ (C.rich t ht).le


section TwoColors

variable {tx : T → α → Prop} {ty : U → β → Prop} {cx gx : T → ℕ} {cy gy : U → ℕ}
  {P : Finset α} {Y : Finset β}

/-- The charged set at this node only. The second color's proper-cut bill is
incurred only against the first color's surviving sites. -/
noncomputable def ordinary (C : Cert tx cx gx P) (D : Cert ty cy gy Y)
    (edge : α → β → Prop) (fx : T → β → Prop) (fy : U → α → Prop) : Finset (α × β) := by
  classical
  exact C.cheapEdges Y edge fx ∪ (D.cheapEdges C.rest (flip edge) fy).image Prod.swap

/-- Each **selected** original edge is either passed to the good residual, covered
by a peel rectangle, or charged in the ordinary-error set. No enlargement of the
selected relation is needed in the residual. `fx`,`fy` are the two full-containment
tests; their actual geometric interpretation is left to the caller. -/
theorem split_selected (C : Cert tx cx gx P) (D : Cert ty cy gy Y) (edge : α → β → Prop)
    (fx : T → β → Prop) (fy : U → α → Prop) (S : Finset (α × β))
    (hS : ∀ p ∈ S, p.1 ∈ P ∧ p.2 ∈ Y ∧ edge p.1 p.2) {p : α × β} (hp : p ∈ S) :
    (p.1 ∈ C.rest ∧ p.2 ∈ D.rest) ∨ C.Recorded fx p.1 p.2 ∨
         (p.1 ∈ C.rest ∧ D.Recorded fy p.2 p.1) ∨ p ∈ ordinary C D edge fx fy := by
  classical
  obtain ⟨x,y⟩ := p
  obtain ⟨hx,hy,hxy⟩ := hS (x,y) hp
  rcases C.split_edge fx hx hy hxy with hr | hF | ho
  · rcases D.split_edge (edge := flip edge) fy hy hr hxy with hb | hF | ho
    · exact Or.inl ⟨hr,hb⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨hr,hF⟩
    · exact Or.inr <| Or.inr <| Or.inr <| mem_union_right _ <| mem_image.mpr ⟨(y,x),ho,rfl⟩
  · exact Or.inr <| Or.inl hF
  · exact Or.inr <| Or.inr <| Or.inr <| mem_union_left _ ho

/-- The proper-cut bill for both colors. Scales are allowed to be underfilled. -/
theorem ordinary_bound {R : ℕ} (hR : 0 < R)
    (C : Cert tx (fun t => R ^ gx t) gx P) (D : Cert ty (fun t => R ^ gy t) gy Y)
    (edge : α → β → Prop) (fx : T → β → Prop) (fy : U → α → Prop)
    (Lx Ly : ℕ) (hzx : ∀ t, gx t = 0 → (trace tx P t).card ≤ 1)
    (hzy : ∀ t, gy t = 0 → (trace ty Y t).card ≤ 1)
    (hx : LowerCut tx gx edge fx Lx) (hy : LowerCut ty gy (flip edge) fy Ly) :
    R * (ordinary C D edge fx fy).card ≤ (Lx + Ly) * P.card * Y.card := by
  classical
  have h₁ := C.cheapEdges_bound_pow hR Y edge fx Lx hzx hx
  have h₂ := D.cheapEdges_bound_pow hR C.rest (flip edge) fy Ly hzy hy
  have hle : (ordinary C D edge fx fy).card ≤
      (C.cheapEdges Y edge fx).card + (D.cheapEdges C.rest (flip edge) fy).card :=
    (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  calc
    _ ≤ _ := Nat.mul_le_mul_left R hle
    _ = R * (C.cheapEdges Y edge fx).card + R * (D.cheapEdges C.rest (flip edge) fy).card := by
      rw [Nat.mul_add]
    _ ≤ Lx * P.card * Y.card + Ly * Y.card * C.rest.card := Nat.add_le_add h₁ h₂
    _ ≤ Lx * P.card * Y.card + Ly * Y.card * P.card := by gcongr; exact C.rest_subset
    _ = _ := by ring

/-- Natural-scale cardinality arithmetic used by both compressed and split recurrences. -/
theorem pow_bill {R L a b m n err : ℕ} (hR : 0 < R) (hpos : 0 < a+b)
    (hm : m ≤ R^a) (hn : n ≤ R^b) (he : R * err ≤ L * m * n) :
    err ≤ L * R ^ (a+b-1) := by
  apply Nat.le_of_mul_le_mul_left (c := R) _ hR
  calc
    R * err ≤ L * m * n := he
    _ ≤ L * R^a * R^b := by gcongr
    _ = L * R ^ (a+b) := by rw [pow_add, Nat.mul_assoc]
    _ = L * (R ^ (a+b-1) * R) := by rw [← pow_succ, Nat.sub_add_cancel hpos]
    _ = R * (L * R^(a+b-1)) := by ac_rfl

/-- Combined existence and bound in the scale-`R` notation. Distinctness of
order-zero containers is only needed within each original color, and no
uniform lower bound on the population of either color is assumed. -/
theorem two_color_peel {R a b : ℕ} (hR : 0 < R) (hab : 0 < a+b)
    (hxP : P.card ≤ R^a) (hyY : Y.card ≤ R^b)
    (edge : α → β → Prop) (fx : T → β → Prop) (fy : U → α → Prop)
    (Lx Ly : ℕ) (hzx : ∀ t, gx t = 0 → (trace tx P t).card ≤ 1)
    (hzy : ∀ t, gy t = 0 → (trace ty Y t).card ≤ 1)
    (hx : LowerCut tx gx edge fx Lx) (hy : LowerCut ty gy (flip edge) fy Ly) :
    ∃ (C : Cert tx (fun t => R ^ gx t) gx P) (D : Cert ty (fun t => R ^ gy t) gy Y),
      (ordinary C D edge fx fy).card ≤ (Lx + Ly) * R ^ (a+b-1) := by
  obtain ⟨C⟩ := exists_cert tx (fun t => R ^ gx t) gx P
  obtain ⟨D⟩ := exists_cert ty (fun t => R ^ gy t) gy Y
  exact ⟨C,D,pow_bill hR hab hxP hyY (ordinary_bound hR C D edge fx fy Lx Ly hzx hzy hx hy)⟩

end TwoColors

end Erdos1083.OwnPeel

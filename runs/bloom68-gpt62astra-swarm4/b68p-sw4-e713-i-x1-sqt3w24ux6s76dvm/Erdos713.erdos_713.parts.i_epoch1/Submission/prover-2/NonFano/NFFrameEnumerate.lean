import Submission.NonFano.NFFrameRoles

/-! Finite covering estimates. A failed pair has two useful alphabets: its
ordered values, or its ordered values together with a common neighbor. The
second alphabet retains multiplicities and is **not** bounded by counting
just the pairs which fail. -/
namespace NonFano.Geo.FrameCount
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {α β ι K V : Type*}

def count [Fintype α] (p : α → Prop) := (univ.filter p).card

lemma count_mono [Fintype α] {p q : α → Prop} (h : ∀ x, p x → q x) : count p ≤ count q :=
  card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩

lemma count_cases [Fintype α] {p q r : α → Prop} (h : ∀ x, p x → q x ∨ r x) :
    count p ≤ count q + count r := by
  refine le_trans (card_le_card (t := (univ.filter q) ∪ (univ.filter r)) ?_) (card_union_le _ _)
  intro x hx
  simpa using h x (mem_filter.mp hx).2

lemma count_ex [Fintype α] [Fintype ι] (p : ι → α → Prop) {B : ℕ} (hp : ∀ i, count (p i) ≤ B) :
    count (fun x => ∃ i, p i x) ≤ Fintype.card ι * B := by
  calc
    _ = (univ.biUnion fun i => univ.filter (p i)).card := by
      unfold count
      congr 1; ext x; simp
    _ ≤ ∑ i, count (p i) := card_biUnion_le
    _ ≤ ∑ _ : ι, B := sum_le_sum fun i _ => hp i
    _ = _ := by simp

/-- A surjective description of an injective view of a set of inputs. No
positivity assumption on the size of any alphabet is needed. -/
lemma count_described [Fintype α] [Fintype K] (p : α → Prop) (view : α → β)
    (hinj : Function.Injective view) (describe : K → β)
    (hc : ∀ x, p x → ∃ k, describe k = view x) : count p ≤ Fintype.card K := by
  let S := univ.filter p
  calc
    count p = (S.image view).card := (card_image_of_injective _ hinj).symm
    _ ≤ (univ.image describe).card := card_le_card (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨k,hk⟩ := hc x (mem_filter.mp hx).2
      exact mem_image.mpr ⟨k,mem_univ _,hk⟩)
    _ ≤ _ := card_image_le.trans_eq (card_univ : (univ : Finset K).card = _)

abbrev Four (V : Type*) := V × V × V × V
abbrev view4 (q : Base V) (a b c d : Fin 4) : Four V := (q a,q b,q c,q d)

lemma describe_base [Fintype V] [Fintype K] (p : Base V → Prop) {a b c d : Fin 4}
    (ho : Covers a b c d) (f : K → Four V) (hf : ∀ q, p q → ∃ k, f k = view4 q a b c d) :
    count p ≤ Fintype.card K := by
  apply count_described p (fun q => view4 q a b c d) _ f hf
  intro q q' e; funext i
  rcases ho i with rfl | rfl | rfl | rfl
  · exact congrArg Prod.fst e
  · exact congrArg (fun v => v.2.1) e
  · exact congrArg (fun v => v.2.2.1) e
  · exact congrArg (fun v => v.2.2.2) e

/-- Each neighborhood can be listed with `D` slots. Slots may repeat or be
unused. The default at an empty neighborhood is its root. -/
structure Listing (G : SimpleGraph V) (D : ℕ) where
  atSlot : V → Fin D → V
  covers : ∀ {x y}, G.Adj x y → ∃ k, atSlot x k = y

lemma listing_exists [Fintype V] {G : SimpleGraph V} {D : ℕ} (deg : ∀ x, G.degree x ≤ D) :
    Nonempty (Listing G D) := by
  have ex (x : V) : Nonempty (G.neighborSet x ↪ Fin D) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [G.card_neighborSet_eq_degree,Fintype.card_fin] using deg x)
  let e (x : V) := (ex x).some
  let f (x : V) (k : Fin D) : V := if h : ∃ y, e x y = k then h.choose.val else x
  refine ⟨⟨f, ?_⟩⟩
  intro x y hy
  let a : G.neighborSet x := ⟨y,hy⟩
  have h : ∃ b, e x b = e x a := ⟨a,rfl⟩
  refine ⟨e x a, ?_⟩
  simp only [f, dif_pos h]
  exact congrArg Subtype.val ((e x).injective h.choose_spec)

variable (G : SimpleGraph V)
abbrev Mark := {b : V × V // ¬ Safe G b.1 b.2}
abbrev MarkAt := Σ b : V × V, {z : V // ¬ Safe G b.1 b.2 ∧ G.Adj b.1 z ∧ G.Adj b.2 z}

variable [Fintype V]

def charge (x y : V) := if Uniq G x y then 0 else cn G x y + 1
def arc (x y : V) : ℕ := if G.Adj x y then 1 else 0

theorem sum_charge_arc {D : ℕ} (deg : ∀ x, G.degree x ≤ D) :
    (∑ x, ∑ y, (charge G x y + arc G x y)) ≤ badMass G + Fintype.card V * D := by
  simp only [sum_add_distrib]
  refine Nat.add_le_add_left ?_ _
  calc
    (∑ x, ∑ y, arc G x y) = ∑ x, G.degree x := by
      apply sum_congr rfl; intro x _
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
      rfl
    _ ≤ ∑ _ : V, D := sum_le_sum fun x _ => deg x
    _ = _ := by simp

lemma card_mark {D : ℕ} (deg : ∀ x, G.degree x ≤ D) :
    Fintype.card (Mark G) ≤ badMass G + Fintype.card V * D := by
  refine le_trans ?_ (sum_charge_arc G deg)
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
  by_cases hu : Uniq G x y <;> by_cases ha : G.Adj x y <;> simp [Safe, charge, arc, hu, ha]

lemma card_markAt {D : ℕ} (deg : ∀ x, G.degree x ≤ D) :
    Fintype.card (MarkAt G) ≤ badMass G + Fintype.card V * D := by
  refine le_trans ?_ (sum_charge_arc G deg)
  rw [Fintype.card_sigma, Fintype.sum_prod_type]
  apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
  rw [Fintype.card_subtype]
  by_cases hu : Uniq G x y
  · by_cases ha : G.Adj x y
    · simpa only [Safe,hu,ha,not_true_eq_false,and_false,not_false_eq_true,true_and,
        charge, if_pos, arc, zero_add, cn] using (uniq_of_cn.mp hu).2.le
    · simp [Safe,hu,ha,charge,arc]
  · simp [Safe,hu,charge,cn]; omega

/-- A coverage inequality, useful for absorbing the ordinary arc cost at
low maximum degree. Good pairs have a length-two walk. -/
lemma coverage {D : ℕ} (L : Listing G D) :
    (Fintype.card V)^2 ≤ badMass G + Fintype.card V * D^2 := by
  let bad := fun b : V × V => ¬ Uniq G b.1 b.2
  have hbad : count bad ≤ badMass G := by
    simp only [count,card_filter,Fintype.sum_prod_type,badMass,bad]
    apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
    by_cases h : Uniq G x y <;> simp [h]
  have hwalk : count (fun b : V × V => Uniq G b.1 b.2) ≤ Fintype.card (V × Fin D × Fin D) := by
    apply count_described _ id Function.injective_id (fun k : V × Fin D × Fin D =>
      (k.1, L.atSlot (L.atSlot k.1 k.2.1) k.2.2))
    intro ⟨x,y⟩ h
    obtain ⟨z,⟨hx,hy⟩,_⟩ := h.2
    obtain ⟨a,ha⟩ := L.covers hx
    obtain ⟨b,hb⟩ := L.covers hy.symm
    exact ⟨(x,a,b), by simp [ha,hb]⟩
  have hs := count_cases (p := fun _ : V × V => True) (q := bad)
    (r := fun b => Uniq G b.1 b.2) (fun b _ => (Classical.em _).symm)
  calc
    _ = count (fun _ : V × V => True) := by simp [count,pow_two]
    _ ≤ _ := hs.trans (Nat.add_le_add hbad hwalk) |>.trans_eq (by simp [pow_two])

end
end NonFano.Geo.FrameCount

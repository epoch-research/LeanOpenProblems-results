import Submission.Compiler713.PinnedDefs

/-! # Finite counting tools for the pinned three-path estimates -/
open Finset
open scoped Classical
namespace Compiler713.Pin
noncomputable section

variable {V A B C : Type*}

/-- A local fibre bound suffices to bound the total cardinality. -/
theorem distribute (S : Finset A) (T : Finset B) (key : A → B) (cap : B → ℕ)
    (maps : ∀ x ∈ S, key x ∈ T)
    (bound : ∀ y ∈ T, (S.filter (fun x => key x = y)).card ≤ cap y) :
    S.card ≤ ∑ y ∈ T, cap y := by
  calc S.card = _ := Finset.card_eq_sum_card_fiberwise (f := key) maps
       _ ≤ _ := Finset.sum_le_sum bound

theorem distribute_const (S : Finset A) (T : Finset B) (key : A → B) (cap : ℕ)
    (maps : ∀ x ∈ S, key x ∈ T)
    (bound : ∀ y ∈ T, (S.filter (fun x => key x = y)).card ≤ cap) :
    S.card ≤ T.card * cap := by
  simpa using distribute S T key (fun _ => cap) maps bound

theorem sub_union_bound (S T U : Finset A) (h : ∀ x∈S, x∈T ∨ x∈U) :
    S.card ≤ T.card + U.card :=
  (Finset.card_le_card fun x hx => Finset.mem_union.mpr (h x hx)).trans (Finset.card_union_le ..)

def ends (q : V × V) : Finset V := {q.1, q.2}
@[simp] theorem mem_ends {v : V} {q : V × V} : v ∈ ends q ↔ v=q.1 ∨ v=q.2 := by simp [ends]

theorem ends_card (q : V × V) : (ends q).card ≤ 2 := by
  simpa [ends] using card_insert_le q.1 ({q.2} : Finset V)

/-- Different pairs in the family have no label in common, in either position. -/
def Separated (S : Finset (V × V)) : Prop :=
  ∀ ⦃q⦄, q ∈ S → ∀ ⦃q'⦄, q' ∈ S → ∀ ⦃v⦄, v ∈ ends q → v ∈ ends q' → q = q'

theorem Separated.fst {S : Finset (V × V)} (sep : Separated S) :
    (S : Set (V × V)).InjOn Prod.fst := by
  intro q hq q' hq' e
  exact sep hq hq' (mem_ends.mpr (Or.inl rfl)) (mem_ends.mpr (Or.inl e))

def endsOf (S : Finset (V × V)) : Finset V := S.biUnion ends

theorem card_endsOf (S : Finset (V × V)) : (endsOf S).card ≤ 2 * S.card := by
  calc (endsOf S).card ≤ _ := card_biUnion_le
       _ ≤ ∑ _q ∈ S, 2 := sum_le_sum fun q _ => ends_card q
       _ = _ := by simp [Nat.mul_comm]

/-- A maximum-cardinality packing is maximal, so its endpoints hit every pair. -/
theorem exists_packing_cover (S : Finset (V × V)) :
    ∃ P ⊆ S, Separated P ∧ ∀ q ∈ S, ∃ v ∈ ends q, v ∈ endsOf P := by
  classical
  let U := S.powerset.filter Separated
  have hu : (∅ : Finset (V × V)) ∈ U := by simp [U, Separated]
  obtain ⟨P, hp, hm⟩ := U.exists_max_image Finset.card ⟨∅,hu⟩
  obtain ⟨hpS,sep⟩ := mem_filter.mp hp
  refine ⟨P, mem_powerset.mp hpS, sep, ?_⟩
  intro q hq
  by_contra! hd
  have hn : q ∉ P := fun h => hd q.1 (by simp) (mem_biUnion.mpr ⟨q,h,by simp⟩)
  have ns : Separated (insert q P) := by
    intro a ha b hb v hva hvb
    rcases mem_insert.mp ha with ea|haP <;> rcases mem_insert.mp hb with eb|hbP
    · exact ea.trans eb.symm
    · exact False.elim (hd v (ea ▸ hva) (mem_biUnion.mpr ⟨b,hbP,hvb⟩))
    · exact False.elim (hd v (eb ▸ hvb) (mem_biUnion.mpr ⟨a,haP,hva⟩))
    · exact sep haP hbP hva hvb
  have he := hm (insert q P) (mem_filter.mpr ⟨mem_powerset.mpr
    (Finset.insert_subset hq (mem_powerset.mp hpS)), ns⟩)
  simp [hn] at he

/-- The finite dependent product, represented by ordinary pairs. -/
def tagged (S : Finset A) (T : A → Finset B) : Finset (A × B) :=
  S.biUnion (fun a => (T a).image (Prod.mk a))

@[simp] theorem mem_tagged {S : Finset A} {T : A → Finset B} {q : A × B} :
    q ∈ tagged S T ↔ q.1 ∈ S ∧ q.2 ∈ T q.1 := by
  rcases q with ⟨a,b⟩
  simp [tagged]

@[simp] theorem card_tagged (S : Finset A) (T : A → Finset B) :
    (tagged S T).card = ∑ a ∈ S, (T a).card := by
  classical
  rw [tagged, Finset.card_biUnion]
  · apply sum_congr rfl
    intro a ha
    exact card_image_of_injective _ (Prod.mk_right_injective a)
  · intro a _ b _ e
    rw [Function.onFun, Finset.disjoint_left]
    rintro z hz h'z
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨y,_,hy⟩ := mem_image.mp h'z
    exact e (congrArg Prod.fst hy.symm)

/-- Distinct source keys have disjoint target fibres. -/
theorem multiply_le_of_fibres (S : Finset A) (T : Finset B) (f : A → C) (g : B → C)
    (b : ℕ) (inj : (S : Set A).InjOn f)
    (many : ∀ a ∈ S, b ≤ (T.filter (fun x => g x = f a)).card) : S.card * b ≤ T.card := by
  classical
  calc S.card * b ≤ ∑ a ∈ S, (T.filter (fun x => g x = f a)).card := by
         simpa using S.card_nsmul_le_sum (fun a => (T.filter (fun x => g x = f a)).card) b many
       _ = ∑ c ∈ S.image f, (T.filter (fun x => g x = c)).card := by rw [Finset.sum_image inj]
       _ ≤ _ := (Finset.sum_card_fiberwise_eq_card_filter T (S.image f) g).le.trans (card_filter_le ..)

end
end Compiler713.Pin

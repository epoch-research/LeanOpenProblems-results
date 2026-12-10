import Submission.EG.Interface

/-! # Maximal capped edge banks in individual cells

Use physical (either-end) incidences for both the saturation test and client loads.
The edges touched by clients are covered by the union of their incident edge sets.
-/

namespace Research184.Shadows
open Finset
open scoped Classical
variable {V : Type*}

private noncomputable def incident (K : Finset (V × V)) (v : V) : Finset (V × V) :=
  K.filter fun e => e.1 = v ∨ e.2 = v

noncomputable def bankDeg (K : Finset (V × V)) (v : V) : ℕ := (incident K v).card

/-- Each edge contributes at most twice, even if both endpoints belong to `A`. -/
theorem sum_bankDeg_le (K : Finset (V × V)) (A : Finset V) :
    ∑ v ∈ A, bankDeg K v ≤ 2 * K.card := by
  classical
  calc
    _ ≤ ∑ v ∈ A, ((K.filter fun e => e.1 = v).card + (K.filter fun e => e.2 = v).card) := by
      apply sum_le_sum
      intro v _
      rw [bankDeg, incident, filter_or]
      exact card_union_le ..
    _ = (K.filter fun e => e.1 ∈ A).card + (K.filter fun e => e.2 ∈ A).card := by
      rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter K A Prod.fst,
        sum_card_fiberwise_eq_card_filter K A Prod.snd]
    _ ≤ _ := by rw [two_mul]; exact Nat.add_le_add (card_filter_le ..) (card_filter_le ..)

structure IsBank (E K : Finset (V × V)) (M D : ℕ) : Prop where
  sub : K ⊆ E
  size : K.card ≤ M
  deg : ∀ v, bankDeg K v ≤ D
  covers : K.card < M → ∀ e ∈ E, bankDeg K e.1 < D → bankDeg K e.2 < D → e ∈ K

theorem exists_bank (E : Finset (V × V)) (M D : ℕ) :
    ∃ K, IsBank E K M D := by
  classical
  let family := E.powerset.filter fun K => K.card ≤ M ∧ ∀ v, bankDeg K v ≤ D
  have empty_mem : ∅ ∈ family := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simp, fun v => by simp [bankDeg, incident]⟩
  obtain ⟨K, hK, hmax⟩ := family.exists_max_image card ⟨∅, empty_mem⟩
  obtain ⟨hsub, hsize, hdeg⟩ := mem_filter.mp hK
  have hKE := mem_powerset.mp hsub
  refine ⟨K, hKE, hsize, hdeg, ?_⟩
  intro hpart e he hleft hright
  by_contra hn
  have hd v : bankDeg (insert e K) v ≤ D := by
    by_cases h : e.1 = v ∨ e.2 = v
    · have hv : bankDeg K v < D := h.elim (fun h => h ▸ hleft) (fun h => h ▸ hright)
      rw [bankDeg, incident, filter_insert, if_pos h]
      exact (card_insert_le ..).trans (Nat.succ_le_of_lt hv)
    · simpa [bankDeg, incident, filter_insert, h] using hdeg v
  have hin : insert e K ∈ family := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset he hKE), by simpa [card_insert_of_notMem hn] using hpart, hd⟩
  have := hmax _ hin
  rw [card_insert_of_notMem hn] at this
  omega

noncomputable def saturated [Fintype V] (K : Finset (V × V)) (D : ℕ) : Finset V :=
  univ.filter fun v => D ≤ bankDeg K v

/-- Bound the size of the union of all saturation exclusions without integer division. -/
theorem saturated_union_le {I : Type*} [Fintype I] [Fintype V]
    (K : I → Finset (V × V)) (M D : ℕ) (hsize : ∀ i, (K i).card ≤ M) :
    (univ.biUnion (fun i => saturated (K i) D)).card * D ≤ Fintype.card I * (2*M) := by
  classical
  have cell (i : I) : (saturated (K i) D).card * D ≤ 2*M := calc
    _ = ∑ _v ∈ saturated (K i) D, D := by simp
    _ ≤ ∑ v ∈ saturated (K i) D, bankDeg (K i) v := sum_le_sum fun _ hv => (mem_filter.mp hv).2
    _ ≤ 2 * (K i).card := sum_bankDeg_le ..
    _ ≤ _ := Nat.mul_le_mul_left _ (hsize i)
  calc
    _ ≤ (∑ i, (saturated (K i) D).card) * D := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ i, (saturated (K i) D).card * D := sum_mul ..
    _ ≤ ∑ _i : I, 2*M := sum_le_sum fun i _ => cell i
    _ = _ := by simp

noncomputable def outside (K : Finset (V × V)) (B : Finset V) :=
  K.filter fun e => e.1 ∉ B ∧ e.2 ∉ B

private theorem mem_links {G : SimpleGraph V} {L R : Finset V} {e : V × V} :
    e ∈ links G L R ↔ e.1 ∈ L ∧ e.2 ∈ R ∧ G.Adj e.1 e.2 := G.mem_interedges_iff

/-- Restrict the bank to spare edges. A nonfull bank contains all actual client
crossings; a full bank has enough spare edges regardless of the number of crossings. -/
theorem outside_cell {G : SimpleGraph V} {L R U W B : Finset V} {K : Finset (V × V)} {n D : ℕ}
    (hK : IsBank (links G (L \ U) (R \ W)) K (100*n) D)
    (hclean : ∀ v ∈ B, v ∉ U ∧ v ∉ W) (hlow : ∀ v ∈ B, bankDeg K v < D)
    (hload : 2 * (∑ v ∈ B, bankDeg K v) ≤ K.card) :
    outside K B ⊆ links G (L \ (U ∪ B)) (R \ (W ∪ B)) ∧
    min (20*n) (links G (L ∩ B) (R ∩ B)).card ≤ (outside K B).card ∧
    ∀ v, bankDeg (outside K B) v ≤ D := by
  classical
  let touch := B.biUnion (incident K)
  have ht : touch.card ≤ ∑ v ∈ B, bankDeg K v := card_biUnion_le
  have hsub : K ⊆ outside K B ∪ touch := by
    intro e he
    by_cases h₁ : e.1 ∈ B
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e.1, h₁, mem_filter.mpr ⟨he, Or.inl rfl⟩⟩)
    by_cases h₂ : e.2 ∈ B
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e.2, h₂, mem_filter.mpr ⟨he, Or.inr rfl⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨he, h₁, h₂⟩)
  have horder := (card_le_card hsub).trans (card_union_le ..)
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hk, h₁, h₂⟩ := mem_filter.mp he
    obtain ⟨hc, hr, ha⟩ := mem_links.mp (hK.sub hk)
    simp only [mem_sdiff] at hc hr
    exact mem_links.mpr ⟨mem_sdiff.mpr ⟨hc.1, fun h => (mem_union.mp h).elim hc.2 h₁⟩,
      mem_sdiff.mpr ⟨hr.1, fun h => (mem_union.mp h).elim hr.2 h₂⟩, ha⟩
  · by_cases hpart : K.card < 100*n
    · have sub : links G (L ∩ B) (R ∩ B) ⊆ touch := by
        intro e he
        obtain ⟨hL, hR, ha⟩ := mem_links.mp he
        obtain ⟨heL, he₁⟩ := mem_inter.mp hL
        obtain ⟨heR, he₂⟩ := mem_inter.mp hR
        have hk := hK.covers hpart e (mem_links.mpr
          ⟨mem_sdiff.mpr ⟨heL, (hclean _ he₁).1⟩, mem_sdiff.mpr ⟨heR, (hclean _ he₂).2⟩, ha⟩)
          (hlow _ he₁) (hlow _ he₂)
        exact mem_biUnion.mpr ⟨e.1, he₁, mem_filter.mpr ⟨hk, Or.inl rfl⟩⟩
      exact (min_le_right ..).trans ((card_le_card sub).trans (by omega))
    · exact (min_le_left ..).trans (by omega)
  · intro v
    apply le_trans _ (hK.deg v)
    apply card_le_card
    exact filter_subset_filter _ (filter_subset ..)

end Research184.Shadows

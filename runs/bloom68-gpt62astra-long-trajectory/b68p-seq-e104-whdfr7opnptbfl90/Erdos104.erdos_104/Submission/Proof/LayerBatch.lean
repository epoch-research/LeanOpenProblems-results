import Submission.Proof.PoleLayers

/-!
# Deterministic partner batches on the small pole layers

After the hereditary step the paying endpoint classes have *fixed* size bound `L`.
A partition into batches of `k` endpoints therefore works in place of random sampling:
at any tick the partner multiplicity is at most `L` times the number of batches hit.
Both predictions use single common batches chosen on the whole table.
-/

namespace Audit104.PoleLayer
open Finset
open scoped Classical
noncomputable section

namespace Batch
variable {P : Type*}

/-- Batch labels are quotients of arbitrary enumerating indices by `k`. Outside the
physical pool there is no significance to this function. -/
def number (s : Finset P) (k : ℕ) (p : P) : ℕ :=
  if h : p ∈ s then (s.equivFin ⟨p,h⟩).val / k else 0

def pool (s : Finset P) (k j : ℕ) := s.filter fun p ↦ number s k p = j

theorem number_mem {s : Finset P} {i : P} (hi : i ∈ s) (k : ℕ) :
    number s k i ∈ range (s.card/k+1) := by
  simp only [number, dif_pos hi, mem_range, Nat.lt_succ_iff]
  exact Nat.div_le_div_right (s.equivFin ⟨i,hi⟩).isLt.le

theorem card_pool_le (s : Finset P) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    (pool s k j).card ≤ k := by
  let f (x : P) := if h : x ∈ s then (s.equivFin ⟨x,h⟩).val % k else 0
  calc
    _ ≤ (range k).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        have h := (mem_filter.mp hx).1
        simp [f, h, Nat.mod_lt _ hk]
      · intro x hx y hy hxy
        obtain ⟨hx, h1⟩ := mem_filter.mp hx
        obtain ⟨hy, h2⟩ := mem_filter.mp hy
        have hv : (s.equivFin ⟨x,hx⟩).val / k = (s.equivFin ⟨y,hy⟩).val / k := by
          simpa [number, hx, hy] using h1.trans h2.symm
        simp only [f, dif_pos hx, dif_pos hy] at hxy
        have e : (s.equivFin ⟨x,hx⟩).val = (s.equivFin ⟨y,hy⟩).val := by
          simpa only [Nat.div_add_mod] using congrArg₂ (· + ·) (congrArg (k * ·) hv) hxy
        exact congrArg Subtype.val (s.equivFin.injective (Fin.ext e))
    _ = k := card_range k

/-- A product count uses two shared batch identifiers. The members of `S e` and
`U e` need not coincide, nor do they need to be independent within an edge. -/
theorem two_choice {E I J : Type*} (G : Finset E) {B : Finset I} {C : Finset J}
    (hB : B.Nonempty) (hC : C.Nonempty) (S : E → Finset I) (U : E → Finset J)
    (hs : ∀ e ∈ G, S e ⊆ B) (hu : ∀ e ∈ G, U e ⊆ C)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ∀ e ∈ G, ρ * B.card ≤ (S e).card)
    (hr : ∀ e ∈ G, ρ * C.card ≤ (U e).card) :
    ∃ i ∈ B, ∃ j ∈ C, ρ^2 * G.card ≤ ((G.filter fun e ↦ i ∈ S e ∧ j ∈ U e).card : ℝ) := by
  let f (ij : I × J) (e : E) := ij.1 ∈ S e ∧ ij.2 ∈ U e
  have hid : ∑ ij ∈ B ×ˢ C, ((G.filter (f ij)).card : ℝ) =
      ∑ e ∈ G, ((S e).card : ℝ) * (U e).card := by
    rw [← Nat.cast_sum, Model.sum_card_filter_swap, Nat.cast_sum]
    apply sum_congr rfl
    intro e he
    have heq : ((B ×ˢ C).filter (fun ij ↦ f ij e)) = S e ×ˢ U e := by
      ext ij
      simp only [f, mem_filter, mem_product, and_iff_right_iff_imp]
      rintro ⟨h₁,h₂⟩
      exact ⟨hs e he h₁, hu e he h₂⟩
    rw [heq, card_product, Nat.cast_mul]
  have hb : ∑ _ij ∈ B ×ˢ C, (ρ^2 * G.card) ≤ ∑ ij ∈ B ×ˢ C, ((G.filter (f ij)).card : ℝ) := by
    rw [hid]
    calc
      _ = ∑ _e ∈ G, (ρ * B.card) * (ρ * C.card) := by simp only [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]; ring
      _ ≤ _ := sum_le_sum fun e he ↦ mul_le_mul (hl e he) (hr e he) (by positivity) (by positivity)
  obtain ⟨⟨i,j⟩, hmem, hgood⟩ := exists_le_of_sum_le (hB.product hC) hb
  exact ⟨i, (mem_product.mp hmem).1, j, (mem_product.mp hmem).2, hgood⟩

end Batch

namespace Model
variable {P E V K : Type*} {T : Table P E} (D : Model T V K) [Fintype V]

def hitTicks (G : Finset E) (L : ℕ) (i : P) (S : Finset P) := D.layers.filter fun l ↦
  ((D.neighbors G L l i) ∩ S).Nonempty

theorem neighbor_spec {G : Finset E} {L : ℕ} {l : V × ℕ} {i j : P}
    (hj : j ∈ D.neighbors G L l i) : i ∈ T.ends ∧ j ∈ T.ends ∧ i ≠ j ∧
    l.2 < 2 * D.contact l.1 i j := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hj
  obtain ⟨he,hs⟩ := mem_filter.mp he
  obtain ⟨_,hp,_⟩ := mem_filter.mp hs
  have h := (D.follow_contact e l.1 hp.1)
  have hqr := T.qr_ne e
  have ht : l.2 < 2 * D.contact l.1 (T.q e) (T.r e) := hp.2.2.trans_le (Nat.mul_le_mul_left 2 h)
  rcases (mem_filter.mp he).2 with hi|hi
  · subst i
    simpa only [Table.partner, if_pos rfl] using And.intro (T.q_end e) ⟨T.r_end e, hqr, ht⟩
  · subst i
    have heq := (D.label_spec l _ (T.q_end e) _ (T.r_end e) hqr).2 ht
    simpa only [Table.partner, if_neg hqr] using And.intro (T.r_end e)
      ⟨T.q_end e, hqr.symm, (D.label_spec l _ (T.r_end e) _ (T.q_end e) hqr.symm).1 heq.symm⟩

theorem pairTicks_le (G : Finset E) (L : ℕ) (i j : P) :
    (D.layers.filter fun l ↦ j ∈ D.neighbors G L l i).card ≤ 2 * ∑ v, D.contact v i j := by
  rw [D.count_ticks, mul_sum]
  apply sum_le_sum
  intro v _
  rw [← card_range (2 * D.contact v i j)]
  exact card_le_card fun _ h ↦ mem_range.mpr (D.neighbor_spec (mem_filter.mp h).2).2.2.2

theorem hitTicks_cap (G : Finset E) (L : ℕ) (i : P) (S : Finset P) {H : ℝ}
    (hH : 0 ≤ H) (hcap : D.HeightCaps H) : ((D.hitTicks G L i S).card : ℝ) ≤ S.card * (4 * H) := by
  let pairs (j : P) := D.layers.filter (fun l ↦ j ∈ D.neighbors G L l i)
  have hu : D.hitTicks G L i S ⊆ S.biUnion pairs := by
    intro l hl
    obtain ⟨hh,j,hj⟩ := mem_filter.mp hl
    exact mem_biUnion.mpr ⟨j, (mem_inter.mp hj).2, mem_filter.mpr ⟨hh,(mem_inter.mp hj).1⟩⟩
  calc
    _ ≤ ((∑ j ∈ S, (pairs j).card : ℕ) : ℝ) := by exact_mod_cast (card_le_card hu).trans card_biUnion_le
    _ = ∑ j ∈ S, ((pairs j).card : ℝ) := Nat.cast_sum ..
    _ ≤ ∑ _j ∈ S, (4*H) := by
      apply sum_le_sum
      intro j _
      rcases (pairs j).eq_empty_or_nonempty with he|⟨l,hl⟩
      · simp [he, hH]
      · obtain ⟨hi,hj,hn,_⟩ := D.neighbor_spec (mem_filter.mp hl).2
        have hb := hcap.pair (i,j) (mem_offDiag.mpr ⟨hi,hj,hn⟩)
        have hp := Nat.cast_le (α := ℝ) |>.mpr (D.pairTicks_le G L i j)
        push_cast at hp
        change ((D.layers.filter _).card : ℝ) ≤ _
        push_cast at hb
        linarith
    _ = _ := by simp

/-- Sum over the actual hit sets, without counting several partners on one tick. -/
theorem load_le_sum_hits [Fintype E] (G : Finset E) (L k : ℕ) (i : P) :
    ∑ l ∈ D.layers, (D.neighbors G L l i).card ≤
      L * ∑ b ∈ range (T.ends.card/k+1), (D.hitTicks G L i (Batch.pool T.ends k b)).card := by
  let B := range (T.ends.card/k+1)
  let hit (b : ℕ) (l : V × ℕ) := ((D.neighbors G L l i) ∩ Batch.pool T.ends k b).Nonempty
  change _ ≤ L * ∑ b ∈ B, (D.layers.filter (hit b)).card
  rw [sum_card_filter_swap, mul_sum]
  apply sum_le_sum
  intro l _
  rcases (D.neighbors G L l i).eq_empty_or_nonempty with he | h
  · simp [he]
  · obtain ⟨j,hj⟩ := h
    have hm := (D.neighbor_spec hj).2.1
    have hb : (B.filter fun b ↦ hit b l).Nonempty := ⟨Batch.number T.ends k j,
      mem_filter.mpr ⟨Batch.number_mem hm k, j, mem_inter.mpr ⟨hj,mem_filter.mpr ⟨hm,rfl⟩⟩⟩⟩
    exact (D.neighbors_lt ⟨j,hj⟩).1.le.trans (Nat.le_mul_of_pos_right _ (card_pos.mpr hb))

/-- A positive fraction of the batches at one used endpoint have jointly many
hit ticks. In the hypothesis `L * B.card * (2*t)` is on the scale `n*J`. -/
theorem goodBatches [Fintype E] (G : Finset E) (i : P) {L k : ℕ}
    (hL : 0 < L) (hk : 0 < k) {H t : ℝ} (hH : 0 ≤ H) (ht : 0 ≤ t) (hc : D.HeightCaps H)
    (hm : L * ((T.ends.card/k+1 : ℕ) : ℝ) * (2*t) ≤
      (∑ l ∈ D.layers, (D.neighbors G L l i).card : ℕ)) :
    ((T.ends.card/k+1 : ℕ) : ℝ) * t ≤
      (((range (T.ends.card/k+1)).filter (fun b ↦ t ≤ ((D.hitTicks G L i (Batch.pool T.ends k b)).card : ℝ))).card : ℝ) *
      ((k : ℝ) * (4*H)) := by
  let B := range (T.ends.card/k+1)
  let w (b : ℕ) := ((D.hitTicks G L i (Batch.pool T.ends k b)).card : ℝ)
  have hticks (b) : w b ≤ (k : ℝ) * (4*H) :=
    (D.hitTicks_cap G L i _ hH hc).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Batch.card_pool_le _ hk b)) (by positivity))
  have hlow := hm.trans (Nat.cast_le (α := ℝ) |>.mpr (D.load_le_sum_hits G L k i))
  rw [Nat.cast_mul, Nat.cast_sum] at hlow
  have hlow' : (B.card : ℝ)*(2*t) ≤ ∑ b ∈ B, w b := by
    apply le_of_mul_le_mul_left (a := (L : ℝ)) _ (Nat.cast_pos.mpr hL)
    simpa only [B, card_range, w, mul_assoc] using hlow
  have hhi : ∑ b ∈ B, w b ≤ B.card*t + ((B.filter fun b ↦ t ≤ w b).card : ℝ) * (k*(4*H)) := by
    calc
      _ ≤ ∑ b ∈ B, (t + if t ≤ w b then (k:ℝ)*(4*H) else 0) := by
        apply sum_le_sum
        intro b _
        split_ifs with h
        · linarith [hticks b]
        · simpa using (not_le.mp h).le
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp
  change ((T.ends.card/k+1 : ℕ) : ℝ)*t ≤ ((B.filter fun b ↦ t ≤ w b).card : ℝ)*_
  have hb : B.card = T.ends.card/k+1 := card_range _
  rw [← hb]
  linarith

/-- Deterministic replacement for two independent samples. The conclusion concerns
actual distinct sites of `G`, and simultaneous bounds on *unions* of partner hits
for their two witnesses, not a sum of a fresh length for every partner. -/
theorem two_batches [Fintype E] (G : Finset E) {L k n : ℕ} (hL : 0 < L) (hk : 0 < k)
    (hkn : k ≤ n) (hn : T.ends.card ≤ n) {a C J : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (hJ : 0 < J)
    (hc : D.HeightCaps (C*J)) (hm : ∀ i, (T.incident G i).Nonempty → a*n*J ≤
      (∑ l ∈ D.layers, (D.neighbors G L l i).card : ℕ)) :
    ∃ S ⊆ T.ends, ∃ U ⊆ T.ends, S.card ≤ k ∧ U.card ≤ k ∧
      (a/(16*L*C))^2 * G.card ≤ ((G.filter fun e ↦
        a*k*J/(4*L) ≤ ((D.hitTicks G L (T.q e) S).card : ℝ) ∧
        a*k*J/(4*L) ≤ ((D.hitTicks G L (T.r e) U).card : ℝ)).card : ℝ) := by
  let B := range (T.ends.card/k+1)
  let ρ := a/(16*(L:ℝ)*C)
  let u := (k:ℝ)*(4*(C*J))
  let t := a*k*J/(4*L)
  let pass (i : P) := B.filter fun j ↦ t ≤ ((D.hitTicks G L i (Batch.pool T.ends k j)).card : ℝ)
  have hb : B.card = T.ends.card/k+1 := card_range _
  have h₀ : B.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu : 0 < u := by dsimp [u]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have htu : ρ*u = t := by dsimp [ρ,u,t]; field_simp; ring
  have hbnd : ((T.ends.card/k+1 : ℕ) : ℝ)*k ≤ 2*(n:ℝ) := by
    exact_mod_cast (show (T.ends.card/k+1)*k ≤ 2*n by
      rw [Nat.add_mul,Nat.one_mul,two_mul]
      exact Nat.add_le_add ((Nat.div_mul_le_self _ _).trans hn) hkn)
  have htime : (L:ℝ)*((T.ends.card/k+1 : ℕ) : ℝ)*(2*t) ≤ a*n*J := calc
    _ = (a*J/2)*(((T.ends.card/k+1 : ℕ) : ℝ)*k) := by dsimp [t]; field_simp; ring
    _ ≤ (a*J/2)*(2*(n:ℝ)) := mul_le_mul_of_nonneg_left hbnd (by positivity)
    _ = _ := by ring
  have hgood (i : P) (hi : (T.incident G i).Nonempty) : ρ * (B.card : ℝ) ≤ (pass i).card := by
    apply le_of_mul_le_mul_right (a := u) _ hu
    have h := D.goodBatches G i hL hk (mul_pos hC hJ).le ht hc (htime.trans (hm i hi))
    calc
      _ = ((T.ends.card/k+1 : ℕ) : ℝ)*t := by rw [← htu,hb]; ring
      _ ≤ _ := h
  obtain ⟨b,_,c,_,h⟩ := Batch.two_choice G h₀ h₀ (fun e ↦ pass (T.q e)) (fun e ↦ pass (T.r e))
    (fun _ _ ↦ filter_subset ..) (fun _ _ ↦ filter_subset ..) hρ
    (fun e he ↦ hgood _ ⟨e,mem_filter.mpr ⟨he,Or.inl rfl⟩⟩)
    (fun e he ↦ hgood _ ⟨e,mem_filter.mpr ⟨he,Or.inr rfl⟩⟩)
  refine ⟨Batch.pool T.ends k b, filter_subset .., Batch.pool T.ends k c, filter_subset ..,
    Batch.card_pool_le _ hk b, Batch.card_pool_le _ hk c, h.trans ?_⟩
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro e he
  simp only [pass, mem_filter] at he
  obtain ⟨he,⟨_,h₁⟩,_,h₂⟩ := he
  exact mem_filter.mpr ⟨he,h₁,h₂⟩

end Model
end
end Audit104.PoleLayer

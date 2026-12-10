import Submission.EG.SparseRowsPacking

/-! An even piece of a label bin becomes a cyclically joined row. Peel off
full pieces before handling a short row and at most one unused edge. -/

namespace EG.SparseRows

/-- Put an edge in the label order of its bin (break ties by retaining its order). -/
private def forward (f : ℕ → ℕ) (e : Edge) := if f e.1 ≤ f e.2 then e else e.swap

private theorem forward_spec (f : ℕ → ℕ) (e : Edge) : key (forward f e) = key e ∧
    (f (forward f e).1, f (forward f e).2) = edge (f e.1) (f e.2) := by
  by_cases hl : f e.1 ≤ f e.2
  · simp [forward, hl, edge]
  · have hr := le_of_not_ge hl
    exact ⟨by rw [forward, if_neg hl]; exact edge_comm e.2 e.1,
      by simp [forward, hl, edge, min_eq_right hr, max_eq_left hr]⟩

private def alternate : List Edge → List Edge
  | a :: b :: l => a :: b.swap :: alternate l
  | l => l

private theorem alternate_keys (l : List Edge) : (alternate l).map key = l.map key := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: l =>
    change key a :: key b.swap :: (alternate l).map key = key a :: key b :: l.map key
    rw [show key b.swap = key b from edge_comm .., alternate_keys l]

/-- Link two prescribed boundary segments through the alternating even sequence. -/
private theorem alternate_chain {f : ℕ → ℕ} {i j : ℕ} {l : List Edge} (heven : l.length % 2 = 0)
    (hlab : ∀ b ∈ l, f b.1 = i ∧ f b.2 = j) {p z : List ℕ}
    (hp : f (p.getLastD 0) = i) (hz : f (z.headD 0) = i) :
    (p :: ((alternate l).map word ++ [z])).IsChain (fun a b => f (a.getLastD 0) = f (b.headD 0)) := by
  match l with
  | [] => exact List.isChain_cons_cons.mpr ⟨hp.trans hz.symm, .singleton _⟩
  | [a] => simp at heven
  | a :: b :: l =>
    have ha := hlab a (by simp)
    have hb := hlab b (by simp)
    have ht : l.length % 2 = 0 := by simp only [List.length_cons] at heven; omega
    exact List.isChain_cons_cons.mpr ⟨hp.trans ha.1.symm, List.isChain_cons_cons.mpr
      ⟨ha.2.trans hb.2.symm, alternate_chain ht (fun e he => hlab e
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))) (p := word b.swap) hb.1 hz⟩⟩

private theorem alternate_joined {f : ℕ → ℕ} {i j : ℕ} {l : List Edge} (heven : l.length % 2 = 0)
    (hlab : ∀ b ∈ l, f b.1 = i ∧ f b.2 = j) : Joined f ((alternate l).map word) := by
  match l with
  | [] => exact .nil
  | [a] => simp at heven
  | a :: b :: l =>
    have ha := (hlab a (by simp)).1
    exact (alternate_chain heven hlab (p := [a.1]) (z := word a) ha ha).tail

private theorem nodes_nodup {D f i j K} {r : List Edge} (h : Bin D f i j K) (hn : (r.map key).Nodup)
    (hm : ∀ b ∈ r, key b ∈ K) : (r.flatMap word).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun b hb => by simp [word, (segment_on h.onD (hm b hb)).2.2], ?_⟩
  have hp : r.Pairwise (fun a b => key a ≠ key b) := List.pairwise_map.mp hn
  apply hp.imp_of_mem
  intro a b ha hb hne
  apply List.disjoint_toFinset_iff_disjoint.mp
  rw [word_toFinset, word_toFinset, ← verts_key a, ← verts_key b]
  exact h.matching _ (hm a ha) _ (hm b hb) hne

private theorem even_chunk {D f i j K d} (h : Bin D f i j K) (heven : K.card % 2 = 0)
    (hsize : K.card ≤ 2*d) : ∃ rs, Packing f d K rs ∅ ∧ rs.length ≤ 1 := by
  by_cases hz : K = ∅
  · subst K; exact ⟨[], Packing.unused .., by simp⟩
  let l := K.toList.map (forward f)
  let r := alternate l
  have hk : r.map key = K.toList := calc
    r.map key = l.map key := alternate_keys l
    _ = K.toList.map (key ∘ forward f) := List.map_map
    _ = K.toList.map (fun e => e) := List.map_congr_left fun e he =>
      (forward_spec f e).1.trans (key_eq (h.onD e (Finset.mem_toList.mp he)).2.2.le)
    _ = _ := List.map_id' _
  have hlen : r.length = K.card := by simpa only [List.length_map, Finset.length_toList] using congrArg List.length hk
  have hn : (r.map key).Nodup := hk ▸ K.nodup_toList
  have hm (b : Edge) (hb : b ∈ r) : key b ∈ K := by
    apply Finset.mem_toList.mp; rw [← hk]; exact List.mem_map_of_mem hb
  refine ⟨[r], Packing.single ⟨?_, nodes_nodup h hn hm, ?_, hlen ▸ hsize⟩ hn
    (by rw [hk, Finset.toList_toFinset]), by simp⟩
  · intro hr
    exact hz (Finset.card_eq_zero.mp (by rw [← hlen, hr]; rfl))
  · apply alternate_joined (i := i) (j := j) (l := l)
    · rwa [List.length_map, Finset.length_toList]
    · intro b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact Prod.mk.inj ((forward_spec f e).2.trans (h.labels e (Finset.mem_toList.mp he)))

/-- Each full chunk pays for itself with its edges; only the tail of this bin
needs an additive allowance (one short row and one possible singleton). -/
theorem pack_bin {D f i j K d} (hd : 0 < d) (h : Bin D f i j K) :
    ∃ rs F, Packing f d K rs F ∧ (rs.length + F.card)*d ≤ K.card + 2*d := by
  induction K using Finset.strongInductionOn with | _ K ih
  let n := 2 * min d (K.card / 2)
  have hn : n ≤ K.card := by dsimp [n]; omega
  obtain ⟨A, hA, hsize⟩ := Finset.exists_subset_card_eq hn
  obtain ⟨rs, hp, hlen⟩ := even_chunk (d := d) (h.mono hA) (by rw [hsize]; dsimp [n]; omega)
    (by rw [hsize]; dsimp [n]; omega)
  have hcard : (K \ A).card = K.card - n := by rw [Finset.card_sdiff_of_subset hA, hsize]
  by_cases hfull : 2*d ≤ K.card
  · have hf : n = 2*d := by dsimp [n]; rw [min_eq_left (by omega)]
    have hlt : (K \ A).card < K.card := by omega
    have hss : K \ A ⊂ K := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,
      fun he => hlt.ne (congrArg Finset.card he)⟩
    obtain ⟨ts, F, hq, hc⟩ := ih _ hss (h.mono Finset.sdiff_subset)
    have hpq := hp.append hq Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset hA, Finset.empty_union] at hpq
    refine ⟨rs ++ ts, F, hpq, ?_⟩
    rw [List.length_append, Nat.add_assoc, Nat.add_mul]
    have hfront := Nat.mul_le_mul_right d hlen
    rw [one_mul] at hfront
    omega
  · have hsmall : (K \ A).card ≤ 1 := by dsimp [n] at hcard; omega
    have hpq := hp.append (Packing.unused f d (K \ A)) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset hA, List.append_nil, Finset.empty_union] at hpq
    exact ⟨rs, K \ A, hpq, (Nat.mul_le_mul_right d (show rs.length + (K \ A).card ≤ 2 by omega)).trans
      (Nat.le_add_left ..)⟩

end EG.SparseRows

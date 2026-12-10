import Submission.ReservoirChannel
import Submission.ReservoirHit
import Submission.ReservoirDiam

/-!
# One channel avoiding a forbidden set

Hit the neighborhoods in the residual set, then join each hitting vertex to one
root by a short walk inside that set. Only the supports of the root walks are
needed as centers.
-/

open SimpleGraph

namespace Erdos184.Highmin

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- Hit every neighborhood from `C` in `S`, with a short walk from each hit to
one common root. The walks are in the ambient graph but stay entirely in `S`. -/
private theorem exists_hit_root_walks (J : SimpleGraph V) (C S : Finset V) {d R : ℕ}
    (hV : 0 < Fintype.card V) (hd : 0 < d) (hcard : Fintype.card V ≤ d * R)
    (hC : C.Nonempty) (hSC : S ⊆ C) (hdeg : ∀ x ∈ C, d ≤ (J.neighborFinset x ∩ S).card)
    (hconn : (J.induce (S : Set V)).Preconnected) :
    ∃ H : Finset V, H.card ≤ R * (Nat.log2 (C.card + 1) + 1) ∧
      (∀ x ∈ C, ∃ h : H, J.Adj x (h : V)) ∧
      ∃ r : V, ∀ h : H, ∃ p : J.Walk (h : V) r,
        p.length ≤ 3 * R + 3 ∧ ∀ z ∈ p.support, z ∈ S := by
  let f (x : V) := J.neighborFinset x ∩ S
  obtain ⟨H, hH, hhit, hHcard⟩ :=
    Core.exists_small_hitting_set_of_card_le_mul C f hV hd hcard hdeg
  have hHS : H ⊆ S := by
    intro h hh
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp (hH hh)
    exact (Finset.mem_inter.mp hx).2
  have hit (x : V) (hx : x ∈ C) : ∃ h : H, J.Adj x (h : V) := by
    obtain ⟨h, hh⟩ := hhit x hx
    obtain ⟨hhH, hhf⟩ := Finset.mem_inter.mp hh
    exact ⟨⟨h, hhH⟩, (J.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hhf).1⟩
  obtain ⟨x₀, hx₀⟩ := hC
  obtain ⟨r, _⟩ := hit x₀ hx₀
  let root : (S : Set V) := ⟨r.val, hHS r.property⟩
  have : Nonempty (S : Set V) := ⟨root⟩
  let : Fintype (S : Set V) := Subtype.fintype (· ∈ (S : Set V))
  have hmin : d ≤ (J.induce (S : Set V)).minDegree := by
    apply le_minDegree_of_forall_le_degree
    intro v
    have heq := congrArg Finset.card (map_neighborFinset_induce (G := J) (s := (S : Set V)) v)
    simp only [Finset.card_map, card_neighborFinset_eq_degree, Finset.toFinset_coe] at heq
    exact (hdeg v (hSC v.property)).trans_eq heq.symm
  have hsize : Fintype.card (S : Set V) ≤ d * R :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hcard
  refine ⟨H, hHcard, hit, root.val, ?_⟩
  intro h
  let v : (S : Set V) := ⟨h.val, hHS h.property⟩
  obtain ⟨q, hq⟩ := Core.exists_short_walk_of_card_le_mul _ hconn hd hmin hsize v root
  let ι := (Embedding.induce (G := J) (S : Set V)).toHom
  refine ⟨q.map ι, (q.length_map ι).le.trans hq, ?_⟩
  intro z hz
  change z ∈ (q.map ι).support at hz
  rw [Walk.support_map] at hz
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
  exact w.property

open scoped Classical in
/-- One small routing channel in `C` avoiding `Y`. -/
theorem channel_step (J : SimpleGraph V) (C Y : Finset V) (k : ℕ)
    (hk : 10 ^ 7 ≤ k) (hV : 0 < Fintype.card V) (hcard : Fintype.card V ≤ 2 * k ^ 1000)
    (hlog : Nat.log2 (Fintype.card V * Fintype.card V + 1) + 1 ≤ k)
    (hC : C.Nonempty) (_hYC : Y ⊆ C) (hY : Y.card ≤ k ^ 938)
    (hdeg : ∀ v ∈ C, k ^ 997 ≤ (J.neighborFinset v ∩ C).card)
    (hconn : (J.induce (↑(C \ Y) : Set V)).Preconnected) :
    ∃ D : Finset V, D ⊆ C \ Y ∧ D.card ≤ k ^ 8 ∧ Channel J C D k := by
  let S := C \ Y
  let d := (k ^ 997 + 1) / 2
  let R := 4 * k ^ 3
  have hkpos : 0 < k := by omega
  have hd : 0 < d := by
    have := pow_pos hkpos 997
    dsimp [d]; omega
  -- Deleting `Y` costs at most half of any neighborhood.
  have hsep : 2 * k ^ 938 ≤ k ^ 997 := calc
    2 * k ^ 938 ≤ k ^ 59 * k ^ 938 :=
      Nat.mul_le_mul_right _ ((show 2 ≤ k by omega).trans (Nat.le_pow (by decide)))
    _ = k ^ 997 := by ring
  have hrem (v : V) (hv : v ∈ C) : d ≤ (J.neighborFinset v ∩ S).card := by
    have hspace : d + Y.card ≤ k ^ 997 := by dsimp [d]; omega
    have hdrop := Finset.card_le_card_sdiff_add_card (s := J.neighborFinset v ∩ C) (t := Y)
    rw [Finset.inter_sdiff_assoc] at hdrop
    exact Nat.le_of_add_le_add_right (hspace.trans ((hdeg v hv).trans hdrop))
  -- Rounding `d` up gives the universe bound even for odd `k`.
  have hR : Fintype.card V ≤ d * R := calc
    Fintype.card V ≤ 2 * k ^ 1000 := hcard
    _ = (2 * k ^ 997) * k ^ 3 := by ring
    _ ≤ (d * 4) * k ^ 3 := Nat.mul_le_mul_right _ (by dsimp [d]; omega)
    _ = d * R := Nat.mul_assoc ..
  obtain ⟨H, hH, hit, r, hwalk⟩ := exists_hit_root_walks J C S hV hd hR hC
    Finset.sdiff_subset hrem hconn
  choose p hpLen hpS using hwalk
  have hlogC : Nat.log2 (C.card + 1) + 1 ≤ k := by
    refine le_trans ?_ hlog
    simp only [Nat.log2_eq_log_two]
    exact Nat.succ_le_succ (Nat.log_monotone (Nat.succ_le_succ
      (C.card_le_univ.trans (Nat.le_mul_self _))))
  have hHcard : H.card ≤ 4 * k ^ 4 := calc
    H.card ≤ R * k := hH.trans (Nat.mul_le_mul_left R hlogC)
    _ = 4 * k ^ 4 := by dsimp [R]; ring
  let body (h : H) := (p h).support.toFinset
  let D := H.attach.biUnion body
  have memD (h : H) {z : V} (hz : z ∈ (p h).support) : z ∈ D :=
    Finset.mem_biUnion.mpr ⟨h, Finset.mem_attach _ _, List.mem_toFinset.mpr hz⟩
  -- Each spoke needs at most this many centers, counting both ends.
  have hlen (h : H) : (p h).length + 1 ≤ 16 * k ^ 3 := by
    have hp := hpLen h
    have := pow_pos hkpos 3
    dsimp [R] at hp
    omega
  refine ⟨D, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨h, _, hzh⟩ := Finset.mem_biUnion.mp hz
    exact hpS h z (List.mem_toFinset.mp hzh)
  · calc
      D.card ≤ H.attach.card * (16 * k ^ 3) :=
        Finset.card_biUnion_le_card_mul _ body _ fun h _ =>
          ((p h).support.toFinset_card_le.trans_eq (p h).length_support).trans (hlen h)
      _ ≤ (4 * k ^ 4) * (16 * k ^ 3) := by
        rw [Finset.card_attach]; exact Nat.mul_le_mul_right _ hHcard
      _ = 64 * k ^ 7 := by ring
      _ ≤ k * k ^ 7 := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ 8 := by ring
  · intro x hx y hy
    obtain ⟨a, ha⟩ := hit x hx
    obtain ⟨b, hb⟩ := hit y hy
    refine ⟨(Walk.cons ha (p a)).append (Walk.cons hb (p b)).reverse, ?_, ?_⟩
    · simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons]
      calc
        _ ≤ 16 * k ^ 3 + 16 * k ^ 3 := Nat.add_le_add (hlen a) (hlen b)
        _ = 32 * k ^ 3 := by ring
        _ ≤ k ^ 6 * k ^ 3 := Nat.mul_le_mul_right _
          ((show 32 ≤ k by omega).trans (Nat.le_pow (by decide)))
        _ = k ^ 9 := by ring
    · intro z hz
      simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
        Walk.support_cons, List.mem_cons] at hz
      rcases hz with (hx' | ha') | (hy' | hb')
      · exact Or.inl hx'
      · exact Or.inr (Or.inr (memD a ha'))
      · exact Or.inr (Or.inl hy')
      · exact Or.inr (Or.inr (memD b hb'))

end Erdos184.Highmin

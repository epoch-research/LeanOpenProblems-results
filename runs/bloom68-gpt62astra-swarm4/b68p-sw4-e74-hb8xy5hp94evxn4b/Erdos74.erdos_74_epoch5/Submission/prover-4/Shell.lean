import Submission.Cover
 
/-! # Coloring by multiscale bipartite shells -/

open SimpleGraph

namespace Erdos74

private theorem shell_colorable {V : Type*} (G : SimpleGraph V) (A : ℕ → Set V)
    (h0 : A 0 = ∅)
    (hnb : ∀ i {x y}, x ∈ A i → G.Adj x y → y ∈ A (i+1))
    (hbi : ∀ i, (G.induce (A (i+1) \ A i)).IsBipartite)
    (htail : (G.induce {v | ¬ ∃ i, v ∈ A (i+1)}).IsBipartite) : G.Colorable 4 := by
  classical
  let inside (v : V) := ∃ i, v ∈ A (i+1)
  let lev (v : V) := if h : inside v then Nat.find h else 0
  let shell (i : ℕ) := A (i+1) \ A i
  have hmem {v : V} (hv : inside v) : v ∈ shell (lev v) := by
    change v ∈ A (lev v + 1) ∧ v ∉ A (lev v)
    simp only [lev, dif_pos hv]
    refine ⟨Nat.find_spec hv, fun hm ↦ ?_⟩
    cases hj : Nat.find hv with
    | zero => simp [hj, h0] at hm
    | succ j => exact Nat.find_min hv (m := j) (by omega) (hj ▸ hm)
  have hnears {x y : V} (hxy : G.Adj x y) (hx : inside x) : inside y :=
    ⟨lev x + 1, hnb _ (hmem hx).1 hxy⟩
  have hbd {x y : V} (hxy : G.Adj x y) (hx : inside x) (hy : inside y) :
      lev y ≤ lev x + 1 := by
    rw [show lev y = Nat.find hy from dif_pos hy]
    exact Nat.find_min' hy (hnb _ (hmem hx).1 hxy)
  let col (i : ℕ) (v : V) : Fin 2 := if h : v ∈ shell i then (hbi i).some ⟨v, h⟩ else 0
  let tailcol (v : V) : Fin 2 := if h : ¬inside v then htail.some ⟨v, h⟩ else 0
  let firstBit (v : V) : Fin 2 := ⟨lev v % 2, Nat.mod_lt _ (by decide)⟩
  let secondBit (v : V) : Fin 2 := if inside v then col (lev v) v else tailcol v
  let c : G.Coloring (Fin 2 × Fin 2) := Coloring.mk (fun v ↦ (firstBit v, secondBit v)) <| by
    intro v w hadj he
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    change firstBit v = firstBit w at ha
    change secondBit v = secondBit w at hb
    by_cases hv : inside v
    · have hw : inside w := hnears hadj hv
      have hvw := hbd hadj hv hw
      have hwv := hbd hadj.symm hw hv
      have hpar : lev v % 2 = lev w % 2 := congrArg Fin.val ha
      have hlev : lev w = lev v := by omega
      have hmw : w ∈ shell (lev v) := hlev ▸ hmem hw
      change (if inside v then col (lev v) v else tailcol v) = (if inside w then col (lev w) w else tailcol w) at hb
      rw [if_pos hv, if_pos hw, hlev] at hb
      simp only [col, dif_pos (hmem hv), dif_pos hmw] at hb
      exact (hbi (lev v)).some.valid (show (G.induce (shell (lev v))).Adj ⟨v,hmem hv⟩ ⟨w,hmw⟩ from hadj) hb
    · have hw : ¬inside w := fun hw ↦ hv (hnears hadj.symm hw)
      simp only [secondBit, if_neg hv, if_neg hw, tailcol, dif_pos hv, dif_pos hw] at hb
      exact htail.some.valid (show (G.induce {v | ¬inside v}).Adj ⟨v,hv⟩ ⟨w,hw⟩ from hadj) hb
  simpa using c.colorable

/-- If increasingly large scales can be cleared of odd closed walks by few edges,
then the graph admits one coloring with four colors. -/
theorem colorable_of_short_loop_sets {V : Type*} (G : SimpleGraph V)
    (F : ℕ → Finset (Sym2 V)) (hf : ∀ i, (F i).card ≤ i)
    (hp : ∀ i x (p : (G.deleteEdges (↑(F i) : Set (Sym2 V))).Walk x x),
      p.length ≤ 100 * (i+3)^5 → Even p.length) : G.Colorable 4 := by
  classical
  let ends (i : ℕ) := (F i).biUnion Sym2.toFinset
  let T (i : ℕ) := (Finset.range (i+1)).biUnion ends
  have hcard (i : ℕ) : (T i).card ≤ (i+1)*(2*i) := by
    have hc (j : ℕ) : (ends j).card ≤ 2 * j := by
      have hs (e : Sym2 V) : e.toFinset.card ≤ 2 := by
        rw [Sym2.card_toFinset]; split <;> decide
      calc
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ (F j).card • (2:ℕ) := Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hs e
        _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right 2 (hf j)
    calc
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ (Finset.range (i+1)).card • (2*i) := Finset.sum_le_card_nsmul _ _ _ <| by
        intro j hj
        exact (hc j).trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      _ = _ := by simp
  have ht0 : T 0 = ∅ := Finset.card_eq_zero.mp (by simpa using hcard 0)
  have htmono {i j : ℕ} (h : i ≤ j) : T i ⊆ T j := by
    intro x hx
    obtain ⟨k, hk, hke⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega)), hke⟩
  have htend {i a b} (he : s(a,b) ∈ F i) : a ∈ T i :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨s(a,b), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩⟩
  let A (i : ℕ) : Set V := {x | ∃ t ∈ T i, ∃ p : G.Walk x t, p.length ≤ i}
  have hsub (i : ℕ) {v : V} (hv : v ∈ T i) : v ∈ A i := ⟨v, hv, Walk.nil, by simp⟩
  have hnb (i : ℕ) {x y : V} (hx : x ∈ A i) (hxy : G.Adj x y) : y ∈ A (i+1) := by
    obtain ⟨t, ht, p, hle⟩ := hx
    exact ⟨t, htmono (by omega) ht, p.cons hxy.symm, by simpa using hle⟩
  apply shell_colorable G A _ hnb
  · intro i
    let S := A (i+1) \ A i
    let H := G.deleteEdges (↑(F i) : Set (Sym2 V))
    have heq : G.induce S = H.induce S := by
      ext u v
      change G.Adj u.val v.val ↔ H.Adj u.val v.val
      rw [show H = G.deleteEdges (↑(F i) : Set (Sym2 V)) from rfl, deleteEdges_adj]
      exact ⟨fun h ↦ ⟨h, fun he ↦ u.2.2 (hsub i (htend he))⟩, And.left⟩
    change (G.induce S).IsBipartite
    rw [heq]
    apply covered_bipartite H S (T (i+1)) (i+1) (100*(i+3)^5) _ _ (hp i)
    · intro x hx
      obtain ⟨t, ht, p, hle⟩ := hx.1
      obtain ⟨t', ht', q, hq⟩ := truncate_covered_walk G (F i) (T (i+1)) (fun he ↦ htmono (by omega) (htend he)) p ht
      exact ⟨t', ht', q, hq.trans hle⟩
    · calc
        _ ≤ 2 * ((2*(i+1)+1)*((i+1+1)*(2*(i+1))) + (i+1)) + 1 := by
          gcongr
          exact hcard (i+1)
        _ ≤ _ := by nlinarith only [Nat.zero_le i, Nat.zero_le (i^2), Nat.zero_le (i^3), Nat.zero_le (i^4), Nat.zero_le (i^5)]
  · let tail : Set V := {v | ¬ ∃ i, v ∈ A (i+1)}
    change (G.induce tail).IsBipartite
    apply two_colorable_iff_forall_loop_even.mpr
    intro u p
    let j := p.length
    let phi : (G.induce tail) →g G.deleteEdges (↑(F j) : Set (Sym2 V)) := by
      refine ⟨Subtype.val, fun {a b} hab ↦ deleteEdges_adj.mpr ⟨hab, fun he ↦ ?_⟩⟩
      exact a.2 ⟨j, hsub (j+1) (htmono (by omega) (htend he))⟩
    have hb : (p.map phi).length ≤ 100 * (j+3)^5 := by
      rw [Walk.length_map]
      have := Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) (j+3)
      change j ≤ _; omega
    simpa using hp j (phi u) (p.map phi) hb
  · exact Set.eq_empty_iff_forall_notMem.mpr fun x ⟨t, ht, _⟩ ↦ by simp [ht0] at ht

end Erdos74

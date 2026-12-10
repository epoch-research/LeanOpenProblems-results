import Submission.RouteDefs

/-!
# Finding a star away from an excluded vertex

The possible penultimate vertices of walks of length `n + 1` from a fixed
vertex form a set of size at most `D ^ n`. The excluded center can account
for at most `D` endpoints, regardless of how many walks go through it.
-/

namespace Erdos571.Anchor

universe u

variable {V : Type u}

/-- Cut off the last edge of a positive-length vertex sequence. -/
private theorem lastStep {G : SimpleGraph V} {n : ℕ} {v x : V}
    (hx : Reaches G (n + 1) v x) : ∃ z, Reaches G n v z ∧ G.Adj z x := by
  obtain ⟨p, hp, hstart, hend⟩ := hx
  refine ⟨p (Fin.last n).castSucc, ⟨fun i => p i.castSucc, ?_, hstart, rfl⟩, ?_⟩
  · exact fun i => hp i.castSucc
  · rw [← hend]
    exact hp (Fin.last n)

section Layers

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The endpoints reached after exactly `n` steps from `v`. -/
private def layer (v : V) : ℕ → Finset V
  | 0 => {v}
  | n + 1 => (layer v n).biUnion (fun z => G.neighborFinset z)

private theorem mem_layer_of_reaches {n : ℕ} {v x : V} (hx : Reaches G n v x) :
    x ∈ layer G v n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨p, _, hstart, hend⟩ := hx
    exact Finset.mem_singleton.mpr (hend.symm.trans hstart)
  | succ n ih =>
    obtain ⟨z, hz, hzx⟩ := lastStep hx
    exact Finset.mem_biUnion.mpr ⟨z, ih hz, (G.mem_neighborFinset _ _).mpr hzx⟩

private theorem card_layer_le {D : ℕ} (hdeg : ∀ z, G.degree z ≤ D) (v : V) (n : ℕ) :
    (layer G v n).card ≤ D ^ n := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    calc
      (layer G v (n + 1)).card ≤ (layer G v n).card * D :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => hdeg z)
      _ ≤ D ^ n * D := Nat.mul_le_mul_right _ ih
      _ = D ^ (n + 1) := (pow_succ _ _).symm

end Layers

/-- A large family of reachable endpoints contains `h` neighbors of one center
other than `w`. The threshold `c * (h + 1) + 1` works uniformly for `j ≥ 2`. -/
theorem leftStar (j c h : ℕ) (hj : 2 ≤ j) :
    ∃ D0 : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ) (v w : V) (S : Finset V),
      D0 ≤ D → (∀ z, G.degree z ≤ D) → v ≠ w → D ^ (j - 1) ≤ c * S.card →
      (∀ s ∈ S, Reaches G (j - 1) v s) →
      ∃ (z : V) (A : Finset V), z ≠ w ∧ h ≤ A.card ∧ A ⊆ S ∧ ∀ x ∈ A, G.Adj z x := by
  refine ⟨c * (h + 1) + 1, ?_⟩
  intro V _ G _ D v w S hD hdeg hvw hsize hreach
  classical
  by_cases hj2 : j = 2
  · subst j
    have hdS : D ≤ c * S.card := by simpa using hsize
    have hcard : h ≤ S.card := by
      by_contra! hs
      have := Nat.mul_le_mul_left c (show S.card ≤ h + 1 by omega)
      omega
    refine ⟨v, S, hvw, hcard, fun _ hx => hx, ?_⟩
    intro x hx
    obtain ⟨p, hp, hstart, hend⟩ := hreach x hx
    rw [← hstart, ← hend]
    exact hp 0
  · let n := j - 2
    have hn : 1 ≤ n := by dsimp [n]; omega
    have he : j - 1 = n + 1 := by dsimp [n]; omega
    rw [he] at hsize hreach
    let B := (layer G v n).erase w
    let A (z : V) := S ∩ G.neighborFinset z
    have hB : B.card ≤ D ^ n :=
      (Finset.card_le_card (Finset.erase_subset _ _)).trans (card_layer_le G hdeg v n)
    by_contra bad
    have hA (z : V) (hz : z ∈ B) : (A z).card ≤ h := by
      by_contra! hlarge
      apply bad
      exact ⟨z, A z, Finset.ne_of_mem_erase hz, hlarge.le, Finset.inter_subset_left,
        fun x hx => (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).2⟩
    have cover : S ⊆ G.neighborFinset w ∪ B.biUnion A := by
      intro x hx
      obtain ⟨z, hz, hzx⟩ := lastStep (hreach x hx)
      by_cases hzw : z = w
      · subst z
        exact Finset.mem_union_left _ ((G.mem_neighborFinset _ _).mpr hzx)
      · exact Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
          ⟨z, Finset.mem_erase.mpr ⟨hzw, mem_layer_of_reaches G hz⟩,
            Finset.mem_inter.mpr ⟨hx, (G.mem_neighborFinset _ _).mpr hzx⟩⟩
    have hDpos : 0 < D := by omega
    have hpow : D ≤ D ^ n := by simpa using Nat.pow_le_pow_right hDpos hn
    have upper : S.card ≤ (h + 1) * D ^ n := calc
      S.card ≤ _ := Finset.card_le_card cover
      _ ≤ (G.neighborFinset w).card + (B.biUnion A).card := Finset.card_union_le _ _
      _ ≤ D + B.card * h := Nat.add_le_add (hdeg w) (Finset.card_biUnion_le_card_mul B A h hA)
      _ ≤ D ^ n + D ^ n * h := Nat.add_le_add hpow (Nat.mul_le_mul_right _ hB)
      _ = (h + 1) * D ^ n := by ring
    have strict := Nat.mul_lt_mul_of_pos_right (show c * (h + 1) < D from hD) (pow_pos hDpos n)
    apply strict.not_ge
    calc
      D * D ^ n = D ^ (n + 1) := (pow_succ' _ _).symm
      _ ≤ c * S.card := hsize
      _ ≤ c * ((h + 1) * D ^ n) := Nat.mul_le_mul_left _ upper
      _ = (c * (h + 1)) * D ^ n := (Nat.mul_assoc _ _ _).symm

end Erdos571.Anchor

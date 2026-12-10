import Submission.Core

/-! Two-coloring a ball around finitely many centers from bounded local tests. -/

namespace E74

variable {V : Type*}

/-- Along a walk contained in the colored set, the color changes at each step. -/
private theorem color_walk {G : SimpleGraph V} {S : Set V} (h : V → Bool)
    (hc : ∀ ⦃v w : V⦄, v ∈ S → w ∈ S → G.Adj v w → h v ≠ h w)
    {x y : V} (p : G.Walk x y) (hp : ∀ v ∈ p.support, v ∈ S) :
    (h x ^^ p.length.bodd) = h y := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.length_nil, Nat.bodd_zero, Bool.xor_false]
  | @cons x y z e p ih =>
    have htail : ∀ v ∈ p.support, v ∈ S :=
      fun v hv ↦ hp v (p.support_subset_support_cons e hv)
    have hne : h x ≠ h y := hc (hp x (by simp)) (htail y p.start_mem_support) e
    have flip : ∀ a b k : Bool, a ≠ b → (a ^^ !k) = (b ^^ k) := by decide
    rw [show (p.cons e).length.bodd = !p.length.bodd from Nat.bodd_succ _]
    exact (flip _ _ _ hne).trans (ih htail)

/-- Sample one edge of each realized ordered label pair, including the footprints of
both endpoints. No finiteness assumption on the vertex set `U` is needed. -/
private theorem sample_edges (G : SimpleGraph V) {U : Set V} {L : Type*} [Fintype L]
    (label : U → L) (foot : U → Finset V) (n : ℕ) (hn : ∀ v, (foot v).card ≤ n) :
    ∃ S : Finset V, S.card ≤ Fintype.card L ^ 2 * (2 * n) ∧
      ∀ a b : U, G.Adj a b → ∃ v w : U, label v = label a ∧ label w = label b ∧
        G.Adj v w ∧ foot v ⊆ S ∧ foot w ⊆ S := by
  classical
  let Realized (q : L × L) := ∃ v w : U, label v = q.1 ∧ label w = q.2 ∧ G.Adj v w
  let R := {q : L × L // Realized q}
  have witnesses (q : R) : ∃ v w : U, label v = q.val.1 ∧ label w = q.val.2 ∧ G.Adj v w :=
    q.property
  choose v w hv hw hadj using witnesses
  let piece (q : R) := foot (v q) ∪ foot (w q)
  let S := (Finset.univ : Finset R).biUnion piece
  refine ⟨S, ?_, ?_⟩
  · have hpiece (q : R) : (piece q).card ≤ 2 * n := by
      exact (Finset.card_union_le _ _).trans (by
        simpa only [two_mul] using Nat.add_le_add (hn (v q)) (hn (w q)))
    have hR : Fintype.card R ≤ Fintype.card L ^ 2 := by
      simpa only [Fintype.card_prod, pow_two] using Fintype.card_subtype_le Realized
    calc
      S.card ≤ (Finset.univ : Finset R).card * (2 * n) :=
        Finset.card_biUnion_le_card_mul _ piece _ (fun q _ ↦ hpiece q)
      _ ≤ Fintype.card L ^ 2 * (2 * n) := Nat.mul_le_mul_right _ hR
  · intro a b hab
    let q : R := ⟨(label a, label b), a, b, rfl, rfl, hab⟩
    have hq : piece q ⊆ S := Finset.subset_biUnion_of_mem piece (Finset.mem_univ q)
    exact ⟨v q, w q, hv q, hw q, hadj q, Finset.subset_union_left.trans hq,
      Finset.subset_union_right.trans hq⟩

/-- The bounded local tests suffice to two-color the entire ball. -/
theorem few {V : Type*} (G : SimpleGraph V) (X : Finset V) (m d : ℕ) (hm : X.card ≤ m)
    (hloc : ∀ s : Finset V, s.card ≤ testSize m d → TwoOn G (s : Set V)) :
    TwoOn G (ball G X d) := by
  classical
  have reach (v : ball G X d) : ∃ x : X, ∃ p : G.Walk x v, p.length ≤ d := by
    obtain ⟨x, hx, p, hp⟩ := v.property
    exact ⟨⟨x, hx⟩, p, hp⟩
  choose center walk hlen using reach
  let label (v : ball G X d) : ↥X × Bool := (center v, (walk v).length.bodd)
  let foot (v : ball G X d) := (walk v).support.toFinset
  have hfoot (v : ball G X d) : (foot v).card ≤ d + 1 := by
    calc
      (foot v).card ≤ (walk v).support.length := List.toFinset_card_le _
      _ = (walk v).length + 1 := (walk v).length_support
      _ ≤ d + 1 := Nat.succ_le_succ (hlen v)
  obtain ⟨S, hS, hrep⟩ := sample_edges G label foot (d + 1) hfoot
  have hsmall : S.card ≤ testSize m d := by
    calc
      S.card ≤ (X.card * 2) ^ 2 * (2 * (d + 1)) := by
        simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] using hS
      _ ≤ (m * 2) ^ 2 * (2 * (d + 1)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hm) 2)
      _ = (8 * m ^ 2) * (d + 1) := by ring
      _ ≤ testSize m d := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 8 ≤ 100)
        (Nat.pow_le_pow_left (Nat.le_succ m) 2))
  obtain ⟨h, hc⟩ := hloc S hsmall
  let color (l : ↥X × Bool) := h l.1 ^^ l.2
  have agrees (v : ball G X d) (hv : foot v ⊆ S) : color (label v) = h v :=
    color_walk h hc (walk v) (fun z hz ↦ hv (List.mem_toFinset.mpr hz))
  have endpoint (v : ball G X d) : (v : V) ∈ foot v :=
    List.mem_toFinset.mpr (walk v).end_mem_support
  refine ⟨fun v ↦ if hv : v ∈ ball G X d then color (label ⟨v, hv⟩) else false, ?_⟩
  intro x y hx hy hxy
  simp only [dif_pos hx, dif_pos hy]
  obtain ⟨v, w, hv, hw, hab, hvS, hwS⟩ := hrep ⟨x, hx⟩ ⟨y, hy⟩ hxy
  rw [← hv, ← hw, agrees v hvS, agrees w hwS]
  exact hc (hvS (endpoint v)) (hwS (endpoint w)) hab

end E74

import Submission.Splice

/-! Finite counting and intrinsic metric tools for buffered cut repair. -/

namespace Erdos74Proof.RepairTools
open SimpleGraph
universe u
variable {V : Type u}

/-- Closed balls, with infinite distances excluded. -/
def rootBall (G : SimpleGraph V) (z : V) (r : ℕ) : Set V :=
  {v | G.edist z v ≤ (r : ℕ∞)}

@[simp] theorem mem_rootBall {G : SimpleGraph V} {z v : V} {r : ℕ} :
    v ∈ rootBall G z r ↔ G.edist z v ≤ (r : ℕ∞) := Iff.rfl

@[simp] theorem root_mem_rootBall (G : SimpleGraph V) (z : V) (r : ℕ) :
    z ∈ rootBall G z r := by simp [rootBall]

theorem rootBall_mono (G : SimpleGraph V) (z : V) {r s : ℕ} (h : r ≤ s) :
    rootBall G z r ⊆ rootBall G z s := by
  intro v hv
  change G.edist z v ≤ (s : ℕ∞)
  exact (show G.edist z v ≤ (r : ℕ∞) from hv).trans (by exact_mod_cast h)

theorem edist_add_le {G : SimpleGraph V} {x y z : V} {r s : ℕ}
    (hxy : G.edist x y ≤ (r : ℕ∞)) (hyz : G.edist y z ≤ (s : ℕ∞)) :
    G.edist x z ≤ ((r + s : ℕ) : ℕ∞) := by
  calc G.edist x z ≤ G.edist x y + G.edist y z := G.edist_triangle
       _ ≤ (r : ℕ∞) + (s : ℕ∞) := add_le_add hxy hyz
       _ = ((r + s : ℕ) : ℕ∞) := by simp

theorem rootBall_step {G : SimpleGraph V} {z x y : V} {r : ℕ}
    (hx : x ∈ rootBall G z r) (hxy : G.Adj x y) :
    y ∈ rootBall G z (r + 1) := by
  apply edist_add_le hx
  exact (G.edist_eq_one_iff_adj.mpr hxy).le

theorem near_subset_rootBall {G H : SimpleGraph V} (hHG : H ≤ G)
    {S : Set V} {z : V} {r s : ℕ} (hS : S ⊆ rootBall G z r) :
    near H S s ⊆ rootBall G z (r + s) := by
  rintro v ⟨w, hw, hd⟩
  exact edist_add_le (hS hw) ((SimpleGraph.edist_anti hHG).trans hd)

/-- Restrict a walk whose whole support lies in the chosen vertex set. -/
theorem exists_restrict_walk {G : SimpleGraph V} {S : Set V} {x y : V}
    (p : G.Walk x y) (hp : ∀ v ∈ p.support, v ∈ S) :
    ∃ q : (restrict G S).Walk x y, q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z h p ih =>
    obtain ⟨q, hq⟩ := ih (by intro v hv; exact hp v (by simp [hv]))
    refine ⟨.cons ⟨h, hp x (by simp), hp y (by simp)⟩ q, ?_⟩
    change q.length + 1 = p.length + 1
    rw [hq]

/-- The radius is intrinsic: a short walk and all its prefixes stay in the ball. -/
theorem rootBall_hasRadius (G : SimpleGraph V) (z : V) (r : ℕ) :
    HasRadius G (rootBall G z r) r := by
  classical
  refine ⟨z, root_mem_rootBall G z r, ?_⟩
  intro v hv
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hv)
  have hlen : (p.length : ℕ∞) ≤ r := hp ▸ hv
  have hs : ∀ w ∈ p.support, w ∈ rootBall G z r := by
    intro w hw
    have hle := SimpleGraph.Walk.length_le_of_isSubwalk (p.isSubwalk_takeUntil hw)
    exact (p.takeUntil w hw).edist_le.trans
      ((by exact_mod_cast hle : ((p.takeUntil w hw).length : ℕ∞) ≤ p.length).trans hlen)
  obtain ⟨q, hq⟩ := exists_restrict_walk p hs
  exact q.edist_le.trans (by simpa [hq] using hlen)

theorem hasRadius_mono {G H : SimpleGraph V} {S : Set V} {r s : ℕ}
    (hGH : G ≤ H) (hrs : r ≤ s) (h : HasRadius G S r) : HasRadius H S s := by
  rcases h with ⟨z, hz, hd⟩
  refine ⟨z, hz, fun v hv => ?_⟩
  have hsub : restrict G S ≤ restrict H S := by
    intro x y hxy; exact ⟨hGH hxy.1, hxy.2⟩
  exact (SimpleGraph.edist_anti hsub).trans ((hd v hv).trans (by exact_mod_cast hrs))

theorem boundary_rootBall_subset {G : SimpleGraph V} {z b : V} {q : ℕ}
    (hb : Splice.Boundary G.Adj (· ∈ rootBall G z q) b) :
    b ∈ rootBall G z (q + 1) := by
  rcases hb with ⟨w, hbw, hb | hb⟩
  · exact rootBall_mono G z (by omega) hb.1
  · exact rootBall_step hb.2 hbw.symm

theorem boundary_rootBall_not_inner {G : SimpleGraph V} {z b : V} {q r : ℕ}
    (hr : r + 1 ≤ q) (hb : Splice.Boundary G.Adj (· ∈ rootBall G z q) b) :
    b ∉ rootBall G z r := by
  intro hbr
  rcases hb with ⟨w, hbw, hb | hb⟩
  · exact hb.2 (rootBall_mono G z hr (rootBall_step hbr hbw))
  · exact hb.1 (rootBall_mono G z (by omega) hbr)

theorem boundary_neighbor_not_inner {G : SimpleGraph V} {z b v : V} {q r : ℕ}
    (hr : r + 2 ≤ q) (hb : Splice.Boundary G.Adj (· ∈ rootBall G z q) b)
    (hbv : G.Adj b v) : v ∉ rootBall G z r := by
  intro hv
  exact boundary_rootBall_not_inner (by omega : (r + 1) + 1 ≤ q) hb
    (rootBall_step hv hbv.symm)

theorem defects_ncard_le [Finite V] (G : SimpleGraph V) (c : V → ℕ) :
    (defects G c).ncard ≤ 2 * cutCost G c := by
  classical
  let F := (badEdges_finite G c).toFinset
  have hsub : (defects G c) ⊆ (↑(F.biUnion Sym2.toFinset) : Set V) := by
    rintro v ⟨w, hvw, he⟩
    exact Finset.mem_biUnion.mpr ⟨s(v,w), by simpa [F] using mem_badEdges.mpr ⟨hvw, he⟩,
      by simp⟩
  calc (defects G c).ncard ≤ (↑(F.biUnion Sym2.toFinset) : Set V).ncard :=
         Set.ncard_le_ncard hsub
       _ = (F.biUnion Sym2.toFinset).card := Set.ncard_coe_finset _
       _ ≤ F.card * 2 := Finset.card_biUnion_le_card_mul _ _ _ (by
         intro e he; rw [Sym2.card_toFinset]; split <;> omega)
       _ = 2 * cutCost G c := by
         rw [mul_comm]; congr 1
         exact (Set.ncard_eq_toFinset_card _).symm

/-- Equal optimum costs on nested graphs confine every optimal outer error. -/
theorem plateau_badEdges [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (ht : tau G = tau H) {d : V → ℕ} (hd : IsBit d) (hc : cutCost H d = tau H) :
    badEdges H d ⊆ badEdges G d := by
  have heq : badEdges G d = badEdges H d := by
    apply Set.eq_of_subset_of_ncard_le (badEdges_mono hGH d)
    change cutCost H d ≤ cutCost G d
    rw [hc, ← ht]
    exact tau_le_cutCost G hd
  exact heq.symm.subset

theorem plateau_defects [Finite V] {G : SimpleGraph V} {A B : Set V} (hAB : A ⊆ B)
    (ht : tau (restrict G A) = tau (restrict G B)) {d : V → ℕ}
    (hd : IsBit d) (hc : cutCost (restrict G B) d = tau (restrict G B)) :
    defects (restrict G B) d ⊆ A := by
  rintro v ⟨w, hvw, he⟩
  have h := plateau_badEdges (restrict_mono G hAB) ht hd hc
    (mem_badEdges.mpr ⟨hvw, he⟩)
  exact (mem_badEdges.mp h).1.2.1

theorem exists_plateau (f : ℕ → ℕ) {t : ℕ} (hf : Monotone f) (ht : f t < t) :
    ∃ i < t, f i = f (i + 1) := by
  by_contra! hn
  have hstep : ∀ i < t, f i < f (i + 1) := by
    intro i hi
    exact lt_of_le_of_ne (hf (by omega)) (hn i hi)
  have lower : ∀ k, k ≤ t → k ≤ f k := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := hstep k (by omega)
      omega
  have := lower t le_rfl
  omega

/-- Among more scales than ordered defect pairs, one annulus contains no pair distance. -/
theorem exists_distance_gap [Finite V] (G : SimpleGraph V) (S : Set V) (L N : ℕ)
    (hcard : S.ncard ^ 2 ≤ N) :
    ∃ D : ℕ, L ≤ D ∧ D ≤ L * 8 ^ N ∧
      ∀ x ∈ S, ∀ y ∈ S, G.edist x y ≤ ((8 * D : ℕ) : ℕ∞) →
        G.edist x y ≤ (D : ℕ∞) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  have scale_mono : Monotone (fun i : ℕ => L * 8 ^ i) := by
    intro i j hij
    exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) hij)
  have hlow : ∀ i, L ≤ L * 8 ^ i := by
    intro i
    simpa using scale_mono (Nat.zero_le i)
  by_contra! hn
  have bad : ∀ i : Fin (N + 1), ∃ p : S × S,
      G.edist p.1 p.2 ≤ ((8 * (L * 8 ^ i.val) : ℕ) : ℕ∞) ∧
      (L * 8 ^ i.val : ℕ) < G.edist p.1 p.2 := by
    intro i
    obtain ⟨x, hx, y, hy, hle, hlt⟩ := hn (L * 8 ^ i.val) (hlow i.val)
      (scale_mono (by omega))
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩), hle, hlt⟩
  choose p hp using bad
  have hinj : Function.Injective p := by
    have imp : ∀ i j : Fin (N + 1), i.val < j.val → p i ≠ p j := by
      intro i j hij he
      have hscale : 8 * (L * 8 ^ i.val) ≤ L * 8 ^ j.val := by
        calc 8 * (L * 8 ^ i.val) = L * 8 ^ (i.val + 1) := by ring
             _ ≤ L * 8 ^ j.val := scale_mono (by omega)
      have hi := (hp i).1
      have hj := (hp j).2
      rw [he] at hi
      have hsc : ((8 * (L * 8 ^ i.val) : ℕ) : ℕ∞) ≤ (L * 8 ^ j.val : ℕ) := by
        exact_mod_cast hscale
      exact (not_lt_of_ge (hi.trans hsc)) hj
    intro i j he
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact imp i j hlt he
    · exact imp j i hgt he.symm
  have hc := Fintype.card_le_of_injective p hinj
  simp only [Fintype.card_fin, Fintype.card_prod, Set.fintypeCard_eq_ncard] at hc
  nlinarith

/-- Maximal separated roots cover every defect; the distance gap strengthens their separation. -/
theorem separated_roots [Finite V] (G : SimpleGraph V) (S : Set V) (D : ℕ)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, G.edist x y ≤ ((8 * D : ℕ) : ℕ∞) →
      G.edist x y ≤ (D : ℕ∞)) :
    ∃ R : Set V, R ⊆ S ∧
      (∀ x ∈ S, ∃ z ∈ R, x ∈ rootBall G z D) ∧
      (∀ z ∈ R, ∀ w ∈ R, z ≠ w → ¬ G.edist z w ≤ ((8 * D : ℕ) : ℕ∞)) := by
  classical
  let Q : Set (Set V) := {R | R ⊆ S ∧ R.Pairwise
    (fun x y => ¬ G.edist x y ≤ (D : ℕ∞))}
  have hnon : Q.Nonempty := ⟨∅, by simp [Q, Set.Pairwise]⟩
  obtain ⟨R, hR, hmax⟩ := (Set.toFinite Q).exists_maximal hnon
  refine ⟨R, hR.1, ?_, ?_⟩
  · intro x hx
    by_contra! hn
    have hnew : insert x R ∈ Q := by
      refine ⟨Set.insert_subset hx hR.1, ?_⟩
      intro a ha b hb hab
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact (hab rfl).elim
        · simpa [SimpleGraph.edist_comm] using hn b hb
      · rcases hb with rfl | hb
        · exact hn a ha
        · exact hR.2 ha hb hab
    have hxR : x ∈ R := hmax hnew (Set.subset_insert x R) (Set.mem_insert x R)
    exact hn x hxR (root_mem_rootBall G x D)
  · intro z hz w hw hne hle
    exact hR.2 hz hw hne (hgap z (hR.1 hz) w (hR.1 hw) hle)

/-- Intersecting or adjacent balls have nearby centers. -/
theorem interacting_rootBalls {G : SimpleGraph V} {z w x y : V} {r s : ℕ}
    (hx : x ∈ rootBall G z r) (hy : y ∈ rootBall G w s)
    (hxy : x = y ∨ G.Adj x y) :
    G.edist z w ≤ ((r + 1 + s : ℕ) : ℕ∞) := by
  have hzy : y ∈ rootBall G z (r + 1) := by
    rcases hxy with rfl | hxy
    · exact rootBall_mono G z (by omega) hx
    · exact rootBall_step hx hxy
  apply edist_add_le hzy
  rw [SimpleGraph.edist_comm]
  exact hy

/-- Patches supported on noninteracting regions can reuse the same third color. -/
theorem assemble_patches {I : Type*} (G : SimpleGraph V) (R : Set I)
    (P U : I → Set V) (c : V → ℕ) (gamma : I → V → ℕ)
    (hc : IsBit c)
    (hU : ∀ i ∈ R, U i ⊆ P i)
    (hregions : ∀ i ∈ R, ∀ j ∈ R, ∀ x ∈ P i, ∀ y ∈ P j,
      x = y ∨ G.Adj x y → i = j)
    (hbound : ∀ i ∈ R, ∀ v, gamma i v ≤ 2)
    (hbad : ∀ i ∈ R, ∀ {x y}, G.Adj x y → gamma i x = gamma i y →
      x ∉ U i ∧ y ∉ U i ∧ c x = c y)
    (hsupport : ∀ i ∈ R, ∀ v, v ∉ P i → gamma i v = c v)
    (hcover : ∀ {x y}, G.Adj x y → c x = c y → ∃ i ∈ R, x ∈ U i) :
    ∃ phi : V → ℕ, (∀ v, phi v ≤ 2) ∧
      (∀ {x y}, G.Adj x y → phi x ≠ phi y) ∧
      (∀ v, (∀ i ∈ R, v ∉ P i) → phi v = c v) := by
  classical
  let phi : V → ℕ := fun v => if h : ∃ i ∈ R, v ∈ P i
    then gamma h.choose v else c v
  have on_patch : ∀ i ∈ R, ∀ v ∈ P i, phi v = gamma i v := by
    intro i hi v hv
    dsimp only [phi]
    split_ifs with h
    · have he : h.choose = i := hregions h.choose h.choose_spec.1 i hi
        v h.choose_spec.2 v hv (Or.inl rfl)
      rw [he]
    · exact (h ⟨i,hi,hv⟩).elim
  have off_patch : ∀ v, (∀ i ∈ R, v ∉ P i) → phi v = c v := by
    intro v hv
    have hn : ¬ ∃ i ∈ R, v ∈ P i := by simpa using hv
    simp only [phi, dif_neg hn]
  have edge_patch : ∀ i ∈ R, ∀ {x y}, x ∈ P i → G.Adj x y →
      phi x = gamma i x ∧ phi y = gamma i y := by
    intro i hi x y hx hxy
    refine ⟨on_patch i hi x hx, ?_⟩
    by_cases hy : y ∈ P i
    · exact on_patch i hi y hy
    · have hall : ∀ j ∈ R, y ∉ P j := by
        intro j hj hyj
        have he := hregions i hi j hj x hx y hyj (Or.inr hxy)
        exact hy (he ▸ hyj)
      rw [off_patch y hall, hsupport i hi y hy]
  refine ⟨phi, ?_, ?_, off_patch⟩
  · intro v
    dsimp only [phi]
    split_ifs with h
    · exact hbound h.choose h.choose_spec.1 v
    · exact (hc v).trans (by decide)
  · intro x y hxy he
    have hold : c x = c y := by
      by_cases hx : ∃ i ∈ R, x ∈ P i
      · obtain ⟨i,hi,hxi⟩ := hx
        obtain ⟨ex,ey⟩ := edge_patch i hi hxi hxy
        exact (hbad i hi hxy (ex.symm.trans (he.trans ey))).2.2
      · by_cases hy : ∃ i ∈ R, y ∈ P i
        · obtain ⟨i,hi,hyi⟩ := hy
          obtain ⟨ey,ex⟩ := edge_patch i hi hyi hxy.symm
          exact (hbad i hi hxy (ex.symm.trans (he.trans ey))).2.2
        · rw [off_patch x (by simpa using hx), off_patch y (by simpa using hy)] at he
          exact he
    obtain ⟨i,hi,hxi⟩ := hcover hxy hold
    obtain ⟨ex,ey⟩ := edge_patch i hi (hU i hi hxi) hxy
    exact (hbad i hi hxy (ex.symm.trans (he.trans ey))).1 hxi

end Erdos74Proof.RepairTools

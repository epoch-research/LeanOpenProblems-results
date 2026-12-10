import FormalConjecturesUtil

/-! # A local version of Pósa's rotations lemma

The set of possible endpoints of a longest path has small neighborhood. We retain the
additional property that these vertices belong to the same cycle (unless the set is tiny).
-/

open SimpleGraph
namespace Erdos184
namespace Posa

variable {V : Type*} {G : SimpleGraph V}

/-- An indexed simple path; only the values on `0, ..., n` are relevant. -/
private structure IP (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) : Prop where
  inj : ∀ ⦃a b⦄, a ≤ n → b ≤ n → p a = p b → a = b
  adj : ∀ j < n, G.Adj (p j) (p (j + 1))

private lemma IP.bound [Fintype V] {n p} (h : IP G n p) : n + 1 ≤ Fintype.card V := by
  classical
  let f : Fin (n+1) → V := fun i ↦ p i
  have hf : Function.Injective f := fun a b hab ↦ Fin.ext <| h.inj (by omega) (by omega) hab
  simpa using Fintype.card_le_of_injective f hf

private lemma exists_longest [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ n p, IP G n p ∧ ∀ m q, IP G m q → m ≤ n := by
  classical
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter (fun j ↦ ∃ q, IP G j q)
  have hS : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    refine ⟨fun _ ↦ Classical.choice ‹Nonempty V›, ⟨?_, ?_⟩⟩ <;> intros <;> omega
  obtain ⟨n, hn, H⟩ := S.exists_max_image id hS
  obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hn).2
  refine ⟨n, p, hp, fun m q hq ↦ H m ?_⟩
  have := hq.bound
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), q, hq⟩

/-- The suffix-reversing permutation used in a path rotation at index `i`. -/
private def rho (n i j : ℕ) := if j ≤ i then j else n + i + 1 - j

private lemma rho_le {n i j : ℕ} (hj : j ≤ n) : rho n i j ≤ n := by
  simp only [rho]; split <;> omega

private lemma rho_twice {n i j : ℕ} (hj : j ≤ n) : rho n i (rho n i j) = j := by
  unfold rho
  split_ifs <;> omega

private lemma IP.rotate {n i p} (h : IP G n p) (_hi : i < n) (he : G.Adj (p i) (p n)) :
    IP G n (p ∘ rho n i) := by
  refine ⟨?_, ?_⟩
  · intro a b ha hb h'
    have heq := h.inj (rho_le ha) (rho_le hb) h'
    simpa only [rho_twice ha, rho_twice hb] using congrArg (rho n i) heq
  · intro j hj
    simp only [Function.comp_apply, rho]
    split_ifs with h1 h2 h2
    · exact h.adj j hj
    · have hji : j = i := by omega
      subst j
      simpa using he
    · omega
    · have ht : n + i + 1 - (j+1) < n := by omega
      convert (h.adj _ ht).symm using 2; omega

/-- Reachability by any finite sequence of rotations, preserving the first vertex. -/
private inductive Reach (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) : (ℕ → V) → Prop where
  | start : Reach G n p p
  | rot {q} : Reach G n p q → (i : ℕ) → i < n → G.Adj (q i) (q n) →
      Reach G n p (q ∘ rho n i)

private lemma Reach.ip {n p q} (h : Reach G n p q) (hp : IP G n p) : IP G n q := by
  induction h with
  | start => exact hp
  | rot h i hi he ih => exact ih.rotate hi he

private lemma Reach.both {n p q} (h : Reach G n p q) (v : V) :
    (∃ j ≤ n, q j = v) ↔ (∃ j ≤ n, p j = v) := by
  induction h with
  | start => rfl
  | rot h i hi _ ih =>
    rw [← ih]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨_, rho_le hj, rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨rho n i j, rho_le hj, by simp only [Function.comp_apply, rho_twice hj]⟩

private lemma Reach.zero {n p q} (h : Reach G n p q) : q 0 = p 0 := by
  induction h with
  | start => rfl
  | rot _ _ _ _ ih => simpa only [Function.comp_apply, rho, zero_le, if_true] using ih

private lemma IP.extend_or {n p} (h : IP G n p) (hmax : ∀ m q, IP G m q → m ≤ n)
    {v : V} (he : G.Adj (p n) v) : ∃ i ≤ n, p i = v := by
  classical
  by_contra! hnot
  let q := fun k : ℕ ↦ if k ≤ n then p k else v
  suffices h' : IP G (n+1) q by have := hmax _ _ h'; omega
  refine ⟨?_, ?_⟩
  · intro a b ha hb heq
    dsimp only [q] at heq
    split_ifs at heq with h1 h2 h2
    · exact h.inj h1 h2 heq
    · exact (hnot a h1 heq).elim
    · exact (hnot b h2 heq.symm).elim
    · omega
  · intro k hk
    by_cases hkn : k < n
    · simpa [q, show k ≤ n by omega, show k+1 ≤ n by omega] using h.adj k hkn
    · have hkn : k = n := by omega
      simpa [q, hkn] using he

/-- The endpoint set of the fixed rotation class of the initial path. -/
private noncomputable def ends [Fintype V] (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) : Finset V :=
  open scoped Classical in Finset.univ.filter (fun v ↦ ∃ q, Reach G n p q ∧ q n = v)

private lemma mem_ends [Fintype V] {n p} {v : V} :
    v ∈ ends G n p ↔ ∃ q, Reach G n p q ∧ q n = v := by classical simp [ends]

private lemma Reach.ends [Fintype V] {n p q} (h : Reach G n p q) : q n ∈ Posa.ends G n p :=
  mem_ends.mpr ⟨_,h,rfl⟩

/-- Every neighbor on a rotated path of an endpoint lies in the initial neighborhood bound `N`. -/
private lemma neighbor_invariant [Fintype V] {n p} {N : Finset V}
    {R : Finset V} (hR : R = ends G n p) (hRN : R ⊆ N)
    (h0 : ∀ j < n, (p j ∈ R → p (j+1) ∈ N) ∧ (p (j+1) ∈ R → p j ∈ N))
    {q} (h : Reach G n p q) :
    ∀ j < n, (q j ∈ R → q (j+1) ∈ N) ∧ (q (j+1) ∈ R → q j ∈ N) := by
  induction h with
  | start => exact h0
  | rot h i hi he ih =>
    rename_i q
    intro j hj
    dsimp only [Function.comp_apply, rho]
    split_ifs with h1 h2 h2
    · exact ih j hj
    · have hji : j = i := by omega
      subst j
      have h' : Reach G n p (q ∘ rho n i) := h.rot i hi he
      have h1' : q (i+1) ∈ R := by
        rw [hR]
        simpa [rho, show ¬ n ≤ i by omega, Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h'.ends
      have h2' : q n ∈ R := hR ▸ h.ends
      have hiN : q i ∈ N := (ih i hi).2 h1'
      simpa using And.intro (fun (_ : q i ∈ R) ↦ hRN h2') (fun (_ : q n ∈ R) ↦ hiN)
    · omega
    · have ht : n + i + 1 - (j+1) < n := by omega
      have heq : n + i + 1 - j = (n + i + 1 - (j+1)) + 1 := by omega
      rw [heq]
      exact (ih _ ht).symm

private lemma neighborhood_bound [Fintype V] {n p} (hp : IP G n p)
    (hmax : ∀ m q, IP G m q → m ≤ n) :
    ∃ N : Finset V, ends G n p ⊆ N ∧ N.card ≤ 3 * (ends G n p).card ∧
      ∀ v ∈ ends G n p, ∀ u, G.Adj v u → u ∈ N := by
  classical
  let R := ends G n p
  let I := (Finset.range (n+1)).filter (fun j ↦ p j ∈ R)
  let A := I.image (fun j ↦ p (j-1))
  let B := I.image (fun j ↦ p (j+1))
  let N := R ∪ A ∪ B
  have hI : ∀ {j}, j ∈ I ↔ j ≤ n ∧ p j ∈ R := by intros; simp [I]
  have hIc : I.card ≤ R.card := Finset.card_le_card_of_injOn p
    (fun _ hj ↦ (hI.mp hj).2) (fun _ ha _ hb heq ↦ hp.inj (hI.mp ha).1 (hI.mp hb).1 heq)
  have hRN : R ⊆ N := by exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have h0 : ∀ j < n, (p j ∈ R → p (j+1) ∈ N) ∧ (p (j+1) ∈ R → p j ∈ N) := by
    intro j hj
    constructor
    · intro hR
      exact Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨j, hI.mpr ⟨by omega,hR⟩, rfl⟩
    · intro hR
      exact Finset.mem_union_left _ <| Finset.mem_union_right _ <|
        Finset.mem_image.mpr ⟨j+1, hI.mpr ⟨by omega,hR⟩, by simp⟩
  refine ⟨N, hRN, ?_, ?_⟩
  · have hc1 := Finset.card_union_le (R ∪ A) B
    have hc2 := Finset.card_union_le R A
    have hA : A.card ≤ I.card := Finset.card_image_le
    have hB : B.card ≤ I.card := Finset.card_image_le
    change N.card ≤ 3*R.card
    dsimp only [N]; omega
  · intro v hv u hadj
    obtain ⟨q, hq, rfl⟩ := mem_ends.mp hv
    obtain ⟨j, hj, rfl⟩ := (hq.ip hp).extend_or hmax hadj
    have hjn : j < n := lt_of_le_of_ne hj (by rintro rfl; exact G.irrefl hadj)
    have hr : Reach G n p (q ∘ rho n j) := hq.rot _ hjn hadj.symm
    have hn : rho n j n = j+1 := by simp only [rho, show ¬n ≤ j by omega, if_false]; omega
    have hend : q (j+1) ∈ R := by simpa only [Function.comp_apply, hn] using hr.ends
    exact (neighbor_invariant rfl hRN h0 hq j hjn).2 hend

private lemma good_suffix_cycle {n k : ℕ} {p : ℕ → V} (hp : IP G n p)
    (hk : k+2 ≤ n) (he : G.Adj (p n) (p k)) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ j, k ≤ j → j ≤ n → p j ∈ c.support := by
  let f : Fin (n+1-k) → V := fun i ↦ p (k+i)
  let l := List.ofFn f
  have hne : l ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    simp only [l,List.length_ofFn,List.length_nil] at this; omega
  have hl : l.IsChain G.Adj := by
    refine List.isChain_iff_getElem.mpr ?_
    intro j hj
    have hj' : j+1 < n+1-k := by simpa only [l,List.length_ofFn] using hj
    simpa only [l, List.getElem_ofFn, f, Nat.add_assoc] using hp.adj (k+j) (by omega)
  have hnod : l.Nodup := by
    apply List.nodup_ofFn.mpr; intro j j' h
    have heq : k + j.val = k + j'.val := hp.inj (by omega) (by omega) h
    exact Fin.ext (by omega)
  have hhead : l.head hne = p k := by simp [l, List.head_ofFn, f]
  have hlast : l.getLast hne = p n := by simp only [l,List.getLast_ofFn, f]; congr 1; omega
  let path := Walk.ofSupport l hne hl
  have hsupp : path.support = l := Walk.support_ofSupport ..
  have hpath : path.IsPath := Walk.IsPath.mk' (by rwa [hsupp])
  have hlen : 2 ≤ path.length := by
    simp only [path, Walk.length_ofSupport, l, List.length_ofFn]; omega
  have adj : G.Adj (l.getLast hne) (l.head hne) := by rw [hhead, hlast]; exact he
  refine ⟨_, path.cons adj, (path.cons_isCycle_iff adj).mpr ⟨hpath, ?_⟩, ?_⟩
  · intro hbad
    have hb := hpath.length_eq_one_of_mem_edges (by simpa only [Sym2.eq_swap] using hbad)
    omega
  · intro j hj hj'
    apply List.mem_cons_of_mem
    rw [hsupp]; apply List.mem_ofFn.mpr
    refine ⟨⟨j-k, by omega⟩, ?_⟩; dsimp [f]; congr 1; omega

private lemma cycle_for_ends [Fintype V] {n p} (hp : IP G n p) :
    (ends G n p).card ≤ 2 ∨
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ v ∈ ends G n p, v ∈ c.support := by
  classical
  let R := ends G n p
  by_cases hsmall : R.card ≤ 2
  · exact Or.inl hsmall
  right
  have hRpos : 0 < n := by
    by_contra! hn
    have hn0 : n = 0 := by omega
    have hs : R ⊆ {p 0} := by
      intro v hv
      obtain ⟨q,hq,rfl⟩ := mem_ends.mp hv
      simpa [hn0] using hq.zero
    have := Finset.card_le_card hs
    simp at this; omega
  let pred := fun k : ℕ ↦ k ≤ n ∧ ∃ q, Reach G n p q ∧ G.Adj (p k) (q n)
  have hpred : ∃ k, pred k := by
    refine ⟨n-1, by omega, p, Reach.start, ?_⟩
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hp.adj (n-1) (by omega)
  let k := Nat.find hpred
  have hk : pred k := Nat.find_spec hpred
  have hkmin : ∀ j, pred j → k ≤ j := fun _ h ↦ Nat.find_min' hpred h
  have hfix {q} (hq : Reach G n p q) : ∀ j ≤ k, q j = p j := by
    induction hq with
    | start => simp
    | rot h i hi he ih =>
      have hik : k ≤ i := by
        by_contra! hi'
        exact (not_le.mpr hi') (hkmin i ⟨by omega, _, h, (ih i (by omega)) ▸ he⟩)
      intro j hj
      simpa [rho, show j ≤ i by omega] using ih j hj
  obtain ⟨hkn,q,hq,he⟩ := hk
  have hloc : ∀ v ∈ R, ∃ j ∈ Finset.Icc k n, q j = v := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := mem_ends.mp hv
    obtain ⟨j,hj,hval⟩ := (hq.both _).mpr ((hs.both _).mp ⟨n,le_rfl,rfl⟩)
    refine ⟨j, Finset.mem_Icc.mpr ⟨?_,hj⟩, hval⟩
    by_contra! hjk
    have hpjs : p j = s n := (hfix hq j hjk.le).symm.trans hval
    cases j with
    | zero =>
      have hn0 := (hs.ip hp).inj (a:=0) (b:=n) (by omega) le_rfl (hs.zero.trans hpjs)
      omega
    | succ j =>
      have hk' := hkmin j ⟨by omega, _, hs, hpjs ▸ hp.adj j (by omega)⟩
      omega
  have hc : R.card ≤ n+1-k := by
    have sub : R ⊆ (Finset.Icc k n).image q := fun v hv ↦ Finset.mem_image.mpr (hloc v hv)
    have := (Finset.card_le_card sub).trans Finset.card_image_le
    simpa only [Nat.card_Icc] using this
  obtain ⟨u,c,hc',hmem⟩ := good_suffix_cycle (hq.ip hp) (k:=k) (by omega) ((hfix hq k le_rfl) ▸ he.symm)
  refine ⟨u,c,hc', fun v hv ↦ ?_⟩
  obtain ⟨j,hj,rfl⟩ := hloc v hv
  exact hmem j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

end Posa

/-- A nonempty set of vertices has neighborhood at most thrice as large (including itself)
and lies on a common cycle, unless the set obtained is tiny. -/
theorem posa_local {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ R N : Finset V, R.Nonempty ∧ R ⊆ N ∧ N.card ≤ 3 * R.card ∧
      (∀ v ∈ R, ∀ u, G.Adj v u → u ∈ N) ∧
      (R.card ≤ 2 ∨ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ v ∈ R, v ∈ c.support) := by
  classical
  obtain ⟨n,p,hp,hmax⟩ := Posa.exists_longest G
  obtain ⟨N,hRN,hN,hsub⟩ := Posa.neighborhood_bound hp hmax
  exact ⟨_,N,⟨_, (Posa.Reach.start (G:=G) (n:=n) (p:=p)).ends⟩, hRN,hN,hsub,Posa.cycle_for_ends hp⟩

end Erdos184

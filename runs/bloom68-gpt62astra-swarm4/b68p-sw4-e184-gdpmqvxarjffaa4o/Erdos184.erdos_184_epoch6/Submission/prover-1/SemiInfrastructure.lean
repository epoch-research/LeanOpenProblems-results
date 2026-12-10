import FormalConjecturesUtil

/-! Deterministic selection of small reservoirs and robust vertex blocks. -/

namespace Erdos184.Semi

private lemma avoid_power_bound {n q : ℕ} (hq : q ≤ n) (t : ℕ) :
    (n - q)^t * (n + t * q) ≤ n^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      (n - q) ^ (t + 1) * (n + (t + 1) * q)
          = (n - q) ^ t * (n + t*q) * (n-q) + (n-q)^(t+1) * q := by ring
      _ ≤ n^(t+1) * (n-q) + n^(t+1) * q :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
      _ = n^(t+1+1) := by rw [← Nat.mul_add, Nat.sub_add_cancel hq, pow_succ _ (t+1)]

private lemma avoid_power_strict {m n q t k : ℕ} (hq : q ≤ n) (hn : 0 < n)
    (h : m * n^k < (n + t*q)^k) : m * (n-q)^(t*k) < n^(t*k) := by
  have hnk : 0 < n^k := pow_pos hn _
  have hntk : 0 < n^(t*k) := pow_pos hn _
  by_contra! hh
  have h1 := Nat.pow_le_pow_left (avoid_power_bound hq t) k
  rw [mul_pow, ← pow_mul, pow_add, mul_pow, ← pow_mul] at h1
  simp only [pow_one] at h1
  have h2 : (m * (n-q)^(t*k)) * (n+t*q)^k ≤ m * (n^(t*k)*n^k) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
  have h3 := Nat.mul_le_mul_right ((n + t*q)^k) hh
  exact (not_lt_of_ge <| h3.trans h2) (by
    calc m * (n ^ (t*k) * n^k) = n^(t*k) * (m * n^k) := by ring
         _ < n^(t*k) * (n + t*q)^k := Nat.mul_lt_mul_of_pos_left h hntk)

open Finset

/-- Some at most `t*k` members of `s` hit every one of the candidate sets. -/
theorem exists_hit_set {V I : Type*} [DecidableEq V] [DecidableEq I]
    (s : Finset V) (r : Finset I) (A : I → Finset V) (q t k : ℕ)
    (hs : 0 < s.card) (hq : q ≤ s.card)
    (hsize : ∀ i ∈ r, q ≤ (s ∩ A i).card)
    (hbound : r.card * s.card ^ k < (s.card + t*q)^k) :
    ∃ T ⊆ s, T.card ≤ t*k ∧ ∀ i ∈ r, (T ∩ A i).Nonempty := by
  classical
  let X := Fin (t*k) → s
  let bad : I → Finset X := fun i => Finset.univ.filter (fun f => ∀ j, (f j).val ∉ A i)
  have hb i (hi : i ∈ r) : (bad i).card ≤ (s.card - q) ^ (t*k) := by
    let g : (bad i) → (Fin (t*k) → ↥(s \ A i)) := fun f j =>
      ⟨(f.val j).val, mem_sdiff.mpr ⟨(f.val j).prop, (mem_filter.mp f.prop).2 j⟩⟩
    have hg : Function.Injective g := by
      intro f f' e
      apply Subtype.ext
      funext j
      exact Subtype.ext (congrArg (fun z : ↥(s \ A i) => z.val) (congrFun e j))
    have h := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at h
    apply h.trans (Nat.pow_le_pow_left ?_ _)
    have hi' := hsize i hi
    have hcard : (s \ A i).card + (s ∩ A i).card = s.card := by
      simpa using Finset.card_sdiff_add_card_inter s (A i)
    omega
  have hsmall : (r.biUnion bad).card < Fintype.card X := calc
    _ ≤ ∑ i ∈ r, (bad i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ r, (s.card-q)^(t*k) := Finset.sum_le_sum hb
    _ = r.card * (s.card-q)^(t*k) := by simp
    _ < s.card^(t*k) := avoid_power_strict hq hs hbound
    _ = _ := by simp [X]
  obtain ⟨f,hf,hf'⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := (Finset.univ : Finset X))
    (by simpa using hsmall)
  refine ⟨Finset.univ.image (fun j => (f j).1), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact (f j).2
  · exact Finset.card_image_le.trans (by simp)
  · intro i hi
    by_contra hh
    apply hf'
    apply mem_biUnion.mpr ⟨i, hi, ?_⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j hj
    apply hh
    exact ⟨(f j).1, mem_inter.mpr ⟨mem_image.mpr ⟨j, mem_univ _, rfl⟩,hj⟩⟩

/-- Multicover version: a single small reservoir meets each list in many vertices. -/
theorem exists_reservoir {V I : Type*} [DecidableEq V] [DecidableEq I]
    (s : Finset V) (r : Finset I) (A : I → Finset V) (q t k h : ℕ)
    (hs : 0 < s.card) (hq : q ≤ s.card)
    (hsize : ∀ i ∈ r, q + h ≤ (s ∩ A i).card)
    (hbound : r.card * s.card ^ k < (s.card + t*q)^k) :
    ∃ T ⊆ s, T.card ≤ h * (t*k) ∧ ∀ i ∈ r, h ≤ (T ∩ A i).card := by
  classical
  induction h with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ h ih =>
    obtain ⟨T, hT, hcT, hIT⟩ := ih (fun i hi => (Nat.le_succ _).trans (hsize i hi))
    let r' := r.filter (fun i => (T ∩ A i).card ≤ h)
    have hsize' : ∀ i ∈ r', q ≤ (s ∩ (A i \ T)).card := by
      intro i hi
      obtain ⟨hi, hc⟩ := mem_filter.mp hi
      have hHi := hsize i hi
      have hid : (s ∩ A i) ∩ T = T ∩ A i := by
        ext v; simp only [mem_inter]; exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hT h.1,h.2⟩,h.1⟩⟩
      have hsdd : s ∩ (A i \ T) = (s ∩ A i) \ T := by ext; simp [and_assoc]
      have hcard := Finset.card_sdiff_add_card_inter (s ∩ A i) T
      rw [hid, ← hsdd] at hcard
      omega
    have hbnd := lt_of_le_of_lt (Nat.mul_le_mul_right (s.card^k) (show r'.card ≤ r.card from Finset.card_filter_le _ _)) hbound
    obtain ⟨U,hU,hcU,hIU⟩ := exists_hit_set s r' (fun i => A i \ T) q t k hs hq hsize' hbnd
    refine ⟨T ∪ U, Finset.union_subset hT hU, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact (Finset.card_union_le T U).trans (Nat.add_le_add hcT hcU)
    · intro i hi
      have hsub : T ∩ A i ⊆ (T ∪ U) ∩ A i := Finset.inter_subset_inter (Finset.subset_union_left) (Subset.rfl)
      by_cases hh : (T ∩ A i).card ≤ h
      · obtain ⟨v,hv⟩ := hIU i (mem_filter.mpr ⟨hi,hh⟩)
        simp only [mem_inter, mem_sdiff] at hv
        apply (Nat.succ_le_succ (hIT i hi)).trans
        apply Nat.succ_le_of_lt (Finset.card_lt_card ?_)
        apply (Finset.ssubset_iff_of_subset hsub).mpr
        · exact ⟨v, mem_inter.mpr ⟨mem_union_right _ hv.1,hv.2.1⟩, fun hh' => hv.2.2 (mem_inter.mp hh').1⟩
      · exact (Nat.succ_le_of_lt (Nat.lt_of_not_ge hh)).trans (Finset.card_le_card hsub)


/-- Neighborhoods that individually reach `d` vertices but pairwise intersect in at most `q`
vertices force the packing inequality displayed below. -/
lemma card_packing {V I : Type*} [DecidableEq V] [DecidableEq I]
    (r : Finset I) (A : I → Finset V) {d q : ℕ}
    (hsize : ∀ i ∈ r, d ≤ (A i).card)
    (hsep : ∀ i ∈ r, ∀ j ∈ r, i ≠ j → (A i ∩ A j).card ≤ q) :
    r.card * d ≤ (r.biUnion A).card + r.card^2*q := by
  classical
  induction r using Finset.induction_on with
  | empty => simp
  | @insert a r ha ih =>
    have had := hsize a (mem_insert_self _ _)
    have hr := ih (fun i hi => hsize i (mem_insert_of_mem hi))
      (fun i hi j hj => hsep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have hint : (A a ∩ r.biUnion A).card ≤ r.card*q := by
      rw [Finset.inter_biUnion]
      exact card_biUnion_le_card_mul _ _ _ (fun j hj => hsep a (mem_insert_self _ _)
        j (mem_insert_of_mem hj) (by rintro rfl; contradiction))
    have hcard := Finset.card_union_add_card_inter (A a) (r.biUnion A)
    rw [card_insert_of_notMem ha, Finset.biUnion_insert]
    nlinarith

lemma card_packing_lt {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    (r : Finset I) (A : I → Finset V) {k d q : ℕ}
    (hsize : ∀ i ∈ r, d ≤ (A i).card)
    (hsep : ∀ i ∈ r, ∀ j ∈ r, i ≠ j → (A i ∩ A j).card ≤ q)
    (hpar : Fintype.card V + k^2*q < k*d) :
    r.card < k := by
  by_contra! h
  obtain ⟨r', hr', hrc⟩ := Finset.exists_subset_card_eq h
  have hh := card_packing r' A (fun i hi => hsize i (hr' hi))
    (fun i hi j hj => hsep i (hr' hi) j (hr' hj))
  rw [hrc] at hh
  have := Finset.card_le_univ (r'.biUnion A)
  omega


open SimpleGraph

/-- Two pieces have disjoint vertex sets and no edges of `G` between them. -/
structure Separated {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X Y : Finset V) : Prop where
  disj : Disjoint X Y
  noEdge : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y

lemma Separated.symm {V : Type*} [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}
    (h : Separated G X Y) : Separated G Y X :=
  ⟨h.disj.symm, fun y hy x hx he => h.noEdge _ hx _ hy he.symm⟩

lemma Separated.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} {X Y X' Y' : Finset V}
    (h : Separated G X Y) (hx : X' ⊆ X) (hy : Y' ⊆ Y) : Separated G X' Y' :=
  ⟨h.disj.mono hx hy, fun _ hi _ hj => h.noEdge _ (hx hi) _ (hy hj)⟩

/-- No cut of at most `k` vertices can split `s` into two surviving nonempty pieces. -/
def Robust {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  ∀ (p q : Finset V), p ⊆ s → q ⊆ s → p.Nonempty → q.Nonempty → Separated G p q →
    k < (s \ (p ∪ q)).card

/-- Deleting at most `k(b-1)` vertices produces `b` pairwise separated unsplittable blocks. -/
lemma robust_partition {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (s : Finset V) (hs : s.Nonempty) : ∃ B : Finset (Finset V), B.Nonempty ∧
    (∀ b ∈ B, b ⊆ s ∧ b.Nonempty ∧ Robust G b k) ∧
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Separated G a b) ∧
    (s \ B.biUnion id).card ≤ (B.card - 1)*k := by
  classical
  by_cases hrob : Robust G s k
  · exact ⟨{s}, by simp, by simpa [hs], by simp, by simp⟩
  obtain ⟨p,q,hp,hq,hp0,hq0,sep,hsep⟩ : ∃ p q, p ⊆ s ∧ q ⊆ s ∧ p.Nonempty ∧
      q.Nonempty ∧ Separated G p q ∧ (s \ (p ∪ q)).card ≤ k := by simpa [Robust] using hrob
  have hpLt : p.card < s.card := by
    apply card_lt_card ((ssubset_iff_of_subset hp).mpr ?_)
    obtain ⟨z,hz⟩ := hq0
    exact ⟨z,hq hz,fun h => Finset.disjoint_left.mp sep.disj h hz⟩
  have hqLt : q.card < s.card := by
    apply card_lt_card ((ssubset_iff_of_subset hq).mpr ?_)
    obtain ⟨z,hz⟩ := hp0
    exact ⟨z,hp hz,fun h => Finset.disjoint_left.mp sep.disj hz h⟩
  obtain ⟨P,P0,Psp,Ps,Pbd⟩ := robust_partition G k p hp0
  obtain ⟨Q,Q0,Qsp,Qs,Qbd⟩ := robust_partition G k q hq0
  have sep' : ∀ a ∈ P, ∀ b ∈ Q, Separated G a b := fun a ha b hb =>
    sep.mono (Psp _ ha).1 (Qsp _ hb).1
  have PQdis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hP hQ
    obtain ⟨x,hx⟩ := (Psp _ hP).2.1
    exact Finset.disjoint_left.mp (sep' z hP z hQ).disj hx hx
  refine ⟨P ∪ Q,P0.mono subset_union_left,?_,?_,?_⟩
  · intro z hz
    rcases mem_union.mp hz with h | h
    · exact ⟨(Psp _ h).1.trans hp,(Psp _ h).2⟩
    · exact ⟨(Qsp _ h).1.trans hq,(Qsp _ h).2⟩
  · intro x hx y hy hne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact Ps _ hx _ hy hne
    · exact sep' _ hx _ hy
    · exact (sep' _ hy _ hx).symm
    · exact Qs _ hx _ hy hne
  · have hsub : s \ (P ∪ Q).biUnion id ⊆ ((s \ (p∪q)) ∪ (p \ P.biUnion id)) ∪ (q \ Q.biUnion id) := by
      intro z hz
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
      by_cases hzp : z ∈ p
      · exact mem_union_left _ (mem_union_right _ <| mem_sdiff.mpr ⟨hzp,fun hh => h2 <| by rw [Finset.union_biUnion]; exact mem_union_left _ hh⟩)
      by_cases hzq : z ∈ q
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hzq,fun hh => h2 <| by rw [Finset.union_biUnion]; exact mem_union_right _ hh⟩)
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨h1,by simpa [hzp,hzq]⟩))
    rw [Finset.card_union_of_disjoint PQdis]
    have hpc := P0.card_pos; have hqc := Q0.card_pos
    calc _ ≤ _ := Finset.card_le_card hsub
         _ ≤ ((s \ (p∪q)).card + (p \ P.biUnion id).card) + (q \ Q.biUnion id).card :=
           (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
         _ ≤ (1 + (P.card-1) + (Q.card-1))*k := by rw [add_mul,add_mul,one_mul]; omega
         _ = _ := by congr 1; omega
termination_by s.card


/-- A local form of an independence number bound. We do not require the ambient vertex
set to be the whole graph. -/
def IndepBound {V : Type*} (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  ∀ I ⊆ s, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ k

lemma IndepBound.antitone {V : Type*} {G : SimpleGraph V} {s t : Finset V} {k : ℕ}
    (h : IndepBound G s k) (ht : t ⊆ s) : IndepBound G t k :=
  fun I hI => h I (hI.trans ht)

lemma IndepBound.card_parts {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s : Finset V}
    {k : ℕ} (h : IndepBound G s k) (P : Finset (Finset V))
    (hP : ∀ a ∈ P, a ⊆ s ∧ a.Nonempty)
    (hsep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Separated G a b) : P.card ≤ k := by
  classical
  let rep : ↥P → V := fun a => (hP a.1 a.2).2.choose
  have hmem (a : ↥P) : rep a ∈ a.1 := (hP a.1 a.2).2.choose_spec
  have hinj : Function.Injective rep := by
    intro a b hab
    by_contra hne
    exact Finset.disjoint_left.mp (hsep _ a.2 _ b.2 (by simpa using hne)).disj
      (hmem a) (hab ▸ hmem b)
  let I := Finset.univ.image rep
  have hsub : I ⊆ s := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact (hP _ a.2).1 (hmem a)
  have J := h I hsub (by
    rintro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    by_cases he : a = b
    · simp [he]
    · exact (hsep _ a.2 _ b.2 (by simpa using he)).noEdge _ (hmem a) _ (hmem b))
  simpa [I, Finset.card_image_of_injective _ hinj] using J

/-- Filtering out the small robust blocks loses only a bounded number of vertices. -/
lemma big_blocks {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s : Finset V)
    (k t M : ℕ) (h : IndepBound G s k) (hs : s.Nonempty) :
    ∃ B : Finset (Finset V), B.card ≤ k ∧
    (∀ b ∈ B, b ⊆ s ∧ t < b.card ∧ Robust G b M) ∧
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Separated G a b) ∧
    (s \ B.biUnion id).card ≤ k*(t+M) := by
  classical
  obtain ⟨P,hp,hP,sep,hbd⟩ := robust_partition G M s hs
  have hk := h.card_parts P (fun a ha => ⟨(hP _ ha).1,(hP _ ha).2.1⟩) sep
  let L := P.filter (fun b => t < b.card)
  let R := P.filter (fun b => b.card ≤ t)
  have hL : L ⊆ P := filter_subset _ _
  have hR : R ⊆ P := filter_subset _ _
  refine ⟨L,(card_le_card hL).trans hk, fun b hb => ⟨(hP _ (hL hb)).1,
    (mem_filter.mp hb).2, (hP _ (hL hb)).2.2⟩, fun a ha b hb => sep a (hL ha) b (hL hb),?_⟩
  have hsplit : s \ L.biUnion id ⊆ (s \ P.biUnion id) ∪ R.biUnion id := by
    intro x hx
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    by_cases he : x ∈ P.biUnion id
    · obtain ⟨b,hb,hx⟩ := mem_biUnion.mp he
      exact mem_union_right _ <| mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,le_of_not_gt (fun hl =>
        hn (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,hl⟩,hx⟩))⟩, hx⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hs,he⟩)
  calc _ ≤ _ := card_le_card hsplit
       _ ≤ _ := card_union_le _ _
       _ ≤ k*M + k*t := Nat.add_le_add (hbd.trans (Nat.mul_le_mul_right M
           ((Nat.sub_le _ _).trans hk))) ((card_biUnion_le_card_mul R id t
           (fun b hb => (mem_filter.mp hb).2)).trans (Nat.mul_le_mul_right t ((card_le_card hR).trans hk)))
       _ = _ := by ring


/-- A cut characterization convenient even when vertices outside the part exist. -/
def CutConn {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ T ⊆ s, T.Nonempty → T ≠ s → ∃ x ∈ T, ∃ y ∈ s \ T, G.Adj x y

lemma Robust.cutConn_sdiff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Finset V} {k : ℕ} (h : Robust G s k) (R : Finset V) (hR : R.card ≤ k) :
    CutConn G (s \ R) := by
  classical
  intro T hT ht hn
  by_contra! hh
  have hne : ((s \ R) \ T).Nonempty := sdiff_nonempty.mpr (fun h' => hn (Finset.Subset.antisymm hT h'))
  have hsep : Separated G T ((s \ R) \ T) := ⟨Finset.sdiff_disjoint.symm, hh⟩
  have hh' := h T ((s \ R) \ T) (hT.trans sdiff_subset) (sdiff_subset.trans sdiff_subset) ht hne hsep
  have hsub : s \ (T ∪ ((s \ R) \ T)) ⊆ R := by grind
  have hc := Finset.card_le_card hsub
  omega

/-- Connectivity with explicit ambient walks. -/
def WalkConn {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ D

lemma WalkConn.singleton {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u : V) :
    WalkConn G {u} := by
  intro x hx y hy
  obtain rfl := Finset.mem_singleton.mp hx
  obtain rfl := Finset.mem_singleton.mp hy
  exact ⟨.nil, by simp⟩

lemma WalkConn.insert_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {D : Finset V} (h : WalkConn G D) {u v : V} (hu : u ∈ D) (ha : G.Adj v u) :
    WalkConn G (insert v D) := by
  classical
  have reach (x : V) (hx : x ∈ D) : ∃ p : G.Walk v x, ∀ y ∈ p.support, y ∈ insert v D := by
    obtain ⟨p,hp⟩ := h _ hu _ hx
    exact ⟨.cons ha p, by simpa using fun y (hy : y ∈ p.support) => Or.inr (hp y hy)⟩
  intro x hx y hy
  by_cases h1 : x = v
  · subst x
    rcases mem_insert.mp hy with h2 | h2
    · subst y; exact ⟨.nil, by simp⟩
    · exact reach _ h2
  have hx' := (mem_insert.mp hx).resolve_left h1
  by_cases h2 : y = v
  · subst y
    obtain ⟨p,hp⟩ := reach x hx'
    exact ⟨p.reverse, by simpa using hp⟩
  · obtain ⟨p,hp⟩ := h _ hx' _ ((mem_insert.mp hy).resolve_left h2)
    exact ⟨p, fun y hy => mem_insert_of_mem (hp _ hy)⟩

lemma WalkConn.exists_short {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : Finset V}
    (h : WalkConn G D) {u v : V} (hu : u ∈ D) (hv : v ∈ D) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ D.card ∧ (∀ x ∈ p.support, x ∈ D) := by
  obtain ⟨p,hp⟩ := h u hu v hv
  have hh : p.bypass.support.toFinset ⊆ D := fun x hx => hp _ (p.support_bypass_subset_support (List.mem_toFinset.mp hx))
  have hh' := Finset.card_le_card hh
  rw [List.toFinset_card_of_nodup (p.bypass_isPath.support_nodup), Walk.length_support] at hh'
  exact ⟨p.bypass,p.bypass_isPath, by omega, fun x hx => hh (List.mem_toFinset.mpr hx)⟩

/-- Every connected graph of independence number ≤k has a connected dominating set of
at most 2k vertices. -/
lemma exists_connected_dominating {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (s : Finset V) (k : ℕ) (hc : CutConn G s) (hI : IndepBound G s k) (hs : s.Nonempty) :
    ∃ D ⊆ s, D.Nonempty ∧ D.card ≤ 2*k ∧ WalkConn G D ∧
      ∀ y ∈ s, y ∈ D ∨ ∃ x ∈ D, G.Adj x y := by
  classical
  suffices aux : ∀ (D I : Finset V), D ⊆ s → D.Nonempty → D.card ≤ 2*I.card →
      WalkConn G D → I ⊆ D → (∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) →
      ∃ D' ⊆ s, D'.Nonempty ∧ D'.card ≤ 2*k ∧ WalkConn G D' ∧
        ∀ y ∈ s, y ∈ D' ∨ ∃ x ∈ D', G.Adj x y by
    obtain ⟨u,hu⟩ := hs
    exact aux {u} {u} (singleton_subset_iff.mpr hu) (singleton_nonempty _) (by simp)
      (WalkConn.singleton G u) Subset.rfl (by simp)
  intro D I hD hDn hcard hcon hsub hInd
  induction hsz : s.card - D.card using Nat.strong_induction_on generalizing D I with
  | h n ih =>
    let N := s.filter (fun y => y ∈ D ∨ ∃ x ∈ D, G.Adj x y)
    have DN : D ⊆ N := fun _ hx => mem_filter.mpr ⟨hD hx,Or.inl hx⟩
    by_cases he : N = s
    · refine ⟨D,hD,hDn,hcard.trans (Nat.mul_le_mul_left 2 (hI I (hsub.trans hD) hInd)),hcon,?_⟩
      exact fun y hy => (mem_filter.mp (he ▸ hy : y ∈ N)).2
    obtain ⟨x,hx,y,hy,hxy⟩ := hc N (filter_subset _ _) (hDn.mono DN) he
    obtain ⟨hy, hny⟩ := mem_sdiff.mp hy
    have hndy : y ∉ D := fun h => hny (DN h)
    have nay : ∀ w ∈ D, ¬ G.Adj w y := fun w hw h => hny (mem_filter.mpr ⟨hy,Or.inr ⟨w,hw,h⟩⟩)
    have hnx : x ∉ D := fun h => nay x h hxy
    obtain ⟨u,hu,hux⟩ := (mem_filter.mp hx).2.resolve_left hnx
    have hnx' : x ∈ s := (mem_filter.mp hx).1
    have hExt : insert y (insert x D) ⊆ s := (Finset.insert_subset_iff).mpr ⟨hy, (Finset.insert_subset_iff).mpr ⟨hnx',hD⟩⟩
    have hgrow : D.card < (insert y (insert x D)).card := by simp [hnx,hndy,hxy.ne.symm]
    have hni : y ∉ I := fun h => hndy (hsub h)
    apply ih (s.card - (insert y (insert x D)).card) (by have := card_le_card hExt; omega)
      (insert y (insert x D)) (insert y I) hExt (insert_nonempty _ _) ?_
      ((hcon.insert_adj hu hux.symm).insert_adj (mem_insert_self _ _) hxy.symm) ?_ ?_ rfl
    · simp [hnx,hndy,hxy.ne.symm,hni]; omega
    · exact Finset.insert_subset_insert _ (hsub.trans (subset_insert _ _))
    · intro u hu v hv
      rcases mem_insert.mp hu with rfl | h <;> rcases mem_insert.mp hv with rfl | h'
      · simp
      · exact fun ha => nay _ (hsub h') ha.symm
      · exact nay _ (hsub h)
      · exact hInd _ h _ h'


structure Cores {V : Type*} [DecidableEq V] (F : SimpleGraph V) (s : Finset V) (K : ℕ)
    (pool : Finset (Finset V)) : Prop where
  inside : ∀ D ∈ pool, D ⊆ s
  ne : ∀ D ∈ pool, D.Nonempty
  small : ∀ D ∈ pool, D.card ≤ 2*K
  disj : ∀ D ∈ pool, ∀ D' ∈ pool, D ≠ D' → Disjoint D D'
  conn : ∀ D ∈ pool, WalkConn F D
  dom : ∀ D ∈ pool, ∀ v ∈ s \ pool.biUnion id, ∃ x ∈ D, F.Adj x v

lemma Cores.card_cores {V : Type*} [DecidableEq V] {F : SimpleGraph V} {s : Finset V} {K : ℕ}
    {pool : Finset (Finset V)} (h : Cores F s K pool) :
    (pool.biUnion id).card ≤ pool.card*(2*K) :=
  card_biUnion_le_card_mul pool id (2*K) h.small

lemma exists_cores {V : Type*} [DecidableEq V] (F : SimpleGraph V) (s : Finset V) {K M h : ℕ}
    (hrob : Robust F s M) (hb : IndepBound F s K) (hlarge : M < s.card)
    (hcap : h*(2*K) ≤ M) : ∃ pool : Finset (Finset V), pool.card = h ∧ Cores F s K pool := by
  classical
  induction h with
  | zero => exact ⟨∅, rfl, by constructor <;> simp⟩
  | succ h ih =>
    obtain ⟨P,hPc,hP⟩ := ih ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hcap)
    let W := P.biUnion id
    have hW : W.card ≤ M := hP.card_cores.trans (hPc ▸ (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hcap)
    obtain ⟨D,hD,hn,hcD,hc,hd⟩ := exists_connected_dominating F (s \ W) K
        (hrob.cutConn_sdiff W hW) (hb.antitone sdiff_subset)
        (sdiff_nonempty.mpr (fun hh => (not_le_of_gt hlarge) ((card_le_card hh).trans hW)))
    have dDis (T) (ht : T ∈ P) : Disjoint D T := by
      apply Finset.disjoint_left.mpr; intro x hx ht'
      exact (mem_sdiff.mp (hD hx)).2 (mem_biUnion.mpr ⟨T,ht,ht'⟩)
    have dne : D ∉ P := fun hh => hn.ne_empty (by simpa using (dDis D hh))
    refine ⟨insert D P, by simp [dne,hPc], ?_⟩
    constructor
    · intro T ht; rcases mem_insert.mp ht with rfl | ht
      · exact hD.trans sdiff_subset
      · exact hP.inside _ ht
    · simpa [hn] using hP.ne
    · intro T ht; rcases mem_insert.mp ht with rfl | ht
      · exact hcD
      · exact hP.small _ ht
    · intro T ht U hu hne
      rcases mem_insert.mp ht with ht | ht <;> rcases mem_insert.mp hu with hu | hu
      · exact False.elim (hne (ht.trans hu.symm))
      · exact ht ▸ dDis _ hu
      · exact hu ▸ (dDis _ ht).symm
      · exact hP.disj _ ht _ hu hne
    · intro T ht; rcases mem_insert.mp ht with rfl | ht
      · exact hc
      · exact hP.conn _ ht
    · intro T ht v hv
      have hv' : v ∈ s \ W ∧ v ∉ D := by
        simpa [W, Finset.biUnion_insert, and_left_comm, and_assoc, and_comm] using hv
      rcases mem_insert.mp ht with rfl | ht
      · exact (hd _ hv'.1).resolve_left hv'.2
      · exact hP.dom _ ht _ hv'.1

/-- A large robust block has large minimum degree inside the block. -/
lemma Robust.card_nbrs {V : Type*} [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj]
    {s : Finset V} {M : ℕ} (h : Robust F s M) (hs : M+1 < s.card) {u : V} (hu : u ∈ s) :
    M < (s.filter (F.Adj u)).card := by
  classical
  by_contra! hdeg
  let N := s.filter (F.Adj u)
  let Q := s \ insert u N
  have hne : Q.Nonempty := by
    apply sdiff_nonempty.mpr
    intro hle
    have h1 := (card_le_card hle).trans (card_insert_le u N)
    dsimp [N] at h1
    omega
  have hsep : Separated F {u} Q := by
    constructor
    · apply Finset.disjoint_left.mpr
      simp [Q]
    · intro x hx y hy hf
      obtain rfl := mem_singleton.mp hx
      exact (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hf⟩))
  have hh := h {u} Q (singleton_subset_iff.mpr hu) sdiff_subset (singleton_nonempty _) hne hsep
  have hle : s \ ({u} ∪ Q) ⊆ N := by dsimp [Q]; grind
  exact (not_le_of_gt hh) ((card_le_card hle).trans hdeg)


open scoped Classical

/-- The auxiliary graph in which a step can be realized via any of many middle vertices. -/
noncomputable def codegGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ q ≤ (G.neighborFinset x ∩ G.neighborFinset y).card
  symm := ⟨fun x y h => ⟨h.1.symm,by simpa [inter_comm] using h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

lemma indep_codegGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V)
    (k d q : ℕ) (hsize : ∀ x ∈ A, d ≤ G.degree x)
    (hpar : Fintype.card V + k^2*q < k*d) : IndepBound (codegGraph G q) A k := by
  classical
  intro I hI hInd
  apply le_of_lt (card_packing_lt I (fun v => G.neighborFinset v) ?_ ?_ hpar)
  · intro x hx; simpa using hsize x (hI hx)
  · intro i hi j hj hne
    exact Nat.le_of_not_ge (fun h => hInd i hi j hj ⟨hne,h⟩) |>.trans (Nat.le_refl _)

lemma Cores.exists_disjoint {V : Type*} [DecidableEq V] {F : SimpleGraph V}
    {s : Finset V} {K : ℕ} {pool : Finset (Finset V)} (h : Cores F s K pool)
    (Z : Finset V) (hz : Z.card < pool.card) : ∃ D ∈ pool, Disjoint D Z := by
  classical
  by_contra! hn
  have hex (D : ↥pool) : (D.val ∩ Z).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp (hn _ D.2)
  let f : ↥pool → Z := fun D => ⟨_,(mem_inter.mp (hex D).choose_spec).2⟩
  have hf (D : ↥pool) : (f D).1 ∈ D.val := (mem_inter.mp (hex D).choose_spec).1
  have hinj : Function.Injective f := by
    intro D D' he
    by_contra hne
    apply Finset.disjoint_left.mp (h.disj _ D.2 _ D'.2 (by simpa using hne)) (hf D)
    exact (congrArg Subtype.val he).symm ▸ hf D'
  have hh := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe] at hh
  omega

/-- Data for paths within one codegree-block. -/
structure LocalAtlas {V : Type*} [Fintype V] (F : SimpleGraph V) (s R : Finset V) (K h : ℕ) where
  pool : Finset (Finset V)
  cores : Cores F s K pool
  many : h ≤ pool.card
  spare : pool.biUnion id ⊆ R
  access : ∀ u ∈ s, h ≤ ((F.neighborFinset u ∩ (s \ pool.biUnion id)) ∩ R).card

lemma LocalAtlas.virtual_path {V : Type*} [Fintype V] {F : SimpleGraph V} {s R : Finset V} {K h : ℕ}
    (A : LocalAtlas F s R K h) (Z : Finset V) (hz : Z.card < h) {u v : V} (hu : u ∈ s) (hv : v ∈ s) :
    ∃ p : F.Walk u v, p.length ≤ 2*K+4 ∧ ∀ x ∈ p.support, x = u ∨ x = v ∨ x ∈ R \ Z := by
  classical
  obtain ⟨D,hD,hDZ⟩ := A.cores.exists_disjoint Z (hz.trans_le A.many)
  have hstay : D ⊆ R \ Z := fun x hx => mem_sdiff.mpr
    ⟨A.spare (mem_biUnion.mpr ⟨D,hD,hx⟩), Finset.disjoint_left.mp hDZ hx⟩
  have go (a : V) (ha : a ∈ s) : ∃ x ∈ R \ Z, ∃ b ∈ D, F.Adj a x ∧ F.Adj x b := by
    obtain ⟨x,hx,hxz⟩ := exists_mem_notMem_of_card_lt_card (hz.trans_le (A.access _ ha))
    obtain ⟨hx,hxR⟩ := mem_inter.mp hx
    obtain ⟨hf, hxS⟩ := mem_inter.mp hx
    obtain ⟨b,hb,hbx⟩ := A.cores.dom D hD x hxS
    exact ⟨x,mem_sdiff.mpr ⟨hxR,hxz⟩,b,hb, (F.mem_neighborFinset _ _).mp hf, hbx.symm⟩
  obtain ⟨x,hx,b,hb,hux,hxb⟩ := go u hu
  obtain ⟨y,hy,c,hc,hvy,hyc⟩ := go v hv
  obtain ⟨w,_,hwLen,hw⟩ := (A.cores.conn _ hD).exists_short hb hc
  let p := (Walk.cons hux (.cons hxb w)).append (.cons hyc.symm (.cons hvy.symm .nil))
  refine ⟨p,?_,?_⟩
  · have h1 := A.cores.small D hD
    simpa [p,add_assoc] using (show w.length + 4 ≤ 2*K+4 by omega)
  · intro z hz'
    simp only [p,Walk.mem_support_append_iff,Walk.support_cons,List.mem_cons,Walk.support_nil,
      List.not_mem_nil, or_false] at hz'
    rcases hz' with (rfl|rfl|hz') | (rfl|rfl|rfl)
    · simp
    · exact Or.inr (Or.inr hx)
    · exact Or.inr (Or.inr (hstay (hw z hz')))
    · exact Or.inr (Or.inr (hstay hc))
    · exact Or.inr (Or.inr hy)
    · simp


noncomputable def LocalAtlas.mono {V : Type*} [Fintype V] {F : SimpleGraph V} {s R R' : Finset V} {K h : ℕ}
    (A : LocalAtlas F s R K h) (hr : R ⊆ R') : LocalAtlas F s R' K h where
  pool := A.pool
  cores := A.cores
  many := A.many
  spare := A.spare.trans hr
  access u hu := (A.access _ hu).trans (card_le_card (inter_subset_inter_left hr))

lemma exists_localAtlas {V : Type*} [Fintype V] (F : SimpleGraph V) (s : Finset V) (K M h q t k : ℕ)
    (hrob : Robust F s M) (hb : IndepBound F s K) (hl : M+1 < s.card)
    (hc : h*(2*K) + (q + h) ≤ M)
    (hbound : s.card * (Fintype.card V)^k < (Fintype.card V + t*q)^k) :
    ∃ R : Finset V, R.card ≤ h*(t*k+2*K) ∧ Nonempty (LocalAtlas F s R K h) := by
  classical
  obtain ⟨pool,hpc,hpool⟩ := exists_cores F s hrob hb (by omega) (show h*(2*K) ≤ M by omega)
  let w := pool.biUnion id
  let subsets := fun (u : V) => F.neighborFinset u ∩ (s \ w)
  have hw : w.card ≤ h*(2*K) := hpc ▸ hpool.card_cores
  have hrows (u : V) (hu : u ∈ s) : q + h ≤ (Finset.univ ∩ subsets u).card := by
    have hh := hrob.card_nbrs hl hu
    have eq' : s.filter (F.Adj u) = F.neighborFinset u ∩ s := by ext; simp [and_comm]
    have heq : subsets u = (F.neighborFinset u ∩ s) \ w := by ext; simp [subsets, and_assoc]
    have hh' := card_sdiff_add_card_inter (F.neighborFinset u ∩ s) w
    have hh'' : ((F.neighborFinset u ∩ s) ∩ w).card ≤ w.card := card_le_card inter_subset_right
    rw [eq'] at hh
    rw [univ_inter,heq]
    omega
  have hsu := card_le_univ s
  obtain ⟨U,hU,hcU,hIU⟩ := exists_reservoir (Finset.univ : Finset V) s subsets q t k h
    (by simpa using (show 0 < Fintype.card V by omega)) (by simpa using (show q ≤ Fintype.card V by omega))
    hrows (by simpa using hbound)
  refine ⟨w ∪ U,?_,⟨⟨pool,hpool,hpc.ge,subset_union_left,?_⟩⟩⟩
  · have := (Finset.card_union_le w U).trans (Nat.add_le_add hw hcU)
    simpa only [Nat.mul_add, Nat.add_comm] using this
  · intro u hu
    apply (hIU _ hu).trans (card_le_card ?_)
    intro x hx; obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hx2,mem_union_right _ hx1⟩

/-- Every virtual edge can be realized through many vertices of a small set. -/
def ForkReservoir {V : Type*} [Fintype V] (G F : SimpleGraph V) (R : Finset V) (h : ℕ) : Prop :=
  ∀ x y, F.Adj x y → h ≤ ((G.neighborFinset x ∩ G.neighborFinset y) ∩ R).card

lemma exists_forkReservoir {V : Type*} [Fintype V] (G : SimpleGraph V) (Q q t k h : ℕ)
    (hn : 0 < Fintype.card V) (hq : q ≤ Fintype.card V) (hQ : q+h ≤ Q)
    (hbound : (Fintype.card V)^2*(Fintype.card V)^k < (Fintype.card V + t*q)^k) :
    ∃ R : Finset V, R.card ≤ h*(t*k) ∧ ForkReservoir G (codegGraph G Q) R h := by
  classical
  let pairs := (Finset.univ : Finset (V × V)).filter (fun p => (codegGraph G Q).Adj p.1 p.2)
  let A (p : V×V) := G.neighborFinset p.1 ∩ G.neighborFinset p.2
  have hpairs : pairs.card ≤ (Fintype.card V)^2 := by
    simpa [pow_two] using Finset.card_le_univ pairs
  obtain ⟨R,_,hc,hR⟩ := exists_reservoir (Finset.univ : Finset V) pairs A q t k h (by simpa using hn)
    (by simpa using hq) (fun i hi => by simp only [univ_inter]; exact hQ.trans (mem_filter.mp hi).2.2)
    (by simpa using lt_of_le_of_lt (Nat.mul_le_mul_right ((Fintype.card V)^k) hpairs) hbound)
  refine ⟨R,hc,fun x y hxy => ?_⟩
  simpa [A, Finset.inter_comm] using hR (x,y) (mem_filter.mpr ⟨mem_univ _,hxy⟩)

lemma ForkReservoir.mono {V : Type*} [Fintype V] {G F : SimpleGraph V} {R R' : Finset V} {h : ℕ}
    (H : ForkReservoir G F R h) (hR : R ⊆ R') : ForkReservoir G F R' h :=
  fun x y hxy => (H x y hxy).trans (card_le_card (inter_subset_inter_left hR))

/-- Avoiding a forbidden vertex set and already occupied incident edges in one virtual step. -/
lemma ForkReservoir.step {V : Type*} [Fintype V] {G F : SimpleGraph V} {R : Finset V} {h : ℕ}
    (H : ForkReservoir G F R h) (U : SimpleGraph V) (Z : Finset V) {u v : V} (huv : F.Adj u v)
    (hc : Z.card + U.degree u + U.degree v < h) :
    ∃ x ∈ R \ Z, (G \ U).Adj u x ∧ (G \ U).Adj x v := by
  classical
  let bad := Z ∪ U.neighborFinset u ∪ U.neighborFinset v
  have hc' : bad.card ≤ Z.card + U.degree u + U.degree v :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  obtain ⟨x,hx,hh⟩ := exists_mem_notMem_of_card_lt_card ((hc'.trans_lt hc).trans_le <| H _ _ huv)
  simp only [bad, mem_union, not_or] at hh
  obtain ⟨hx',hxR⟩ := mem_inter.mp hx
  obtain ⟨hxU,hxV⟩ := mem_inter.mp hx'
  exact ⟨x,mem_sdiff.mpr ⟨hxR,hh.1.1⟩,
    ⟨(G.mem_neighborFinset _ _).mp hxU, fun ha => hh.1.2 ((U.mem_neighborFinset _ _).mpr ha)⟩,
    ⟨((G.mem_neighborFinset _ _).mp hxV).symm, fun ha => hh.2 ((U.mem_neighborFinset _ _).mpr ha.symm)⟩⟩

end Erdos184.Semi

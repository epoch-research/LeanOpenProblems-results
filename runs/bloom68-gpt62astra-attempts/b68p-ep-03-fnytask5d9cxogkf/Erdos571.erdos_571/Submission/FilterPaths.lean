import Submission.Framework

/-! # Filtering short segments of paths

We keep a family of full paths, removing the extensions of heavy segments at
all positions of one length at a time. The input about heavy segments is an
explicit hypothesis; no forcing result for heavy paths is assumed globally.
-/

namespace E571

/-- The heavy-segment forcing input for a fixed diagram, subdivision and
upper/lower degree ratio. The thresholds are chosen before the host. -/
def HeavyCase (H : Diagram) (s K : ℕ) : Prop :=
  ∀ Q f j : ℕ, 2 ≤ j → j ≤ s+1 → 0 < Q →
    ∃ L D : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : V → Bool), Proper G c → 0 < Fintype.card V → ∀ d : ℕ, D ≤ d →
      (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) → ∀ A : Finset (Seq V j),
      A ⊆ paths G j → SegBound A (j-1) f →
      Fintype.card V * d^j ≤ Q * (heavy A L).card → Lift H s G

namespace FilterPaths

variable {V : Type}

private theorem mem_paths [Fintype V] {G : SimpleGraph V} {k : ℕ} {p : Seq V k} :
    p ∈ paths G k ↔ IsPath G p := by classical simp [paths]

private theorem seg_isPath {G : SimpleGraph V} {k : ℕ} {p : Seq V k} (hp : IsPath G p)
    (i l : ℕ) (hi : i+l ≤ k) : IsPath G (seg p i l hi) := by
  constructor
  · intro a b hab
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (hp.1 hab)))
  · intro a
    exact hp.2 ⟨i+a, by omega⟩

private theorem segments_paths [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {F : Finset (Seq V k)} (hF : F ⊆ paths G k) (i l : ℕ) (hi : i+l ≤ k) :
    segments F i l hi ⊆ paths G l := by
  classical
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact mem_paths.mpr (seg_isPath (mem_paths.mp (hF hp)) i l hi)

private theorem seg_seg {k : ℕ} (p : Seq V k) (i j : ℕ) (hi : i+j ≤ k)
    (a l : ℕ) (ha : a+l ≤ j) :
    seg (seg p i j hi) a l ha = seg p (i+a) l (by omega) := by
  funext u
  exact congrArg p (Fin.ext (Nat.add_assoc i a u).symm)

private theorem segments_segments {k : ℕ} (F : Finset (Seq V k))
    (i j : ℕ) (hi : i+j ≤ k) (a l : ℕ) (ha : a+l ≤ j) :
    segments (segments F i j hi) a l ha = segments F (i+a) l (by omega) := by
  classical
  simp [segments, Finset.image_image, Function.comp_def, seg_seg]

private theorem bounded_segments {k m f : ℕ} {F : Finset (Seq V k)}
    (hb : SegBound F m f) (i j : ℕ) (hi : i+j ≤ k) :
    SegBound (segments F i j hi) m f := by
  intro a l ha hl hlm x y
  rw [segments_segments]
  exact hb (i+a) l (by omega) hl hlm x y

private theorem bounded_subset {k m f : ℕ} {F F' : Finset (Seq V k)}
    (hsub : F' ⊆ F) (hb : SegBound F m f) : SegBound F' m f := by
  classical
  intro i l hi hl hlm x y
  apply le_trans _ (hb i l hi hl hlm x y)
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.image_mono _ hsub))

private theorem bound_one {k : ℕ} (F : Finset (Seq V k)) : SegBound F 1 1 := by
  classical
  intro i l hi hl hl1 x y
  obtain rfl : l = 1 := by omega
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have ep := (Finset.mem_filter.mp hp).2
  have eq := (Finset.mem_filter.mp hq).2
  funext a
  fin_cases a
  · exact ep.1.trans eq.1.symm
  · exact ep.2.trans eq.2.symm

/- The initial family: greedily prepend a fresh neighbor. -/

private theorem path_cons {G : SimpleGraph V} {k : ℕ} {p : Seq V k} (hp : IsPath G p)
    {v : V} (hv : v ∉ Set.range p) (hadj : G.Adj v (first p)) :
    IsPath G (Fin.cons v p : Seq V (k+1)) := by
  refine ⟨Fin.cons_injective_of_injective hv hp.1, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa [first] using hadj
  | succ i => simpa [Fin.castSucc_succ] using hp.2 i

private theorem paths_step_lower [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d k : ℕ) (hmin : ∀ x, d ≤ G.degree x) :
    (paths G k).card * (d-(k+1)) ≤ (paths G (k+1)).card := by
  classical
  let fiber (p : Seq V k) := (paths G (k+1)).filter (fun q => Fin.tail q = p)
  have hcount (p : Seq V k) (hp : p ∈ paths G k) : d-(k+1) ≤ (fiber p).card := by
    let used := Finset.univ.image p
    let nb := G.neighborFinset (first p)
    have hu : used.card ≤ k+1 := by simpa [used] using (Finset.card_image_le (s := Finset.univ) (f := p))
    have hn : d ≤ nb.card := hmin _
    calc d-(k+1) ≤ nb.card-used.card := by omega
         _ ≤ (nb \ used).card := Finset.le_card_sdiff _ _
         _ ≤ (fiber p).card := by
           apply Finset.card_le_card_of_injOn (fun v => (Fin.cons v p : Seq V (k+1)))
           · intro v hv
             obtain ⟨hn, hu⟩ := Finset.mem_sdiff.mp hv
             apply Finset.mem_filter.mpr
             refine ⟨mem_paths.mpr (path_cons (mem_paths.mp hp) ?_ (G.adj_symm ((G.mem_neighborFinset _ _).mp hn))), Fin.tail_cons ..⟩
             rintro ⟨i, rfl⟩
             exact hu (Finset.mem_image_of_mem _ (Finset.mem_univ i))
           · intro v _ w _ he
             simpa only [Fin.cons_zero] using congrFun he 0
  calc (paths G k).card * (d-(k+1)) = ∑ _p ∈ paths G k, (d-(k+1)) := by simp
       _ ≤ ∑ p ∈ paths G k, (fiber p).card := Finset.sum_le_sum hcount
       _ = _ := Finset.sum_card_fiberwise_eq_card_filter (paths G (k+1)) (paths G k) Fin.tail
       _ ≤ _ := Finset.card_filter_le ..

private theorem many_paths [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t d : ℕ) (hd : 2*t ≤ d) (hmin : ∀ x, d ≤ G.degree x) :
    Fintype.card V * d^t ≤ 2^t * (paths G t).card := by
  classical
  have h : ∀ k ≤ t, Fintype.card V * (d-t)^k ≤ (paths G k).card := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, Nat.mul_one, ← Finset.card_univ (α := V)]
      apply Finset.card_le_card_of_injOn (fun x _ => x)
      · intro x _
        exact mem_paths.mpr ⟨fun a b _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩
      · intro x _ y _ he
        exact congrFun he 0
    | succ k ih =>
      intro hk
      rw [pow_succ, ← mul_assoc]
      exact (Nat.mul_le_mul (ih (by omega)) (by omega : d-t ≤ d-(k+1))).trans
        (paths_step_lower G d k hmin)
  calc Fintype.card V * d^t ≤ Fintype.card V * (2*(d-t))^t := by gcongr; omega
       _ = 2^t * (Fintype.card V * (d-t)^t) := by rw [mul_pow]; ac_rfl
       _ ≤ _ := Nat.mul_le_mul_left _ (h t le_rfl)

/- Upper bounds: cutting off an end forgets at most Δ choices. -/

private theorem cut_bound {P T : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hmax : ∀ x, G.degree x ≤ Δ)
    (F : Finset P) (A : Finset T) (cut : P → T) (tip : P → V) (center : T → V)
    (hcut : ∀ p ∈ F, cut p ∈ A)
    (hadj : ∀ p ∈ F, G.Adj (center (cut p)) (tip p))
    (hinj : ∀ p q, cut p = cut q → tip p = tip q → p = q) :
    F.card ≤ A.card * Δ := by
  classical
  calc F.card = ∑ q ∈ A, (F.filter fun p => cut p = q).card :=
         Finset.card_eq_sum_card_fiberwise hcut
       _ ≤ ∑ _q ∈ A, Δ := by
         apply Finset.sum_le_sum
         intro q _
         apply le_trans _ (hmax (center q))
         apply Finset.card_le_card_of_injOn tip
         · intro p hp
           obtain ⟨hF, he⟩ := Finset.mem_filter.mp hp
           rw [← he]
           exact (G.mem_neighborFinset _ _).mpr (hadj p hF)
         · intro p hp r hr he
           exact hinj p r ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hr).2.symm) he
       _ = _ := by simp

private theorem drop_tail_bound [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hmax : ∀ x, G.degree x ≤ Δ) {k : ℕ}
    {F : Finset (Seq V (k+1))} (hF : F ⊆ paths G (k+1)) :
    F.card ≤ (segments F 0 k (by omega)).card * Δ := by
  classical
  have cut_eq (p : Seq V (k+1)) (a : Fin (k+1)) : seg p 0 k (by omega) a = p a.castSucc :=
    congrArg p (Fin.ext (Nat.zero_add _))
  apply cut_bound G hmax F _ (fun p => seg p 0 k (by omega)) last last
  · exact fun _ hp => Finset.mem_image_of_mem _ hp
  · intro p hp
    simpa only [last, cut_eq, Fin.succ_last] using (mem_paths.mp (hF hp)).2 (Fin.last k)
  · intro p q hc ht
    funext z
    refine Fin.lastCases ht (fun a => ?_) z
    simpa only [cut_eq] using congrFun hc a

private theorem drop_head_bound [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hmax : ∀ x, G.degree x ≤ Δ) {k : ℕ}
    {F : Finset (Seq V (k+1))} (hF : F ⊆ paths G (k+1)) :
    F.card ≤ (segments F 1 k (by omega)).card * Δ := by
  classical
  have cut_eq (p : Seq V (k+1)) (a : Fin (k+1)) : seg p 1 k (by omega) a = p a.succ :=
    congrArg p (Fin.ext (Nat.one_add _))
  apply cut_bound G hmax F _ (fun p => seg p 1 k (by omega)) first first
  · exact fun _ hp => Finset.mem_image_of_mem _ hp
  · intro p hp
    exact G.adj_symm ((mem_paths.mp (hF hp)).2 0)
  · intro p q hc ht
    funext z
    refine Fin.cases ht (fun a => ?_) z
    simpa only [cut_eq] using congrFun hc a

private theorem seg_full {k : ℕ} (p : Seq V k) : seg p 0 k (by omega) = p := by
  funext u
  exact congrArg p (Fin.ext (Nat.zero_add _))

/-- At a specified position, paths with their segment in `A` have at most
`A.card * Δ^(t-j)` extensions. Cut off the head if it precedes the segment,
otherwise cut off the tail. -/
private theorem extensions_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hmax : ∀ x, G.degree x ≤ Δ) {j t : ℕ} (hjt : j ≤ t) (A : Finset (Seq V j)) :
    ∀ F : Finset (Seq V t), F ⊆ paths G t → ∀ i (hi : i+j ≤ t),
    (∀ p ∈ F, seg p i j hi ∈ A) → F.card ≤ A.card * Δ^(t-j) := by
  classical
  induction t, hjt using Nat.le_induction with
  | base =>
    intro F _ i hi hA
    obtain rfl : i = 0 := by omega
    simp only [Nat.sub_self, pow_zero, mul_one]
    exact Finset.card_le_card fun p hp => by simpa only [seg_full] using hA p hp
  | succ t hjt ih =>
    intro F hF i hi hA
    have step (b a : ℕ) (hb : b+t ≤ t+1) (ha : a+j ≤ t) (hei : b+a = i)
        (hdrop : F.card ≤ (segments F b t hb).card * Δ) : F.card ≤ A.card * Δ^(t+1-j) := by
      have hsub : ∀ q ∈ segments F b t hb, seg q a j ha ∈ A := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        rw [seg_seg]
        subst i
        exact hA p hp
      calc F.card ≤ (segments F b t hb).card * Δ := hdrop
           _ ≤ (A.card * Δ^(t-j)) * Δ := Nat.mul_le_mul_right _
             (ih (segments F b t hb) (segments_paths hF b t hb) a ha hsub)
           _ = _ := by rw [show t+1-j = (t-j)+1 by omega, pow_succ, mul_assoc]
    cases i with
    | zero => exact step 0 0 (by omega) (by omega) rfl (drop_tail_bound hmax hF)
    | succ a => exact step 1 a (by omega) (by omega) (by omega) (drop_head_bound hmax hF)

/- Removing the bad full paths at all starts of a single length. -/

private theorem light_fibers {j L : ℕ} {A B : Finset (Seq V j)}
    (hsub : B ⊆ A) (hlight : ∀ p ∈ B, p ∉ heavy A L) (x y : V) :
    (endsFiber B x y).card ≤ L := by
  classical
  by_contra! hbig
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hbig)
  obtain ⟨hpB, hx, hy⟩ := Finset.mem_filter.mp hp
  apply hlight p hpB
  apply Finset.mem_filter.mpr
  refine ⟨hsub hpB, ?_⟩
  rw [hx, hy]
  exact hbig.trans_le (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

private theorem filter_length [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t j K d Q f L : ℕ} (hj : j ≤ t) (hK : 0 < K) (hmax : ∀ x, G.degree x ≤ K*d)
    {F : Finset (Seq V t)} (hF : F ⊆ paths G t) (hb : SegBound F (j-1) f)
    (hsmall : ∀ i (hi : i+j ≤ t), Q * (heavy (segments F i j hi) L).card ≤ Fintype.card V * d^j) :
    ∃ F' ⊆ F, SegBound F' j (max f L) ∧
      Q * F.card ≤ Q * F'.card + ((t+1)*K^t) * (Fintype.card V * d^t) := by
  classical
  have fit (a : Fin (t-j+1)) : (a : ℕ)+j ≤ t := by omega
  let A (a : Fin (t-j+1)) := segments F a j (fit a)
  let bad (a : Fin (t-j+1)) := F.filter fun p => seg p a j (fit a) ∈ heavy (A a) L
  let B := Finset.univ.biUnion bad
  let F' := F \ B
  have hsub : F' ⊆ F := Finset.sdiff_subset
  have light (a : Fin (t-j+1)) (q : Seq V j) (hq : q ∈ segments F' a j (fit a)) :
      q ∉ heavy (A a) L := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    intro hh
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hsub hp, hh⟩⟩)
  refine ⟨F', hsub, ?_, ?_⟩
  · intro i l hi hl hlj x y
    by_cases he : l = j
    · subst l
      let a : Fin (t-j+1) := ⟨i, by omega⟩
      have ha : segments F' a j (fit a) ⊆ A a := Finset.image_mono _ hsub
      exact (light_fibers ha (light a) x y).trans (le_max_right f L)
    · exact (bounded_subset hsub hb i l hi hl (by omega) x y).trans (le_max_left f L)
  · have count (a : Fin (t-j+1)) : Q * (bad a).card ≤ K^t * (Fintype.card V * d^t) := by
      have hbad : bad a ⊆ F := Finset.filter_subset _ _
      have h := extensions_le hmax hj (heavy (A a) L) (bad a) (hbad.trans hF) a (fit a)
        fun p hp => (Finset.mem_filter.mp hp).2
      calc Q * (bad a).card ≤ Q * ((heavy (A a) L).card * (K*d)^(t-j)) := Nat.mul_le_mul_left _ h
           _ = K^(t-j) * ((Q * (heavy (A a) L).card) * d^(t-j)) := by rw [mul_pow]; ac_rfl
           _ ≤ K^t * ((Fintype.card V * d^j) * d^(t-j)) := Nat.mul_le_mul
             (Nat.pow_le_pow_right hK (Nat.sub_le ..)) (Nat.mul_le_mul_right _ (hsmall a (fit a)))
           _ = _ := by rw [mul_assoc (Fintype.card V), ← pow_add, Nat.add_sub_of_le hj]
    have hB : Q * B.card ≤ ((t+1)*K^t) * (Fintype.card V * d^t) := calc
      Q * B.card ≤ Q * ∑ a, (bad a).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ a, Q * (bad a).card := Finset.mul_sum ..
      _ ≤ ∑ _a : Fin (t-j+1), K^t * (Fintype.card V * d^t) := Finset.sum_le_sum fun a _ => count a
      _ = (t-j+1) * (K^t * (Fintype.card V * d^t)) := by simp
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    calc Q * F.card ≤ Q * (F'.card + B.card) := Nat.mul_le_mul_left _ Finset.card_le_card_sdiff_add_card
         _ = Q * F'.card + Q * B.card := Nat.mul_add ..
         _ ≤ _ := Nat.add_le_add_left hB _

/-- The thresholds depend on the length stage, but not on the host. We keep
track of the total loss after multiplying all path counts by the same `Q`. -/
private theorem stages (H : Diagram) (s K Q t : ℕ) (hK : 0 < K) (hQ : 0 < Q)
    (ht : s+1 ≤ t) (heavyCase : HeavyCase H s K) :
    ∀ r ≤ s, ∃ f D : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : V → Bool), Proper G c → 0 < Fintype.card V → ∀ d : ℕ, D ≤ d →
      (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) → ¬ Lift H s G →
      ∃ F : Finset (Seq V t), F ⊆ paths G t ∧ SegBound F (r+1) f ∧
        Q * (paths G t).card ≤ Q * F.card + r * (((t+1)*K^t) * (Fintype.card V * d^t)) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, 0, ?_⟩
    intro V _ G _ c _ _ d _ _ _
    exact ⟨paths G t, Finset.Subset.rfl, bound_one _, by simp⟩
  | succ r ih =>
    intro hr
    obtain ⟨f, D, keep⟩ := ih (by omega)
    obtain ⟨L, D₁, force⟩ := heavyCase Q f (r+2) (by omega) (by omega) hQ
    refine ⟨max f L, max D D₁, ?_⟩
    intro V _ G _ c hc hV d hd hdeg hno
    obtain ⟨F, hF, hb, hm⟩ := keep G c hc hV d ((le_max_left ..).trans hd) hdeg hno
    have hsmall (i : ℕ) (hi : i+(r+2) ≤ t) :
        Q * (heavy (segments F i (r+2) hi) L).card ≤ Fintype.card V * d^(r+2) := by
      apply le_of_lt (lt_of_not_ge ?_)
      intro hlarge
      apply hno
      apply force G c hc hV d ((le_max_right ..).trans hd) hdeg _
        (segments_paths hF i (r+2) hi) _ hlarge
      simpa only [show r+2-1 = r+1 by omega] using bounded_segments hb i (r+2) hi
    have hb₀ : SegBound F (r+2-1) f := by simpa only [show r+2-1 = r+1 by omega] using hb
    obtain ⟨F', hsub, hb', hm'⟩ := filter_length (by omega : r+2 ≤ t) hK (fun x => (hdeg x).2)
      hF hb₀ hsmall
    refine ⟨F', hsub.trans hF, hb', hm.trans ?_⟩
    calc Q * F.card + _ ≤ (Q * F'.card + _) + _ := Nat.add_le_add_right hm' _
         _ = _ := by ring

end FilterPaths

/-- Either the host contains the lift, or a fixed positive fraction of the
path-count scale is retained with all segments of lengths `1,...,s+1` light. -/
theorem good_or_lift (H : Diagram) (s K : ℕ) (hK : 0 < K) (heavyCase : HeavyCase H s K) :
    ∃ f D Z : ℕ, 0 < Z ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : V → Bool), Proper G c → 0 < Fintype.card V → ∀ d : ℕ, D ≤ d →
      (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) → Lift H s G ∨
      ∃ F : Finset (Seq V (s+3)), F ⊆ paths G (s+3) ∧ SegBound F (s+1) f ∧
        Fintype.card V * d^(s+3) ≤ Z * F.card := by
  let t := s+3
  let P := 2^t
  let W := (t+1)*K^t
  let S := (s+1)*W
  let Q := S*(2*P)
  have hS : 0 < S := by dsimp [S, W]; positivity
  have hQ : 0 < Q := by dsimp [Q, P]; positivity
  obtain ⟨f, D, keep⟩ := FilterPaths.stages H s K Q t hK hQ (by dsimp [t]; omega) heavyCase s le_rfl
  refine ⟨f, max D (2*t), 2*P, by dsimp [P]; positivity, ?_⟩
  intro V _ G _ c hc hV d hd hdeg
  by_cases hlift : Lift H s G
  · exact Or.inl hlift
  · obtain ⟨F, hF, hb, hm⟩ := keep G c hc hV d ((le_max_left ..).trans hd) hdeg hlift
    refine Or.inr ⟨F, hF, hb, ?_⟩
    let T := Fintype.card V * d^t
    have hbase : T ≤ P * (paths G t).card :=
      FilterPaths.many_paths G t d ((le_max_right ..).trans hd) fun x => (hdeg x).1
    have hstage : Q * (paths G t).card ≤ Q * F.card + S*T := by
      apply hm.trans
      apply Nat.add_le_add_left
      change s*(W*T) ≤ ((s+1)*W)*T
      rw [mul_assoc (s+1) W T]
      exact Nat.mul_le_mul_right _ (Nat.le_succ s)
    have hcancel : (2*P) * (paths G t).card ≤ (2*P) * F.card + T := by
      apply Nat.le_of_mul_le_mul_left (c := S) _ hS
      simpa only [Q, Nat.mul_add, mul_assoc] using hstage
    have hfinal : 2*T ≤ (2*P) * F.card + T := calc
      2*T ≤ 2 * (P * (paths G t).card) := Nat.mul_le_mul_left _ hbase
      _ = (2*P) * (paths G t).card := (mul_assoc ..).symm
      _ ≤ _ := hcancel
    change T ≤ (2*P)*F.card
    omega

end E571

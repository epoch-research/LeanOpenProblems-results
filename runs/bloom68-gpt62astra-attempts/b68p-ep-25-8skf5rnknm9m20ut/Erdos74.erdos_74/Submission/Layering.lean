import FormalConjecturesUtil

/-!
# A four-color criterion using short odd walks

If all sufficiently small finite induced subgraphs can be made bipartite by `i` deletions
(with a suitable bound on their order in terms of `i`), then one set of `i` deletions
hits *all* odd closed walks up to a specified length. Across increasing length scales,
the endpoints of these deletions give rise to layers that can be colored alternately
with two disjoint pairs of colors.
-/

namespace Erdos74Layering

open SimpleGraph Filter

/-- Failure to hit a family of sets of size at most `r` with `t` elements already
has a bounded finite witness. Branch on which element of the first set is hit. -/
lemma hittingKernel {α : Type*} (r t : ℕ) (F : Set (Finset α))
    (hsize : ∀ a ∈ F, a.card ≤ r)
    (hfail : ∀ D : Finset α, D.card ≤ t → ∃ a ∈ F, Disjoint a D) :
    ∃ K : Finset (Finset α), (↑K : Set _) ⊆ F ∧ K.card ≤ (r + 1) ^ (t + 1) ∧
      ∀ D : Finset α, D.card ≤ t → ∃ a ∈ K, Disjoint a D := by
  classical
  induction t generalizing F with
  | zero =>
    obtain ⟨a, ha, _⟩ := hfail ∅ (by simp)
    refine ⟨{a}, by simpa, by simp, ?_⟩
    intro D hD
    have hd : D = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨a, by simp, by simp [hd]⟩
  | succ t ih =>
    obtain ⟨a, ha, _⟩ := hfail ∅ (by simp)
    have hrec (e : α) : ∃ K : Finset (Finset α),
        (↑K : Set _) ⊆ {b | b ∈ F ∧ e ∉ b} ∧ K.card ≤ (r+1)^(t+1) ∧
          ∀ D : Finset α, D.card ≤ t → ∃ b ∈ K, Disjoint b D := by
      apply ih _ (fun b hb ↦ hsize b hb.1)
      intro D hD
      obtain ⟨b, hb, hdis⟩ := hfail (insert e D) ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hD 1))
      exact ⟨b, ⟨hb, fun hem ↦ Finset.disjoint_left.mp hdis hem (Finset.mem_insert_self ..)⟩,
        hdis.mono_right (Finset.subset_insert ..)⟩
    choose K hKF hKsize hKfail using hrec
    refine ⟨insert a (a.biUnion K), ?_, ?_, ?_⟩
    · rintro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha
      · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hb
        exact (hKF e he).1
    · calc
        _ ≤ (a.biUnion K).card + 1 := Finset.card_insert_le ..
        _ ≤ (a.card * (r + 1) ^ (t + 1)) + 1 := by gcongr; exact Finset.card_biUnion_le_card_mul a K _ (fun e _ ↦ hKsize e)
        _ ≤ (r * (r + 1) ^ (t + 1)) + 1 := by gcongr; exact hsize a ha
        _ ≤ (r + 1) ^ (t.succ + 1) := by
          have hd : 0 < (r+1)^(t+1) := by positivity
          rw [pow_succ (r+1) (t+1)]
          nlinarith
    · intro D hD
      by_cases hdis : Disjoint a D
      · exact ⟨a, Finset.mem_insert_self .., hdis⟩
      obtain ⟨e, hea, heD⟩ := Finset.not_disjoint_iff.mp hdis
      have hsmall : (D.erase e).card ≤ t := by rw [Finset.card_erase_of_mem heD]; omega
      obtain ⟨b, hb, hdis'⟩ := hKfail e _ hsmall
      refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, hea, hb⟩), Finset.disjoint_left.mpr ?_⟩
      intro x hx hxd
      have hne : x ≠ e := by rintro rfl; exact (hKF x hb).2 hx
      exact Finset.disjoint_left.mp hdis' hx (Finset.mem_erase.mpr ⟨hne,hxd⟩)

variable {V : Type*}

def NoOdd (G : SimpleGraph V) (r : ℕ) := ∀ v (w : G.Walk v v), w.length ≤ r → Even w.length

lemma length_induced (G : SimpleGraph V) (S : Set V) {x y : V} (w : G.Walk x y) (h : ∀ x∈w.support, x∈S) :
    (w.induce S h).length = w.length := by
  induction w with
  | nil => rfl
  | cons hxy p ih => simp [ih]

/-- A bounded kernel of short odd walks can be tested on the union of their vertex sets. -/
lemma choose_cut (G : SimpleGraph V) (t r : ℕ)
    (h : ∀ S : Finset V, S.card ≤ (r+1)^(t+2) → ∃ D : Finset (Sym2 V), D.card ≤ t ∧
      ((G.deleteEdges (D : Set (Sym2 V))).induce (S : Set V)).Colorable 2) :
    ∃ D : Finset (Sym2 V), D.card ≤ t ∧ NoOdd (G.deleteEdges (D : Set _)) r := by
  classical
  by_contra! hf
  let F : Set (Finset (Sym2 V)) := {b | ∃ (v : V) (w : G.Walk v v),
    ¬ Even w.length ∧ w.length ≤ r ∧ w.edges.toFinset = b}
  have hsz : ∀ b ∈ F, b.card ≤ r := by
    rintro _ ⟨v,w,_,hw,rfl⟩
    exact (List.toFinset_card_le _).trans (w.length_edges ▸ hw)
  have hfail (D : Finset (Sym2 V)) (hd : D.card ≤ t) : ∃ b ∈ F, Disjoint b D := by
    have hn := hf D hd
    simp only [NoOdd, not_forall] at hn
    obtain ⟨v,w,hw,ho⟩ := hn
    let p := w.mapLe (G.deleteEdges_le (D : Set _))
    refine ⟨p.edges.toFinset, ⟨v,p,by simpa [p] using ho,by simpa [p] using hw,rfl⟩,
      Finset.disjoint_left.mpr ?_⟩
    intro e he heD
    have hew : e ∈ w.edges := by simpa [p, Walk.edges_mapLe_eq_edges] using he
    have hc := w.edges_subset_edgeSet hew
    rw [edgeSet_deleteEdges] at hc
    exact hc.2 heD
  obtain ⟨K,hKF,hcard,havo⟩ := hittingKernel r t F hsz hfail
  have hh (b : K) : ∃ (v : V) (w : G.Walk v v), ¬Even w.length ∧ w.length ≤ r ∧ w.edges.toFinset = b := hKF b.property
  choose v w ho hlen hedge using hh
  let S := K.attach.biUnion (fun b ↦ (w b).support.toFinset)
  have hs (b : K) (x : V) (hx : x ∈ (w b).support) : x ∈ S :=
    Finset.mem_biUnion.mpr ⟨b, by simp, by simpa⟩
  have hSc : S.card ≤ (r+1)^(t+2) := by
    calc
      S.card ≤ K.attach.card * (r+1) := Finset.card_biUnion_le_card_mul _ _ _ (fun b _ ↦ by
        simpa only [Walk.length_support] using (List.toFinset_card_le _).trans ((w b).length_support ▸ Nat.add_le_add_right (hlen b) 1))
      _ ≤ ((r+1)^(t+1)) * (r+1) := by rw [Finset.card_attach]; gcongr
      _ = _ := (pow_succ _ _).symm
  obtain ⟨D,hD,hcolor⟩ := h S hSc
  obtain ⟨b,hb,hdis⟩ := havo D hD
  let z : K := ⟨b,hb⟩
  have hav (e : Sym2 V) (he : e ∈ (w z).edges) : e ∉ (D : Set (Sym2 V)) := by
    apply Finset.disjoint_left.mp hdis
    change e ∈ (z : Finset _)
    rw [← hedge z]; simpa using he
  let w' := (w z).toDeleteEdges (D : Set (Sym2 V)) hav
  have hsupport : ∀ x ∈ w'.support, x ∈ (S : Set V) := by
    intro x hx
    apply hs z x; simpa [w', Walk.toDeleteEdges] using hx
  let p := w'.induce (S : Set V) hsupport
  have heven := two_colorable_iff_forall_loop_even.mp hcolor _ p
  apply ho z
  have hlength : p.length = w'.length := length_induced _ _ w' hsupport
  simpa only [hlength, w', Walk.toDeleteEdges, Walk.length_transfer] using heven

variable {V : Type*} {G : SimpleGraph V}

def Close (G : SimpleGraph V) (x y : V) (r : ℕ) := ∃ p : G.Walk x y, p.length ≤ r

def TwoOn (G : SimpleGraph V) (s : Set V) := ∃ c : V → Fin 2,
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → G.Adj x y → c x ≠ c y

lemma Close.refl (v : V) (n : ℕ) : Close G v v n := ⟨.nil, Nat.zero_le _⟩
lemma Close.mono {a b : V} {r r' : ℕ} (h : Close G a b r) (hr : r ≤ r') : Close G a b r' :=
  ⟨h.choose, h.choose_spec.trans hr⟩
lemma Close.trans {a b c : V} {r r' : ℕ} (h : Close G a b r) (k : Close G b c r') : Close G a c (r + r') :=
  ⟨h.choose.append k.choose, by simp [Nat.add_le_add h.choose_spec k.choose_spec]⟩
lemma Close.symm {a b : V} {r : ℕ} (h : Close G a b r) : Close G b a r :=
  ⟨h.choose.reverse, by simpa using h.choose_spec⟩
lemma Close.concat {a b c : V} {r : ℕ} (h : Close G a b r) (he : G.Adj b c) : Close G a c (r+1) :=
  ⟨h.choose.concat he, by simp [h.choose_spec]⟩

lemma twoOn_ball {a : V} {s : Set V} {r R : ℕ} (ho : NoOdd G R) (hr : 2*r+1 ≤ R)
    (hs : ∀ x ∈ s, Close G a x r) : TwoOn G s := by
  classical
  let c (x : V) : Fin 2 := if h : x∈s then Fin.ofNat 2 (hs x h).choose.length else 0
  refine ⟨c, ?_⟩
  intro x hx y hy hxy heq
  let p := (hs x hx).choose
  let q := (hs y hy).choose
  have hp : p.length ≤ r := (hs x hx).choose_spec
  have hq : q.length ≤ r := (hs y hy).choose_spec
  have hsame : p.length % 2 = q.length % 2 := by simpa [c,hx,hy,p,q,Fin.ofNat] using congrArg Fin.val heq
  have hloop := ho a ((p.concat hxy).append q.reverse) (by simp; omega)
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, Nat.even_iff] at hloop
  omega

/-- Merge nearby balls, increasing the radius from `r` to `3*r+1` per merge.
If a ball has no nearby center, it can be colored independently of the rest. -/
lemma twoOn_cover (C : Finset V) {s : Set V} {r R : ℕ} (ho : NoOdd G R)
    (hr : 3^C.card * (2*r+1) ≤ R) (hs : ∀ x ∈ s, ∃ c ∈ C, Close G c x r) : TwoOn G s := by
  classical
  induction C using Finset.induction_on generalizing s r with
  | empty =>
    refine ⟨fun _ ↦ 0, ?_⟩
    intro x hx; simpa using hs x hx
  | @insert a C ha ih =>
    have haC := Finset.card_insert_of_notMem ha
    rw [haC, pow_succ] at hr
    have hsmall : 3^C.card * (2*r+1) ≤ R := by nlinarith
    by_cases hjoin : ∃ b ∈ C, Close G a b (2*r+1)
    · obtain ⟨b,hb,hab⟩ := hjoin
      refine ih (r := 3*r+1) ?_ ?_
      · nlinarith
      · intro x hx; obtain ⟨c,hc,hcx⟩ := hs x hx
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact ⟨b,hb,(hab.symm.trans hcx).mono (by omega)⟩
        · exact ⟨c,hc,hcx.mono (by omega)⟩
    · let t := {x ∈ s | Close G a x r}
      let u := {x ∈ s | ¬Close G a x r}
      have hbase : 2*r+1 ≤ R := by
        have hp : 0 < 3^C.card := by positivity
        exact (Nat.le_mul_of_pos_left _ hp).trans hsmall
      obtain ⟨ct,hct⟩ := twoOn_ball (s := t) ho hbase (fun x hx ↦ hx.2)
      have hu : ∀ x ∈ u, ∃ c ∈ C, Close G c x r := by
        intro x hx; obtain ⟨c,hc,hcx⟩ := hs x hx.1
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact False.elim (hx.2 hcx)
        · exact ⟨c,hc,hcx⟩
      obtain ⟨cu,hcu⟩ := ih hsmall hu
      have no_cross (x y : V) (hx : x∈t) (hy : y∈u) (hxy : G.Adj x y) : False := by
        obtain ⟨c,hc,hcy⟩ := hu y hy
        exact hjoin ⟨c,hc,((hx.2.concat hxy).trans hcy.symm).mono (by omega)⟩
      refine ⟨fun x ↦ if Close G a x r then ct x else cu x, ?_⟩
      intro x hx y hy hxy
      dsimp only
      split_ifs with hx' hy' hy'
      · exact hct ⟨hx,hx'⟩ ⟨hy,hy'⟩ hxy
      · exact (no_cross x y ⟨hx,hx'⟩ ⟨hy,hy'⟩ hxy).elim
      · exact (no_cross y x ⟨hy,hy'⟩ ⟨hx,hx'⟩ hxy.symm).elim
      · exact hcu ⟨hx,hx'⟩ ⟨hy,hy'⟩ hxy

/-- Constants taken large so a radius-r cover argument can use repeated ball merging. -/
def R (i : ℕ) := 3 ^ (2*(i+2)^2) * (2*(i+1)+1)

/-- Following a walk towards a center after the deletion, stop at the near endpoint of
its first deleted edge, which is also a center. -/
lemma cut_cover (G : SimpleGraph V) (D : Finset (Sym2 V)) (C : Finset V)
    (ends_in : ∀ x y, s(x,y) ∈ D → x ∈ C) {a x : V} (ha : a ∈ C) (p : G.Walk x a) :
    ∃ c ∈ C, Close (G.deleteEdges (D : Set _)) c x p.length := by
  induction p with
  | nil => exact ⟨_,ha,.refl _ _⟩
  | @cons x y z hxy p ih =>
    by_cases he : s(x,y) ∈ D
    · exact ⟨x,ends_in x y he,.refl _ _⟩
    · obtain ⟨c,hc,hcy⟩ := ih ha
      have hadj : (G.deleteEdges (D : Set _)).Adj x y := deleteEdges_adj.mpr ⟨hxy,he⟩
      exact ⟨c, hc,hcy.concat hadj.symm⟩

/-- The first-arrival layers from the endpoints of the cuts are two-colorable, and an
edge between distinct layers can only join successive layers. -/
lemma force_four (G : SimpleGraph V) (D : ℕ → Finset (Sym2 V))
    (hD : ∀ i, (D i).card ≤ i) (hO : ∀ i, NoOdd (G.deleteEdges (D i : Set _)) (R i)) :
    G.Colorable 4 := by
  classical
  let X (i : ℕ) := (D i).biUnion Sym2.toFinset
  have hend (i : ℕ) (x y : V) (he : s(x,y) ∈ D i) : x ∈ X i :=
    Finset.mem_biUnion.mpr ⟨s(x,y),he,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩
  have hXc (i : ℕ) : (X i).card ≤ 2*i := by
    calc
      _ ≤ (D i).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ (fun e _ ↦ by simp [Sym2.card_toFinset]; split <;> decide)
      _ ≤ i * 2 := Nat.mul_le_mul_right _ (hD i)
      _ = _ := Nat.mul_comm ..
  let C (i : ℕ) := (Finset.range (i+1)).biUnion X
  have hXC {i j x} (hj : j ≤ i) (hx : x ∈ X j) : x ∈ C i :=
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),hx⟩
  have hCc (i : ℕ) : (C i).card ≤ 2*(i+1)^2 := by
    calc
      _ ≤ (Finset.range (i+1)).card * (2*i) := Finset.card_biUnion_le_card_mul _ _ _ (fun j hj ↦
        (hXc j).trans (Nat.mul_le_mul_left _ (by simpa using hj)))
      _ ≤ _ := by rw [Finset.card_range]; nlinarith
  -- Expand the endpoints of each cut by one step per subsequent level.
  let U (i : ℕ) : Set V := {x | ∃ j ≤ i, ∃ c ∈ X j, Close G c x (i-j)}
  have hmem (i) {x} (hx : x ∈ X i) : x ∈ U i := ⟨i,le_rfl,x,hx,.refl _ _⟩
  have hnext {i x y} (hx : x ∈ U i) (hadj : G.Adj x y) : y ∈ U (i+1) := by
    obtain ⟨j,hj,c,hc,hcx⟩ := hx
    exact ⟨j,by omega,c,hc,(hcx.concat hadj).mono (by omega)⟩
  let A (x : V) := ∃ i, x ∈ U i
  let level (x : V) := if h : A x then Nat.find h else 0
  have hlmem {x} (hx : A x) : x ∈ U (level x) := by simp [level,hx,Nat.find_spec hx]
  have hlmin {x i} (hx : x ∈ U i) : level x ≤ i := by
    have ha : A x := ⟨i,hx⟩
    simpa [level,ha] using Nat.find_min' ha hx
  let L (i : ℕ) : Set V := {x | A x ∧ level x = i}
  have hLbip (i : ℕ) : TwoOn G (L i) := by
    cases i with
    | zero =>
      refine ⟨fun _ ↦ 0, ?_⟩
      intro x hx
      obtain ⟨j,hj,c,hc,_⟩ := hx.2 ▸ hlmem hx.1
      have hj' : j = 0 := by omega
      subst j
      have : X 0 = ∅ := Finset.card_eq_zero.mp (by have h := hXc 0; omega)
      simp_all
    | succ i =>
      -- No edge deleted by the preceding cut touches this level, but its centers
      -- can still be used to cover the level by balls in the cut graph.
      have cov (x : V) (hx : x ∈ L (i+1)) : ∃ c ∈ C (i+1), Close (G.deleteEdges (D i : Set _)) c x (i+1) := by
        obtain ⟨j,hj,c,hc,hcx⟩ := hx.2 ▸ hlmem hx.1
        obtain ⟨p,hp⟩ := hcx
        obtain ⟨b,hb,hbx⟩ := cut_cover G (D i) (C (i+1))
          (fun x y he ↦ hXC (by omega : i ≤ i+1) (hend i x y he)) (hXC hj hc) p.reverse
        exact ⟨b,hb,hbx.mono (by simp; omega)⟩
      have hbudget : 3^(C (i+1)).card * (2*(i+1)+1) ≤ R i := by
        unfold R
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hCc (i+1)))
      obtain ⟨c,hc⟩ := twoOn_cover (C (i+1)) (hO i) hbudget cov
      refine ⟨c, ?_⟩
      intro x hx y hy hadj
      apply hc hx hy (deleteEdges_adj.mpr ⟨hadj,?_⟩)
      intro he
      have hlevel := hlmin (hmem i (hend i x y he))
      rw [hx.2] at hlevel
      omega
  -- Unreached vertices survive every cut and therefore contain no odd closed walk.
  let S : Set V := {x | ¬ A x}
  have hSun (i : ℕ) : G.induce S →g G.deleteEdges (D i : Set _) :=
    ⟨Subtype.val,fun {x y} hxy ↦ deleteEdges_adj.mpr ⟨hxy,fun he ↦ x.property ⟨i,hmem i (hend i x y he)⟩⟩⟩
  have hS : (G.induce S).Colorable 2 := by
    apply two_colorable_iff_forall_loop_even.mpr
    intro x w
    have hrp : 0 < 3 ^ (2*(w.length+2)^2) := by positivity
    have hlen : w.length ≤ R w.length := (by
      unfold R
      exact le_trans (by omega : w.length ≤ 2*(w.length+1)+1) (Nat.le_mul_of_pos_left _ hrp))
    have he := hO w.length _ (w.map (hSun w.length)) (by simpa using hlen)
    simpa using he
  choose c hc using hLbip
  let col (x : V) : Fin 2 × Fin 2 := (Fin.ofNat 2 (level x), if hx : A x then c (level x) x else hS.some ⟨x,hx⟩)
  let cp : G.Coloring (Fin 2 × Fin 2) := Coloring.mk col (by
    intro x y hadj heq
    have ha {u v : V} (h : A u) (hadj : G.Adj u v) : A v := by
      obtain ⟨i,hi⟩ := h
      exact ⟨i+1,hnext hi hadj⟩
    have he2 := congrArg Prod.snd heq
    by_cases hx : A x
    · have hy := ha hx hadj
      have h₁ := hlmin (hnext (hlmem hx) hadj)
      have h₂ := hlmin (hnext (hlmem hy) hadj.symm)
      have he1 : level x % 2 = level y % 2 := congrArg (fun t : Fin 2 × Fin 2 ↦ t.1.val) heq
      have heq' : level x = level y := by omega
      exact hc (level x) ⟨hx,rfl⟩ ⟨hy,heq'.symm⟩ hadj (by simpa [col,hx,hy,← heq'] using he2)
    · have hy : ¬ A y := fun hy ↦ hx (ha hy hadj.symm)
      exact hS.some.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hadj) (by simpa [col,hx,hy] using he2))
  simpa using cp.colorable

def bound (i : ℕ) := (R i + 1) ^ (i+2)
lemma existsBound (n : ℕ) : ∃ i, n ≤ bound i := by
  refine ⟨n,?_⟩
  have hp : 0 < 3 ^ (2*(n+2)^2) := by positivity
  have hr : n ≤ R n := by
    unfold R
    exact le_trans (by omega : n ≤ 2*(n+1)+1) (Nat.le_mul_of_pos_left _ hp)
  exact (hr.trans (Nat.le_succ _)).trans (Nat.le_pow (by omega))

/-- Spend at most `i` deletions on any set of at most `bound i` vertices. -/
noncomputable def budget (n : ℕ) := Nat.find (existsBound n)
lemma budget_le {n i} (h : n ≤ bound i) : budget n ≤ i := Nat.find_min' _ h
lemma le_budget_bound (n : ℕ) : n ≤ bound (budget n) := Nat.find_spec (existsBound n)
lemma budget_diverges : Tendsto budget atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(Finset.range b).sup bound + 1, ?_⟩
  intro n hn
  by_contra! h
  have hle : bound (budget n) ≤ (Finset.range b).sup bound :=
    Finset.le_sup (f := bound) (Finset.mem_range.mpr h)
  have := le_budget_bound n
  omega

end Erdos74Layering

import FormalConjecturesUtil

/-!
# A local edge-deletion bound that forces four-colorability

For a suitable divergent function `slowF`, the hypothesis `LocalCuts G slowF` yields
at each scale `i` a set of at most `i` edges hitting all short odd closed walks.
Indeed, failure of such a hitting set has a bounded-size witness (`hit_kernel`).
We use increasing neighborhoods of the endpoints of the hitting sets to partition
the graph into bipartite shells, with edges only within or between consecutive shells.
The part not reached by any neighborhood is also bipartite.
-/

open Filter SimpleGraph
open scoped Finset

namespace Erdos74.Obstruction

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite set has a two-coloring that is proper except on a bounded set of edges. -/
def LocalCuts (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ S : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧
    ∃ c : V → Fin 2, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → s(x,y) ∉ D → c x ≠ c y

noncomputable def ends (T : Finset (Sym2 V)) : Finset V := by classical exact T.biUnion Sym2.toFinset

lemma end_mem {T : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ T) {x : V} (hx : x ∈ e) : x ∈ ends T := by
  classical exact Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hx⟩

lemma card_ends_le (T : Finset (Sym2 V)) : (ends T).card ≤ 2*T.card := by
  classical
  calc (ends T).card ≤ ∑ e ∈ T, e.toFinset.card := Finset.card_biUnion_le
       _ ≤ ∑ _e ∈ T, 2 := Finset.sum_le_sum fun e _ ↦ by rw [Sym2.card_toFinset]; split <;> omega
       _ = 2*T.card := by simp [Nat.mul_comm]

/-- A family of sets has a hitting set with at most `k` points. -/
def Hittable {α : Type*} (P : Finset α → Prop) (k : ℕ) : Prop :=
  ∃ d : Finset α, d.card ≤ k ∧ ∀ s, P s → ∃ e ∈ s, e ∈ d

/-- If a rank-`l` family is not `k`-hittable, a witness uses only boundedly many points. -/
lemma hit_kernel {α : Type*} (k l : ℕ) (P : Finset α → Prop)
    (hsize : ∀ s, P s → s.card ≤ l) (h : ¬ Hittable P k) :
    ∃ T : Finset α, T.card ≤ (l+1)^(k+1) ∧ ¬ Hittable (fun s ↦ P s ∧ s ⊆ T) k := by
  classical
  have some_of_bad {Q : Finset α → Prop} {j : ℕ} (hh : ¬ Hittable Q j) : ∃ s, Q s := by
    by_contra! hn
    exact hh ⟨∅, by simp, by simp [hn]⟩
  induction k generalizing P with
  | zero =>
    obtain ⟨s, hs⟩ := some_of_bad h
    have hsl := hsize s hs
    refine ⟨s, by simpa using hsl.trans (Nat.le_succ _), ?_⟩
    rintro ⟨d, hd, hds⟩
    obtain ⟨e, _, he⟩ := hds s ⟨hs, Finset.Subset.rfl⟩
    simp [Finset.card_eq_zero.mp (by omega : d.card = 0)] at he
  | succ k ih =>
    obtain ⟨s, hs⟩ := some_of_bad h
    have hsl := hsize s hs
    have hbranch (e : s) : ¬ Hittable (fun t ↦ P t ∧ (e:α) ∉ t) k := by
      rintro ⟨d, hd, hh⟩
      apply h
      refine ⟨insert (e:α) d, (Finset.card_insert_le ..).trans (by omega), ?_⟩
      intro t ht
      by_cases he : (e:α) ∈ t
      · exact ⟨e, he, by simp⟩
      · obtain ⟨x, hx, hx'⟩ := hh t ⟨ht, he⟩
        exact ⟨x, hx, Finset.mem_insert_of_mem hx'⟩
    have branches (e : s) : ∃ T : Finset α, T.card ≤ (l+1)^(k+1) ∧
        ¬ Hittable (fun t ↦ (P t ∧ (e:α) ∉ t) ∧ t ⊆ T) k := by
      -- Apply the induction hypothesis to the family of constraints avoiding e.
      apply ih (P := fun t ↦ P t ∧ (e:α) ∉ t) ?_ (hbranch e)
      intro t ht; exact hsize t ht.1
    choose T hT hbad using branches
    let U := s ∪ s.attach.biUnion T
    refine ⟨U, ?_, ?_⟩
    · calc U.card ≤ s.card + (s.attach.biUnion T).card := Finset.card_union_le ..
           _ ≤ s.card + ∑ i ∈ s.attach, (T i).card := Nat.add_le_add_left Finset.card_biUnion_le _
           _ ≤ s.card + ∑ _i ∈ s.attach, (l+1)^(k+1) := by gcongr; apply hT
           _ = s.card + s.card * (l+1)^(k+1) := by simp
           _ ≤ (l+1)^(k+1+1) := by
             rw [pow_succ (l+1) (k+1)]
             have hh : l+1 ≤ (l+1)^(k+1) := by
               simpa using (Nat.pow_le_pow_right (n := l+1) (by omega) (by omega : 1 ≤ k+1))
             nlinarith [Nat.mul_le_mul_right ((l+1)^(k+1)) hsl]
    · rintro ⟨d, hd, hh⟩
      obtain ⟨e, he, hed⟩ := hh s ⟨hs, Finset.subset_union_left⟩
      apply hbad ⟨e,he⟩
      refine ⟨d.erase e, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hed]; omega
      intro t ht
      have htU : t ⊆ U := ht.2.trans ((Finset.subset_biUnion_of_mem T (Finset.mem_attach _ ⟨e, he⟩)).trans Finset.subset_union_right)
      obtain ⟨x, hxt, hxd⟩ := hh t ⟨ht.1.1, htU⟩
      exact ⟨x, hxt, Finset.mem_erase.mpr ⟨fun heq ↦ ht.1.2 (heq ▸ hxt), hxd⟩⟩

def Near (H : SimpleGraph V) (r : ℕ) (x y : V) : Prop := ∃ w : H.Walk x y, w.length ≤ r

def ShortEven (H : SimpleGraph V) (L : ℕ) : Prop := ∀ u (w : H.Walk u u), w.length ≤ L → Even w.length

def TwoOn (H : SimpleGraph V) (S : Set V) : Prop :=
  ∃ c : V → Fin 2, ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → c x ≠ c y
/-- If all sufficiently short closed walks are even, any set covered by these balls
is bipartite. Merge close centers until different balls have no edges between them. -/
lemma color_cover {H : SimpleGraph V} (C : Finset V) (r : ℕ) (S : Set V)
    (covered : ∀ x ∈ S, ∃ a ∈ C, Near H r a x)
    (short : ShortEven H (3^C.card*(2*r+1))) : TwoOn H S := by
  classical
  induction hC : C.card using Nat.strong_induction_on generalizing C r with
  | h k ih =>
    by_cases pair : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ Near H (2*r+1) a b
    · obtain ⟨a, ha, b, hb, hab, w, hw⟩ := pair
      let D := C.erase b
      have haD : a ∈ D := Finset.mem_erase.mpr ⟨hab,ha⟩
      have hd : D.card + 1 = k := by simpa [D, ← hC] using Finset.card_erase_add_one hb
      apply ih D.card (by omega) D (3*r+1) ?_ ?_ rfl
      · intro x hx
        obtain ⟨v, hv, q, hq⟩ := covered x hx
        by_cases he : v = b
        · subst v; exact ⟨a, haD, w.append q, by simp; omega⟩
        · exact ⟨v, Finset.mem_erase.mpr ⟨he,hv⟩, q, by omega⟩
      · convert short using 1
        rw [hC, ← hd, pow_succ]; ring
    · by_cases sne : S.Nonempty
      · choose a ha hw using covered
        let anc (x : S) := a x x.prop
        let walk (x : S) : H.Walk (anc x) x := (hw x x.prop).choose
        have len (x : S) : (walk x).length ≤ r := (hw x x.prop).choose_spec
        let c (v : V) : Fin 2 := if hv : v ∈ S then Fin.ofNat 2 (walk ⟨v,hv⟩).length else 0
        refine ⟨c, ?_⟩
        intro x hx y hy hxy he
        let u : S := ⟨x,hx⟩
        let v : S := ⟨y,hy⟩
        let p := ((walk u).concat hxy).append (walk v).reverse
        have lp : p.length = (walk u).length + 1 + (walk v).length := by simp [p]
        have hc : anc u = anc v := by
          by_contra hn
          exact pair ⟨_, ha x hx, _, ha y hy, hn, p, by rw [lp]; have := len u; have := len v; omega⟩
        let q := p.copy rfl hc.symm
        have hq : Even q.length := short _ q (by
          rw [Walk.length_copy,lp]
          have hh : 1 ≤ 3 ^ C.card := Nat.one_le_pow _ _ (by decide)
          have := len u; have := len v
          nlinarith [Nat.mul_le_mul_right (2*r+1) hh])
        have he' : (walk u).length % 2 = (walk v).length % 2 := by
          simpa [c, hx, hy, u, v, Fin.ofNat] using congrArg Fin.val he
        rw [Walk.length_copy, lp, Nat.even_iff] at hq
        omega
      · exact ⟨fun _ ↦ 0, fun x hx ↦ (sne ⟨x,hx⟩).elim⟩

private lemma parity_of_walk {x y : V} (w : G.Walk x y) (c : V → Fin 2)
    (h : ∀ a b, s(a,b) ∈ w.edges → c a ≠ c b) : (c x + w.length : ℕ) % 2 = (c y).val := by
  induction w with
  | nil => simp [Nat.mod_eq_of_lt (c _).isLt]
  | @cons x z y h₁ q ih =>
    have hx := h x z (by simp)
    have hval : (c x).val ≠ (c z).val := fun e ↦ hx (Fin.ext e)
    have hz := ih fun a b hab ↦ h a b (by simp [hab])
    have := (c x).isLt; have := (c z).isLt
    rw [Walk.length_cons]
    omega

/-- A universal bounded edge-deletion set eliminating all short odd closed walks. -/
lemma small_deletion {f : ℕ → ℕ} (bound : LocalCuts G f)
    (k L : ℕ) (slow : ∀ n ≤ 2*(L+1)^(k+1), f n ≤ k) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ShortEven (G.deleteEdges (↑D : Set _)) L := by
  classical
  let P (s : Finset (Sym2 V)) := ∃ (x : V) (w : G.Walk x x), ¬Even w.length ∧ w.length ≤ L ∧ w.edges.toFinset = s
  have hsize : ∀ s, P s → s.card ≤ L := by
    rintro s ⟨x, w, _, hL, rfl⟩
    simpa using (List.toFinset_card_le w.edges).trans (by simpa using hL : w.edges.length ≤ L)
  have hh : Hittable P k := by
    by_contra hyp
    obtain ⟨T, hT, bad⟩ := hit_kernel k L P hsize hyp
    obtain ⟨D, hD, c, hc⟩ := bound (ends T)
    apply bad
    refine ⟨D, hD.trans <| slow _ ((card_ends_le T).trans (Nat.mul_le_mul_left 2 hT)), ?_⟩
    rintro s ⟨⟨x,w,ho,hL,rfl⟩, hsub⟩
    by_contra! hn
    have p := parity_of_walk w c (by
      intro a b e
      have he : s(a,b) ∈ w.edges.toFinset := List.mem_toFinset.mpr e
      exact hc a (end_mem (hsub he) (Sym2.mem_mk_left _ _)) b
        (end_mem (hsub he) (Sym2.mem_mk_right _ _)) (w.adj_of_mem_edges e) (hn _ he))
    exact ho (Nat.even_iff.mpr (by have := (c x).isLt; omega))
  obtain ⟨D, hD, hits⟩ := hh
  refine ⟨D,hD,?_⟩
  intro x w hL
  by_contra odd
  let q := w.transfer G (fun e he ↦ (edgeSet_mono (G.deleteEdges_le _)) (w.edges_subset_edgeSet he))
  have hq : P w.edges.toFinset := ⟨x,q,by simpa [q] using odd, by simpa [q] using hL, by simp [q]⟩
  obtain ⟨e,he,heD⟩ := hits _ hq
  have hmem := w.edges_subset_edgeSet (List.mem_toFinset.mp he)
  induction e using Sym2.inductionOn with
  | _ u v => exact (deleteEdges_adj.mp hmem).2 heD

/-- The odd-walk length threshold at scale `i`. -/
def L (i : ℕ) := 3^(2*(i+2)^2) * (2*(i+1)+1)

/-- The size threshold for a local obstruction to hitting all these walks with `i` edges. -/
def M (i : ℕ) := max i (2*(L i+1)^(i+1))

private theorem exists_scale (n : ℕ) : ∃ i, n ≤ M i := ⟨n, le_max_left _ _⟩
noncomputable def slowF (n : ℕ) := Nat.find (exists_scale n)

lemma slow_prop (k n : ℕ) (h : n ≤ 2*(L k+1)^(k+1)) : slowF n ≤ k :=
  Nat.find_min' (exists_scale n) (h.trans (le_max_right ..))

lemma tends_slow : Tendsto slowF atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  refine ⟨(∑ j ∈ Finset.range k, M j)+1, ?_⟩
  intro n hn
  by_contra! hk
  have h1 : M (slowF n) ≤ ∑ j ∈ Finset.range k, M j :=
    Finset.single_le_sum (f := M) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)
  have h2 : n ≤ M (slowF n) := Nat.find_spec (exists_scale n)
  omega

/-- A ball about centers containing every endpoint of the deleted edges is unchanged by deletion. -/
lemma near_reset {D : Finset (Sym2 V)} {C : Finset V} (he : ends D ⊆ C)
    {x y : V} (p : G.Walk x y) (hx : x ∈ C) : ∃ a ∈ C, Near (G.deleteEdges (↑D : Set _)) p.length a y := by
  classical
  induction p using Walk.concatRec with
  | Hnil => exact ⟨_, hx, Walk.nil, le_rfl⟩
  | @Hconcat x z y q hzy ih =>
    by_cases hdel : s(z,y) ∈ D
    · exact ⟨y, he (end_mem hdel (Sym2.mem_mk_right _ _)), Walk.nil, Nat.zero_le _⟩
    · obtain ⟨a,ha,w,hw⟩ := ih hx
      exact ⟨a, ha, w.concat (deleteEdges_adj.mpr ⟨hzy,hdel⟩), by simp; omega⟩

noncomputable def centers (D : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V := by
  classical exact (Finset.range (i+1)).biUnion (fun j ↦ ends (D j))

lemma ends_sub_centers (D : ℕ → Finset (Sym2 V)) {i j : ℕ} (h : j ≤ i) : ends (D j) ⊆ centers D i := by
  classical
  unfold centers
  exact Finset.subset_biUnion_of_mem (fun j ↦ ends (D j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

lemma le_centers (D : ℕ → Finset (Sym2 V)) (i : ℕ) : centers D i ⊆ centers D (i+1) := by
  classical
  intro x hx
  obtain ⟨j,hj,hx'⟩ := Finset.mem_biUnion.mp (show x ∈ (Finset.range (i+1)).biUnion (fun j ↦ ends (D j)) from hx)
  exact ends_sub_centers D (Finset.mem_range.mp hj).le hx'

lemma card_centers (D : ℕ → Finset (Sym2 V)) (hD : ∀ i, (D i).card ≤ i) (i : ℕ) :
    (centers D i).card ≤ 2 * (i+1)^2 := by
  classical
  calc (centers D i).card ≤ ∑ j ∈ Finset.range (i+1), (ends (D j)).card := Finset.card_biUnion_le
       _ ≤ ∑ _j ∈ Finset.range (i+1), 2*(i+1) := by
         apply Finset.sum_le_sum; intro j hj
         exact (card_ends_le (D j)).trans (Nat.mul_le_mul_left 2 ((hD j).trans (Finset.mem_range.mp hj).le))
       _ = 2*(i+1)^2 := by simp; ring

def region (G : SimpleGraph V) (D : ℕ → Finset (Sym2 V)) (i : ℕ) : Set V :=
  {x | ∃ a ∈ centers D i, Near G i a x}

lemma in_region {D : ℕ → Finset (Sym2 V)} (i : ℕ) {x : V} (hx : x ∈ ends (D i)) : x ∈ region G D i :=
  ⟨x, ends_sub_centers D le_rfl hx, Walk.nil, Nat.zero_le _⟩

lemma region_step {D : ℕ → Finset (Sym2 V)} {i : ℕ} {x y : V} (hx : x ∈ region G D i) (hxy : G.Adj x y) : y ∈ region G D (i+1) := by
  obtain ⟨a, ha, p, hp⟩ := hx
  exact ⟨a, le_centers D i ha, p.concat hxy, by simp; omega⟩

lemma outside_edge {D : ℕ → Finset (Sym2 V)} {i : ℕ} {x y : V} (hx : x ∉ region G D i) (hxy : G.Adj x y) :
    (G.deleteEdges (↑(D i) : Set _)).Adj x y := by
  apply deleteEdges_adj.mpr
  exact ⟨hxy, fun he ↦ hx (in_region i (end_mem he (Sym2.mem_mk_left x y)))⟩
/-- Each first-appearance level of the regions has a proper two-coloring. -/
lemma two_level {D : ℕ → Finset (Sym2 V)} (hD : ∀ i, (D i).card ≤ i)
    (hEven : ∀ i, ShortEven (G.deleteEdges (↑(D i) : Set _)) (L i)) (i : ℕ) :
    TwoOn G {x | x ∈ region G D (i+1) ∧ ∀ j < i, x ∉ region G D (j+1)} := by
  classical
  let S : Set V := {x | x ∈ region G D (i+1) ∧ ∀ j < i, x ∉ region G D (j+1)}
  have outside (x : V) (hx : x ∈ S) : x ∉ region G D i := by
    rcases i with _|i
    · have hempty : D 0 = ∅ := Finset.card_eq_zero.mp (by have := hD 0; omega)
      have hc : centers D 0 = ∅ := by simp [centers, ends, hempty]
      rintro ⟨a,ha,_⟩; simp [hc] at ha
    · exact hx.2 i (by omega)
  let H := G.deleteEdges (↑(D i) : Set _)
  obtain ⟨c,hc⟩ := color_cover (H := H) (centers D (i+1)) (i+1) S (by
    intro x hx
    obtain ⟨a,ha,w,hw⟩ := hx.1
    obtain ⟨b,hb,p,hp⟩ := near_reset (D := D i) (ends_sub_centers D (Nat.le_succ i)) w ha
    exact ⟨b,hb,p,hp.trans hw⟩) (by
    intro v w hw
    apply hEven i v w
    apply hw.trans
    unfold L
    gcongr <;> first | decide | exact card_centers D hD (i+1))
  exact ⟨c, fun x hx y hy hxy ↦ hc x hx y hy (outside_edge (outside x hx) hxy)⟩

lemma bipart_rest {D : ℕ → Finset (Sym2 V)}
    (hEven : ∀ i, ShortEven (G.deleteEdges (↑(D i) : Set _)) (L i)) :
    (G.induce {x | ¬∃ i, x ∈ region G D (i+1)}).Colorable 2 := by
  classical
  let S : Set V := {x | ¬∃ i, x ∈ region G D (i+1)}
  apply two_colorable_iff_forall_loop_even.mpr
  intro u w
  let i := w.length+1
  let h : G.induce S →g G.deleteEdges (↑(D i) : Set _) :=
    ⟨Subtype.val, fun {x y} hxy ↦ outside_edge (fun hr ↦ x.prop ⟨w.length,hr⟩) hxy⟩
  have hen := hEven i _ (w.map h) (by
    rw [Walk.length_map]
    unfold L
    have h1 : 1 ≤ 3^(2*(i+2)^2) := Nat.one_le_pow _ _ (by decide)
    have h2 : w.length ≤ i := Nat.le_succ _
    nlinarith [Nat.mul_le_mul_right (2*(i+1)+1) h1])
  simpa using hen

/-- If edges increase the region index by at most one, two palettes suffice for all the levels. -/
lemma glue_levels (U : ℕ → Set V)
    (step : ∀ i x y, x ∈ U i → G.Adj x y → y ∈ U (i+1))
    (layers : ∀ i, TwoOn G {x | x ∈ U i ∧ ∀ j < i, x ∉ U j})
    (hrest : (G.induce {x | ¬ ∃ i, x ∈ U i}).Colorable 2) : G.Colorable 4 := by
  classical
  choose c hc using layers
  obtain ⟨cr⟩ := hrest
  let f (x : V) : Fin 2 × Fin 2 := if hx : ∃ i, x ∈ U i then
      (Fin.ofNat 2 (Nat.find hx), c (Nat.find hx) x) else (0, cr ⟨x,hx⟩)
  suffices h : ∀ {x y}, G.Adj x y → f x ≠ f y by
    simpa using (Coloring.mk f h).colorable
  intro x y hxy heq
  by_cases hx : ∃ i, x ∈ U i
  · have hxu := Nat.find_spec hx
    have hy' := step _ x y hxu hxy
    have hy : ∃ i, y ∈ U i := ⟨_,hy'⟩
    have hyu := Nat.find_spec hy
    have hx' := step _ y x hyu hxy.symm
    have h1 := Nat.find_min' hy hy'
    have h2 := Nat.find_min' hx hx'
    have hcol : (Nat.find hx)%2 = (Nat.find hy)%2 := by
      simpa [f,hx,hy,Fin.ofNat] using congrArg (fun p : Fin 2 × Fin 2 ↦ p.1.val) heq
    have hidx : Nat.find hx = Nat.find hy := by omega
    apply hc (Nat.find hx) x ⟨hxu,fun _ hj ↦ Nat.find_min hx hj⟩ y ?_ hxy
    · simpa [f,hx,hy,hidx] using congrArg Prod.snd heq
    · rw [hidx]; exact ⟨hyu,fun _ hj ↦ Nat.find_min hy hj⟩
  · have hy : ¬∃ i, y ∈ U i := by
      rintro ⟨i,hi⟩; exact hx ⟨_,step i y x hi hxy.symm⟩
    apply cr.valid (show (G.induce {x | ¬ ∃ i, x ∈ U i}).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
    simpa [f,hx,hy] using congrArg Prod.snd heq

/-- A single, explicit, divergent function for which all such graphs are 4-colorable. -/
theorem four_colorable (G : SimpleGraph V)
    (bound : LocalCuts G slowF) : G.Colorable 4 := by
  classical
  choose D hD hEven using fun i ↦ small_deletion bound i (L i) (slow_prop i)
  exact glue_levels (fun i ↦ region G D (i+1)) (fun i x y hx hxy ↦ region_step hx hxy)
    (two_level hD hEven) (bipart_rest hEven)

end Erdos74.Obstruction

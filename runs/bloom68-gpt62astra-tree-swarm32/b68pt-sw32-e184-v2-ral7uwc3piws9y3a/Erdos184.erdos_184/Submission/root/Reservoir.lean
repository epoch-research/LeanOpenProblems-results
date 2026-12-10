import FormalConjecturesUtil

/-!
# A reservoir of vertices for short paths

The deterministic layered-neighbourhood part of the Conlon–Fox–Sudakov routing argument.
In a cut-dense graph on `n` vertices, at most `n²` subsets of size at least `n / (4D²)`
control routing through a reservoir, where `1 / D` is a lower bound for the cut densities.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos184.Reservoir

variable {V : Type*} [Fintype V]

/-- Reciprocal lower bound on the density of all cuts. -/
def CutDense (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ X : Finset V, X.card * Xᶜ.card ≤ D * (G.interedges Xᶜ X).card

/-- Neighbours of `v` in the set `T`. -/
noncomputable def nbr (G : SimpleGraph V) (v : V) (T : Finset V) := T.filter (G.Adj v)

omit [Fintype V] in
lemma interedges_count (G : SimpleGraph V) (S T : Finset V) :
    (G.interedges S T).card = ∑ v ∈ S, (nbr G v T).card := by
  classical
  rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion, Finset.card_biUnion]
  · simp [nbr]
  · intro a ha b hb hne
    simp only [Finset.disjoint_left, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists]
    grind

/-- Outside `S`, add each vertex with at least `|S|/(2D)` neighbours already in `S`. -/
noncomputable def newly (G : SimpleGraph V) (D : ℕ) (S : Finset V) :=
  Sᶜ.filter fun v ↦ S.card ≤ 2*D*(nbr G v S).card

noncomputable def step (G : SimpleGraph V) (D : ℕ) (S : Finset V) := S ∪ newly G D S

lemma step_card (G : SimpleGraph V) (D : ℕ) (S : Finset V) :
    (step G D S).card = S.card + (newly G D S).card := by
  classical
  exact Finset.card_union_of_disjoint (by simp [newly, Finset.disjoint_left]; tauto)

lemma newly_bound {G : SimpleGraph V} {D : ℕ} (hcut : CutDense G D) {S : Finset V} (hs : S.Nonempty) :
    Sᶜ.card ≤ 2*D*(newly G D S).card := by
  classical
  let P := fun v ↦ S.card ≤ 2*D*(nbr G v S).card
  let good := newly G D S
  let bad := Sᶜ.filter (fun v ↦ ¬P v)
  have h1 := hcut S
  rw [interedges_count] at h1
  have sumBound : 2*D * (∑ v ∈ Sᶜ, (nbr G v S).card) ≤
      good.card * (2*D*S.card) + bad.card * S.card := by
    rw [Finset.mul_sum, ← Sᶜ.sum_filter_add_sum_filter_not P]
    gcongr
    · calc
        _ ≤ ∑ v ∈ good, 2*D*S.card := Finset.sum_le_sum fun v _ ↦
          Nat.mul_le_mul_left _ (Finset.card_filter_le ..)
        _ = _ := by simp
    · calc
        _ ≤ ∑ v ∈ bad, S.card := Finset.sum_le_sum fun v hv ↦
          le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hv).2)
        _ = _ := by simp
  have cbad : bad.card ≤ Sᶜ.card := Finset.card_filter_le ..
  apply Nat.le_of_mul_le_mul_left (c:=S.card) _ hs.card_pos
  dsimp only [good] at sumBound
  nlinarith [Nat.mul_le_mul_right S.card cbad]

lemma singleton_degree {G : SimpleGraph V} {D : ℕ} (hcut : CutDense G D) (z : V) :
    Fintype.card V - 1 ≤ D * (nbr G z univ).card := by
  classical
  have h := hcut {z}
  have : Std.Symm G.Adj := ⟨fun _ _ h ↦ h.symm⟩
  have hcard : (G.interedges {z}ᶜ {z}).card = (nbr G z univ).card := by
    rw [SimpleGraph.interedges, Rel.card_interedges_comm, ← SimpleGraph.interedges, interedges_count]
    simp only [Finset.sum_singleton]
    congr 1
    ext x
    simp only [nbr, Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton, Finset.mem_univ, true_and]
    exact and_iff_right_of_imp (fun h ↦ h.ne.symm)
  simpa only [hcard, Finset.card_singleton, one_mul, Finset.card_compl] using h

lemma step_gain {G : SimpleGraph V} {D : ℕ} (hd : 0 < D) (hcut : CutDense G D)
    {S : Finset V} (hs : S.Nonempty) (hinc : step G D S ≠ univ) :
    Fintype.card V ≤ 4*D^2 * (newly G D S).card := by
  classical
  have hz' : ∃ z, z ∉ step G D S := by
    by_contra! h
    exact hinc (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨z,hz⟩ := hz'
  have hzS : z ∈ Sᶜ := by simpa [step] using (fun h : z ∈ S ↦ hz (Finset.mem_union_left _ h))
  have hzbad : 2*D*(nbr G z S).card < S.card := by
    apply Nat.lt_of_not_ge
    intro h
    exact hz (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzS,h⟩))
  have hsub : nbr G z univ ⊆ nbr G z S ∪ Sᶜ.erase z := by
    intro v hv
    have hadj : G.Adj z v := (Finset.mem_filter.mp hv).2
    by_cases hvS : v ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvS,hadj⟩)
    · exact Finset.mem_union_right _ (by simp [hadj.ne.symm, hvS])
  have hdeg := singleton_degree hcut z
  have hineq := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  have hrem := Finset.card_erase_add_one hzS
  have hN : Fintype.card V = Fintype.card V - 1 + 1 := by
    have : Nonempty V := ⟨z⟩
    have := Fintype.card_pos (α:=V)
    omega
  have h1 : Fintype.card V ≤ 2*D*Sᶜ.card := by
    nlinarith [Nat.mul_le_mul_left D hineq, Finset.card_le_univ S]
  calc
    Fintype.card V ≤ 2*D*Sᶜ.card := h1
    _ ≤ 2*D*(2*D*(newly G D S).card) := Nat.mul_le_mul_left _ (newly_bound hcut hs)
    _ = _ := by ring

private noncomputable def layer (G : SimpleGraph V) (D : ℕ) (x : V) : ℕ → Finset V
  | 0 => {x}
  | k+1 => step G D (layer G D x k)

private lemma layer_succ {G : SimpleGraph V} {D : ℕ} {x : V} (k : ℕ) :
    layer G D x k ⊆ layer G D x (k+1) := Finset.subset_union_left

private lemma layer_mono (G : SimpleGraph V) (D : ℕ) (x : V) : Monotone (layer G D x) :=
  monotone_nat_of_le_succ (fun i ↦ layer_succ i)

private lemma layer_nonempty (G : SimpleGraph V) (D : ℕ) (x : V) (i : ℕ) :
    (layer G D x i).Nonempty := by
  apply Finset.Nonempty.mono (layer_mono G D x (Nat.zero_le i))
  exact Finset.singleton_nonempty _

private lemma layer_full {G : SimpleGraph V} {D : ℕ} (hd : 0 < D) (hcut : CutDense G D)
    (x : V) : layer G D x (4*D^2) = univ := by
  classical
  let n := Fintype.card V
  let L := layer G D x
  let k := 4*D^2
  by_contra hf
  have hk : ∀ i ≤ k, L i ≠ univ := by
    intro i hi he
    have := layer_mono G D x hi
    apply hf (Finset.univ_subset_iff.mp (he ▸ this))
  have hg : ∀ i ≤ k, n*i + k ≤ k*(L i).card := by
    intro i
    induction i with
    | zero => simp [L,layer]
    | succ i ih =>
      intro hi
      have gain := step_gain hd hcut (layer_nonempty G D x i) (hk (i+1) hi)
      have prev := ih (by omega)
      change n ≤ k * (newly G D (L i)).card at gain
      change _ ≤ k*(step G D (L i)).card
      rw [step_card]
      simp only [Nat.mul_add, Nat.mul_succ]
      omega
  have hb := hg k le_rfl
  have hend := Nat.mul_le_mul_left k (Finset.card_le_univ (L k))
  change k*(L k).card ≤ k*n at hend
  have hkp : k > 0 := by dsimp [k]; positivity
  rw [Nat.mul_comm k n] at hend
  omega

private lemma first_layer_big {G : SimpleGraph V} {D : ℕ} (hd : 0 < D) (hcut : CutDense G D)
    (x : V) : Fintype.card V ≤ 2*D*(layer G D x 1).card := by
  have h := newly_bound hcut (Finset.singleton_nonempty x)
  rw [Finset.card_compl, Finset.card_singleton] at h
  change _ ≤ 2*D*(step G D {x}).card
  rw [step_card, Finset.card_singleton, Nat.mul_add, Nat.mul_one]
  omega

/-- Each root gives a bounded integral rank whose strictly lower neighbours constitute a large
set, except for the root itself and for its immediate neighbours of rank one. -/
lemma ranks {G : SimpleGraph V} {D : ℕ} (hd : 0 < D) (hcut : CutDense G D) (x : V) :
    ∃ r : V → ℕ, (∀ v, r v ≤ 4*D^2) ∧ (∀ v, r v = 0 → v=x) ∧
      (∀ v, r v = 1 → G.Adj v x) ∧
      ∀ v, 2 ≤ r v → Fintype.card V ≤ 4*D^2*(nbr G v (univ.filter (fun z ↦ r z < r v))).card := by
  classical
  let L := layer G D x
  have hmax : L (4*D^2) = univ := layer_full hd hcut x
  have hex (v : V) : ∃ i, v ∈ L i := ⟨4*D^2, by simp [hmax]⟩
  let r := fun v ↦ Nat.find (hex v)
  have hmin {v : V} {i : ℕ} (h : v∈ L i) : r v ≤ i := Nat.find_min' (hex v) h
  have hspec (v : V) : v ∈ L (r v) := Nat.find_spec (hex v)
  have hnew (v : V) (i : ℕ) (hi : r v = i+1) : v ∈ newly G D (L i) := by
    have hm : v ∈ L (i+1) := hi ▸ hspec v
    exact (Finset.mem_union.mp hm).resolve_left fun h ↦ by have := hmin h; omega
  refine ⟨r, fun v ↦ hmin (hmax ▸ mem_univ v), ?_, ?_, ?_⟩
  · intro v hv
    have h : v ∈ L 0 := hv ▸ hspec v
    exact Finset.mem_singleton.mp h
  · intro v hv
    have h := (Finset.mem_filter.mp (hnew v 0 hv)).2
    change ({x} : Finset V).card ≤ 2*D*(nbr G v {x}).card at h
    by_contra hn
    have h0 : nbr G v {x} = ∅ := by ext z; simp [nbr]; aesop
    simp [h0] at h
  · intro v hv
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r v ≠ 0)
    have hn := (Finset.mem_filter.mp (hnew v i hi)).2
    have hsub : L i ⊆ univ.filter (fun z ↦ r z < r v) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨mem_univ _, by have := hmin hz; omega⟩
    have hc := Finset.card_le_card (Finset.filter_subset_filter (G.Adj v) hsub)
    have hlarge := (first_layer_big hd hcut x).trans
      (Nat.mul_le_mul_left (2*D) (Finset.card_le_card (layer_mono G D x (by omega : 1 ≤ i))))
    change _ ≤ 2*D*(L i).card at hlarge
    change (nbr G v (L i)).card ≤ _ at hc
    calc
      _ ≤ 2*D*(L i).card := hlarge
      _ ≤ 2*D*(2*D*(nbr G v (L i)).card) := Nat.mul_le_mul_left _ hn
      _ = 4*D^2*(nbr G v (L i)).card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc

private lemma bad_bound (F : SimpleGraph V) {b : ℕ} (hb : 0 < b) :
    (univ.filter fun z ↦ b < F.degree z).card ≤ 2*F.edgeFinset.card / b := by
  apply (Nat.le_div_iff_mul_le hb).mpr
  calc
    _ = ∑ z ∈ univ.filter (fun z ↦ b < F.degree z), b := by simp
    _ ≤ ∑ z ∈ univ.filter (fun z ↦ b < F.degree z), F.degree z :=
      Finset.sum_le_sum (fun z hz ↦ (Finset.mem_filter.mp hz).2.le)
    _ ≤ ∑ z, F.degree z := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    _ = _ := F.sum_degrees_eq_twice_card_edges

private lemma route_aux {G F : SimpleGraph V} {x : V} {U W : Finset V} (r : V → ℕ)
    (h0 : ∀ v, r v = 0 → v=x) (h1 : ∀ v, r v = 1 → G.Adj v x)
    (hx : x ∉ U) (hF : ∀ ⦃a b⦄, F.Adj a b → a ∈ U)
    (q b : ℕ) (hb : 0 < b) (hm : W.card+b+2*F.edgeFinset.card/b < q)
    (hhit : ∀ v, 2 ≤ r v → q ≤ (U ∩ nbr G v (univ.filter (fun z ↦ r z < r v))).card)
    (y : V) (hy : F.degree y ≤ b) :
    ∃ p : (G \ F).Walk y x, p.length ≤ r y ∧
      ∀ z ∈ p.support, z=y ∨ z=x ∨ z ∈ U \ W := by
  classical
  by_cases h00 : r y = 0
  · obtain rfl := h0 y h00
    exact ⟨.nil, by simp, by simp⟩
  by_cases h11 : r y = 1
  · have hyx : (G \ F).Adj y x := ⟨h1 y h11, fun h ↦ hx (hF h.symm)⟩
    exact ⟨hyx.toWalk, by simp [h11], by simp⟩
  let R := univ.filter fun z ↦ b < F.degree z
  let T := W ∪ R ∪ F.neighborFinset y
  have hT : T.card ≤ W.card+b+2*F.edgeFinset.card/b := by
    have hL := Finset.card_union_le (W ∪ R) (F.neighborFinset y)
    have hR := Finset.card_union_le W R
    have hc : R.card ≤ 2*F.edgeFinset.card/b := bad_bound F hb
    rw [card_neighborFinset_eq_degree] at hL
    dsimp [T]
    omega
  obtain ⟨z, hz, hzt⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (hT.trans_lt (hm.trans_le (hhit y (by omega))))
  obtain ⟨hzU,hzN⟩ := Finset.mem_inter.mp hz
  obtain ⟨hzL,hyz⟩ := Finset.mem_filter.mp hzN
  have hpred := (Finset.mem_filter.mp hzL).2
  have hfz : F.degree z ≤ b := by
    by_contra! hl
    exact hzt (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _,hl⟩)))
  have hzW : z ∉ W := fun h ↦ hzt (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hgood : (G \ F).Adj y z := ⟨hyz, fun h ↦ hzt (Finset.mem_union_right _ (F.mem_neighborFinset .. |>.mpr h))⟩
  obtain ⟨p,hp,hpU⟩ := route_aux r h0 h1 hx hF q b hb hm hhit z hfz
  refine ⟨p.cons hgood, by simp; omega, ?_⟩
  intro v hv
  have := List.mem_cons.mp hv
  rcases this with he | hv
  · exact Or.inl he
  · rcases hpU v hv with h | h | h
    · exact Or.inr (Or.inr (h ▸ Finset.mem_sdiff.mpr ⟨hzU,hzW⟩))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
termination_by r y

/-- A finite family that suffices to control paths after the choice of a vertex reservoir.
The statement uses integer bounds and permits any forbidden edge graph `F` supported on `U`.
The last property is a robust short-path condition: only the total number of forbidden edges,
not their individual degrees, needs to be small. -/
theorem reservoirFamily (G : SimpleGraph V) (D : ℕ) (hd : 0 < D) (hcut : CutDense G D) :
    ∃ fam : Finset (Finset V), fam.card ≤ (Fintype.card V)^2 ∧
      (∀ s ∈ fam, Fintype.card V ≤ 4*D^2*s.card) ∧
      ∀ (U : Finset V) (q : ℕ), (∀ s ∈ fam, q ≤ (U ∩ s).card) →
      ∀ (x y : V), x ∉ U → y ∉ U → ∀ (W : Finset V) (F : SimpleGraph V) (b : ℕ),
        (∀ ⦃a c⦄, F.Adj a c → a ∈ U) → 0 < b → W.card+b+2*F.edgeFinset.card/b < q →
        ∃ p : (G \ F).Walk x y, p.IsPath ∧ p.length ≤ 4*D^2 ∧
          ∀ z ∈ p.support, z=x ∨ z=y ∨ z ∈ U \ W := by
  classical
  choose r hr h0 h1 h2 using ranks hd hcut
  let pred (ab : V × V) := nbr G ab.2 (univ.filter (fun z ↦ r ab.1 z < r ab.1 ab.2))
  let pairs := univ.filter (fun ab : V × V ↦ 2 ≤ r ab.1 ab.2)
  let fam := pairs.image pred
  refine ⟨fam, ?_, ?_, ?_⟩
  · calc
      fam.card ≤ pairs.card := Finset.card_image_le
      _ ≤ Fintype.card (V × V) := Finset.card_le_univ _
      _ = _ := by simp [sq]
  · intro s hs
    obtain ⟨⟨x,v⟩,hv,rfl⟩ := Finset.mem_image.mp hs
    exact h2 x v (Finset.mem_filter.mp hv).2
  intro U q hU x y hx hy W F b hF hb hm
  have hhit (v) (hv : 2 ≤ r y v) : q ≤ (U ∩ pred (y,v)).card :=
    hU _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ _,hv⟩))
  have hfx : F.degree x ≤ b := by
    have hxs : x ∉ F.support := fun hh ↦ hx (hF (F.mem_support.mp hh).choose_spec)
    rw [(F.degree_eq_zero_iff_notMem_support x).mpr hxs]
    omega
  obtain ⟨w,hw,hwU⟩ := route_aux _ (h0 y) (h1 y) hy hF q b hb hm hhit x hfx
  exact ⟨w.toPath.val, w.toPath.prop, w.length_bypass_le_length.trans (hw.trans (hr _ _)),
    fun z hz ↦ hwU z (w.support_toPath_subset_support hz)⟩

set_option maxHeartbeats 2000000 in
/-- Relative to a previous family for the inward routing, also hit all vertex neighbourhoods;
then the first edge enters the reservoir even for adjacent prescribed endpoints. -/
theorem core_family (G : SimpleGraph V) (D : ℕ) (hd : 0 < D) (hcut : CutDense G D)
    (hn : 2 ≤ Fintype.card V) :
    ∃ fam : Finset (Finset V), fam.card ≤ (Fintype.card V)^3 ∧
      (∀ s ∈ fam, Fintype.card V ≤ 4*D^2*s.card) ∧
      ∀ (U : Finset V) (q : ℕ), (∀ s ∈ fam, q ≤ (U ∩ s).card) →
      ∀ (x y : V), x ∉ U → y ∉ U → ∀ (W : Finset V) (E : Finset (Sym2 V)) (b : ℕ),
        (∀ e ∈ E, ∀ v ∈ e, v ∈ U) → 0 < b → W.card+b+2*E.card/b < q →
        ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ 4*D^2+1 ∧
          (∀ z ∈ p.support, z=x ∨ z=y ∨ (z ∈ U ∧ z ∉ W)) ∧ Disjoint p.edgeSet (E : Set _) ∧
          (∀ e ∈ p.edgeSet, ∃ z ∈ U, z ∈ e) := by
  classical
  choose r hr h0 h1 h2 using ranks hd hcut
  let pred (ab : V × V) := nbr G ab.2 (univ.filter (fun z ↦ r ab.1 z < r ab.1 ab.2))
  let pairs := univ.filter (fun ab : V × V ↦ 2 ≤ r ab.1 ab.2)
  let fam := pairs.image pred ∪ univ.image (fun v ↦ nbr G v univ)
  refine ⟨fam, ?_, ?_, ?_⟩
  · have hpa : (pairs.image pred).card ≤ (Fintype.card V)^2 := by
      simpa [sq] using Finset.card_image_le.trans (Finset.card_le_univ pairs)
    have hpb : (univ.image (fun v ↦ nbr G v univ)).card ≤ Fintype.card V :=
      Finset.card_image_le.trans (Finset.card_le_univ _)
    have h := Finset.card_union_le (pairs.image pred) (univ.image (fun v ↦ nbr G v univ))
    dsimp [fam]
    nlinarith [Nat.mul_le_mul_left (Fintype.card V) hn, Nat.mul_le_mul_left ((Fintype.card V)^2) hn]
  · intro s hs
    rcases mem_union.mp hs with h | h
    · obtain ⟨⟨v,w⟩, hpair, rfl⟩ := mem_image.mp h
      exact h2 v w (Finset.mem_filter.mp hpair).2
    · obtain ⟨v, _, rfl⟩ := mem_image.mp h
      have hdeg := singleton_degree hcut v
      have hsub := Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card V)
      have hh := Nat.mul_le_mul_right (D*(nbr G v univ).card) hd
      nlinarith
  intro U q hit x y hx hy W E b hE hb hm
  let F : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))
  let : DecidableRel F.Adj := Classical.decRel _
  let _ : Fintype F.edgeSet := F.fintypeEdgeSet
  let K := G \ F
  have hKG : K ≤ G := sdiff_le
  have hF : ∀ ⦃a c⦄, F.Adj a c → a ∈ U := fun {a c} h ↦
    hE _ ((fromEdgeSet_adj _).mp h).1 _ (by simp)
  have hFe : F.edgeFinset.card ≤ E.card := Finset.card_le_card (by
    intro e he
    have he' : e ∈ F.edgeSet := mem_edgeFinset.mp he
    rw [show F.edgeSet = (E : Set _) \ Sym2.diagSet from edgeSet_fromEdgeSet _] at he'
    exact he'.1)
  have hm' : W.card+b+2*F.edgeFinset.card/b < q := by
    have := Nat.div_le_div_right (Nat.mul_le_mul_left 2 hFe) (c:=b)
    omega
  have hhit (v) (hv : 2 ≤ r y v) : q ≤ (U ∩ pred (y,v)).card := hit _
    (mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ _,hv⟩)))
  let R := univ.filter fun w ↦ b < F.degree w
  have hR : R.card ≤ 2*F.edgeFinset.card/b := bad_bound F hb
  have hNx := hit _ (mem_union_right (pairs.image pred) (mem_image_of_mem (fun v ↦ nbr G v univ) (mem_univ x)))
  obtain ⟨z,hzu,hzt⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (W∪R).card < (U∩nbr G x univ).card by
    have := Finset.card_union_le W R
    omega)
  obtain ⟨hzU,hzN⟩ := mem_inter.mp hzu
  have hzW : z ∉ W := fun h ↦ hzt (mem_union_left _ h)
  have hzF : F.degree z ≤ b := by
    by_contra! h
    exact hzt (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hGz := (Finset.mem_filter.mp hzN).2
  have hxz : K.Adj x z := ⟨hGz, fun h ↦ hx (hF h)⟩
  obtain ⟨w,hlen,hwu⟩ := route_aux (r y) (h0 y) (h1 y) hy hF q b hb hm' hhit z hzF
  have hwU {a} (ha : a ∈ w.support) : a=y ∨ a∈U ∧ a∉W := by
    rcases hwu _ ha with rfl | heq | hw
    · exact Or.inr ⟨hzU,hzW⟩
    · exact Or.inl heq
    · exact Or.inr (mem_sdiff.mp hw)
  let p := (w.cons hxz).toPath.val
  let p' := p.mapLe hKG
  have hsp : p'.support = p.support := by simp [p',Walk.mapLe]
  have hedge : p'.edges = p.edges := by simp [p',Walk.mapLe]
  refine ⟨p', Walk.IsPath.mapLe _ (w.cons hxz).toPath.prop, ?_, ?_, ?_, ?_⟩
  · have := (w.cons hxz).length_bypass_le_length
    have := hr y z
    simp only [p', Walk.length_mapLe, p]
    exact (w.cons hxz).length_bypass_le_length.trans (by simp; omega)
  · intro a ha
    rw [hsp] at ha
    rcases List.mem_cons.mp ((w.cons hxz).support_toPath_subset_support ha) with heq | h
    · exact Or.inl heq
    · exact Or.inr (hwU h)
  · refine Set.disjoint_left.mpr (fun {e} he heE ↦ ?_)
    induction e using Sym2.ind with | h a c =>
    rw [Walk.mem_edgeSet, hedge] at he
    have h := p.adj_of_mem_edges he
    exact h.2 ((fromEdgeSet_adj _).mpr ⟨heE,h.1.ne⟩)
  · intro e he
    rw [Walk.mem_edgeSet, hedge] at he
    rcases List.mem_cons.mp ((w.cons hxz).edges_toPath_subset_edges he) with rfl | hew
    · exact ⟨z,hzU,by simp⟩
    induction e using Sym2.ind with | h a c =>
    obtain ha | ha := hwU (w.fst_mem_support_of_mem_edges hew)
    · obtain hc | hc := hwU (w.snd_mem_support_of_mem_edges hew)
      · exact False.elim ((w.adj_of_mem_edges hew).ne (ha.trans hc.symm))
      · exact ⟨c,hc.1,by simp⟩
    · exact ⟨a,ha.1,by simp⟩

end Erdos184.Reservoir

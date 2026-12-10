import Submission.Base

/-! Consecutive pairs of neighbors give an orientation and a low-descent routing. -/

namespace EG.Bip
open SimpleGraph Finset Function
variable {V : Type*} [Fintype V] [LinearOrder V]

open scoped Classical in
/-- The `i`-th consecutive pair at `v`. -/
abbrev Block (G : SimpleGraph V) := Σ v : V, Fin (G.degree v / 2)

private def pos {n : ℕ} (i : Fin (n / 2)) (t : Bool) : Fin n :=
  ⟨2 * i.val + (if t then 1 else 0), by have := i.isLt; split <;> omega⟩

open scoped Classical in
private noncomputable def dartAt (G : SimpleGraph V) (b : Block G) (t : Bool) : G.Dart :=
  let nb := (G.neighborFinset b.1).orderIsoOfFin rfl (pos b.2 t)
  ⟨(b.1, nb.1), (G.mem_neighborFinset ..).mp nb.2⟩

open scoped Classical in
private theorem dartAt_inj (G : SimpleGraph V) :
    Injective (fun p : Block G × Bool => dartAt G p.1 p.2) := by
  rintro ⟨⟨v, i⟩, s⟩ ⟨⟨w, j⟩, t⟩ h
  have hv : v = w := congrArg (fun z : G.Dart => z.fst) h
  subst w
  have hn := congrArg (fun z : G.Dart => z.snd) h
  change (G.neighborFinset v).orderEmbOfFin rfl (pos i s) =
    (G.neighborFinset v).orderEmbOfFin rfl (pos j t) at hn
  have hh := congrArg Fin.val ((G.neighborFinset v).orderEmbOfFin rfl |>.injective hn)
  cases s <;> cases t <;> simp [pos] at hh <;> first | omega | (congr 2; exact Fin.ext (by omega))

omit [Fintype V] in
/-- Encode a dart by its edge and its orientation bit. -/
private theorem dart_code_inj (G : SimpleGraph V) :
    Injective (fun d : G.Dart => (d.edge, decide (d.fst < d.snd))) := by
  intro d e h
  rcases (dart_edge_eq_iff ..).mp (congrArg Prod.fst h) with hd | hd
  · exact hd
  · have hb := congrArg Prod.snd h
    subst d
    change decide (e.snd < e.fst) = decide (e.fst < e.snd) at hb
    simp only [decide_eq_decide] at hb
    exfalso
    rcases lt_or_gt_of_ne e.fst_ne_snd with h | h
    · exact h.not_gt (hb.mpr h)
    · exact h.not_gt (hb.mp h)

open scoped Classical in
omit [LinearOrder V] in
private theorem block_card (G : SimpleGraph V) (he : ∀ v, Even (G.degree v)) :
    Fintype.card (Block G) = G.edgeFinset.card := by
  classical
  have hh : ∀ v, 2 * (G.degree v / 2) = G.degree v := by
    intro v; obtain ⟨k, hk⟩ := he v; omega
  have h := G.sum_degrees_eq_twice_card_edges
  rw [show (∑ v, G.degree v) = 2 * ∑ v, G.degree v / 2 by simp_rw [mul_sum, hh]] at h
  simpa only [Block, Fintype.card_sigma, Fintype.card_fin] using (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)

open scoped Classical in
/-- One dart can be selected from every pair, using each edge exactly once. Hall's
condition follows by counting the two darts in a pair and the two darts of an edge. -/
private theorem choose_out (G : SimpleGraph V) (he : ∀ v, Even (G.degree v)) :
    ∃ c : Block G → Bool,
      Injective (fun b => (dartAt G b (c b)).edge) ∧
      univ.image (fun b => (dartAt G b (c b)).edge) = G.edgeFinset := by
  classical
  let T (b : Block G) := univ.image (fun t : Bool => (dartAt G b t).edge)
  have hall : ∀ S : Finset (Block G), S.card ≤ (S.biUnion T).card := by
    intro S
    let f (p : Block G × Bool) := let d := dartAt G p.1 p.2; (d.edge, decide (d.fst < d.snd))
    have hi : Injective f := (dart_code_inj G).comp (dartAt_inj G)
    have h : (S ×ˢ (univ : Finset Bool)).card ≤ ((S.biUnion T) ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn f _ hi.injOn
      rintro ⟨b, t⟩ hp
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨b, (mem_product.mp hp).1, mem_image_of_mem _ (mem_univ t)⟩, mem_univ _⟩
    simp only [card_product, card_univ, Fintype.card_bool] at h
    omega
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
  have hx (b) : ∃ t, (dartAt G b t).edge = f b := by
    obtain ⟨t, _, ht⟩ := mem_image.mp (hm b); exact ⟨_, ht⟩
  choose c hc using hx
  refine ⟨c, by simpa only [hc] using hf, ?_⟩
  apply eq_of_subset_of_card_le
  · intro x hx; obtain ⟨b, _, rfl⟩ := mem_image.mp hx; simp
  · simp only [hc, card_image_of_injective _ hf, card_univ, block_card G he, le_refl]

open scoped Classical in
private noncomputable def rotateBlock (G : SimpleGraph V) : Equiv.Perm (Block G) :=
  Equiv.sigmaCongrRight (fun v : V => finRotate (G.degree v / 2))

private theorem rotate_last {n : ℕ} (i : Fin n) (h : ¬ i < finRotate n i) : i.val + 1 = n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hi : i = Fin.last k := not_not.mp (mt (lt_finRotate_iff_ne_last i).mpr h)
    simp [hi]

open scoped Classical in
private theorem descent_last (G : SimpleGraph V) (b : Block G) (s t : Bool)
    (h : (dartAt G (rotateBlock G b) s).snd < (dartAt G b t).snd) :
    b.2.val + 1 = G.degree b.1 / 2 := by
  rcases b with ⟨v, i⟩
  apply rotate_last
  intro hi
  change (G.neighborFinset v).orderEmbOfFin rfl (pos (finRotate _ i) s) <
    (G.neighborFinset v).orderEmbOfFin rfl (pos i t) at h
  have hp := (G.neighborFinset v).orderEmbOfFin rfl |>.lt_iff_lt.mp h
  change i.val < (finRotate _ i).val at hi
  change 2 * (finRotate _ i).val + (if s then 1 else 0) <
    2 * i.val + (if t then 1 else 0) at hp
  cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp <;> omega

open scoped Classical in
/-- An edge successor permutation with at most one descending two-step turn per
nonisolated vertex. At a vertex, send the incoming edge of block `j` to the
outgoing edge of block `j + 1`, cyclically. -/
theorem route_even (G : SimpleGraph V) (U : Finset V) (he : ∀ v, Even (G.degree v))
    (hs : ∀ e ∈ G.edgeFinset, ∀ v ∈ e, v ∈ U) :
    ∃ (d : Block G → G.Dart) (f : Equiv.Perm (Block G)),
      Injective (fun i => (d i).edge) ∧ univ.image (fun i => (d i).edge) = G.edgeFinset ∧
      (∀ i, (d i).snd = (d (f i)).fst) ∧
      (univ.filter fun i => (d (f i)).snd < (d i).fst).card ≤ U.card := by
  classical
  obtain ⟨c, hi, hu⟩ := choose_out G he
  let d (b : Block G) := dartAt G b (c b)
  let a (b : Block G) := dartAt G b (!(c b))
  have prev (b) : ∃ j, d j = (a b).symm := by
    have hm : (a b).edge ∈ G.edgeFinset := mem_edgeFinset.mpr (a b).edge_mem
    rw [← hu] at hm
    obtain ⟨j, _, hj⟩ := mem_image.mp hm
    refine ⟨j, ((dart_edge_eq_iff ..).mp hj).resolve_left ?_⟩
    intro hh
    obtain hp := (dartAt_inj G) (show (fun q : Block G × Bool => dartAt G q.1 q.2) (j, c j) =
      (fun q : Block G × Bool => dartAt G q.1 q.2) (b, !(c b)) from hh)
    have hjb := congrArg Prod.fst hp
    have ht := congrArg Prod.snd hp
    change j = b at hjb; subst j
    change c b = !(c b) at ht
    simpa using ht.symm
  choose p hp using prev
  have hpi : Injective p := by
    intro b j h
    have hh : (a b).symm = (a j).symm := (hp b).symm.trans ((congrArg d h).trans (hp j))
    have hh' := Dart.symm_involutive.injective hh
    exact congrArg Prod.fst ((dartAt_inj G) (a₁ := (b, !(c b))) (a₂ := (j, !(c j))) hh')
  let P := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpi)
  let f := P.symm.trans (rotateBlock G)
  have hh (i) : d i = (a (P.symm i)).symm := by
    simpa only [← show ∀ b, P b = p b from fun _ => rfl, Equiv.apply_symm_apply] using hp (P.symm i)
  refine ⟨d, f, hi, hu, fun i => ?_, ?_⟩
  · rw [hh i]; rfl
  · let bad := univ.filter fun i => (d (f i)).snd < (d i).fst
    have hl {i} (h : i ∈ bad) : (P.symm i).2.val + 1 = G.degree (P.symm i).1 / 2 := by
      apply descent_last G (P.symm i) (c (f i)) (!(c (P.symm i)))
      have ht := (mem_filter.mp h).2
      rwa [hh i] at ht
    apply card_le_card_of_injOn (fun i => (P.symm i).1)
    · intro i _
      apply hs (a (P.symm i)).edge (mem_edgeFinset.mpr (a _).edge_mem)
      exact Sym2.mem_mk_left ..
    · intro i hi j hj hv
      apply P.symm.injective
      obtain h1 := hl hi; obtain h2 := hl hj
      change (P.symm i).1 = (P.symm j).1 at hv
      generalize P.symm i = x at h1 hv ⊢
      generalize P.symm j = y at h2 hv ⊢
      obtain ⟨v, k⟩ := x; obtain ⟨w, l⟩ := y
      change v = w at hv; subst w
      congr 1; apply Fin.ext; dsimp only at h1 h2; omega

end EG.Bip

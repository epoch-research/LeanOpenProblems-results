import Submission.ShadowLaws27
import Submission.GreedyTrees

/-! # A root-side reduction for the shadow inequalities, using a terminal edge -/

namespace Erdos548.ShadowBackup
set_option linter.unusedSectionVars false
open SimpleGraph Finset ShadowGuest
universe u v
variable {V : Type u} {W : Type v} [DecidableEq W] [Fintype W]

/-- A rooted copy at `x`, all nonroots using labels from the mask, and avoiding `y`. -/
def fits (T : SimpleGraph V) (r : V) (G : SimpleGraph W) (x y : W) (S : Finset W) : Prop :=
  ∃ f : Copy T G, f r = x ∧ (∀ a, f a ≠ y) ∧ ∀ a, a ≠ r → f a ∈ S

lemma fits_mono (T : SimpleGraph V) (r : V) (G : SimpleGraph W) (x y : W) :
    Monotone (fits T r G x y) := by
  rintro A B h ⟨f, hr, hy, hA⟩
  exact ⟨f, hr, hy, fun a ha ↦ h (hA a ha)⟩

/-- Mass over *oriented* edges. -/
noncomputable def score (G : SimpleGraph W) [DecidableRel G.Adj]
    (f : W → W → ℕ) := ∑ x, ∑ y ∈ G.neighborFinset x, f x y

lemma score_const (G : SimpleGraph W) [DecidableRel G.Adj] (c : ℕ) :
    score G (fun _ _ ↦ c) = 2 * G.edgeSet.ncard * c := by
  classical
  rw [score]
  simp only [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
  rw [← sum_mul, sum_degrees_eq_twice_card_edges, edgeFinset_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

/-- The two sides of a guest edge; the indicated edge is their only connection. -/
lemma exists_split {T : SimpleGraph V} (hT : T.IsTree) (r a : V) (ha : T.Adj r a) :
    ∃ S : Set V, r ∈ S ∧ a ∈ Sᶜ ∧ (T.induce S).IsTree ∧ (T.induce Sᶜ).IsTree ∧
      ∀ {u v}, u ∈ S → v ∈ Sᶜ → T.Adj u v → u = r ∧ v = a := by
  classical
  let K := T.deleteEdges {s(r,a)}
  let S := (K.connectedComponentMk r).supp
  let R := (K.connectedComponentMk a).supp
  have hr : r ∈ S := rfl
  have har : a ∈ R := rfl
  have hsep : ¬ K.Reachable r a := isBridge_iff.mp <| isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic ha
  have hdiff : Disjoint S R := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hsep (((K.connectedComponentMk r).reachable_of_mem_supp hr hx).trans
      ((K.connectedComponentMk a).reachable_of_mem_supp hy har))
  have step : ∀ {b c}, T.Adj b c → b ∈ S ∪ R → c ∈ S ∪ R := by
    intro b c hbc hmem
    by_cases e : s(b,c) = s(r,a)
    · rcases Sym2.eq_iff.mp e with e | e
      · exact Or.inr (e.2.symm ▸ har)
      · exact Or.inl (e.2.symm ▸ hr)
    · have e' : K.Adj b c := deleteEdges_adj.mpr ⟨hbc,e⟩
      exact hmem.elim (fun hb ↦ Or.inl ((K.connectedComponentMk r).mem_supp_of_adj_mem_supp hb e'))
        (fun hb ↦ Or.inr ((K.connectedComponentMk a).mem_supp_of_adj_mem_supp hb e'))
  have traverse : ∀ {u v}, T.Walk u v → u ∈ S ∪ R → v ∈ S ∪ R := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h w ih => exact fun hu ↦ ih (step h hu)
  have coeq : Sᶜ = R := by
    ext u; constructor
    · intro h; exact (traverse (hT.connected r u).some (Or.inl hr)).resolve_left h
    · intro h; exact fun h' ↦ Set.disjoint_left.mp hdiff h' h
  have hmono (s : Set V) : K.induce s ≤ T.induce s := by
    intro u v h; exact deleteEdges_adj.mp h |>.1
  have T1 := (K.connectedComponentMk r).connected_toSimpleGraph.mono (hmono S)
  have T2 := (K.connectedComponentMk a).connected_toSimpleGraph.mono (hmono R)
  refine ⟨S,hr, coeq.symm ▸ har, ⟨T1, hT.isAcyclic.induce _⟩,
    ⟨coeq.symm ▸ T2, hT.isAcyclic.induce _⟩, ?_⟩
  intro u v hu hv huv
  have : ¬K.Adj u v := fun h ↦ hv ((K.connectedComponentMk r).mem_supp_of_adj_mem_supp hu h)
  have e : s(u,v) = s(r,a) := by by_contra h; exact this (deleteEdges_adj.mpr ⟨huv,h⟩)
  exact (Sym2.eq_iff.mp e).resolve_right (fun h ↦ hv (h.2.symm ▸ hr))

/-- A child side entirely inside `A`, including its root, with the boundary labels reserved. -/
def branch (T : SimpleGraph V) (r : V) (G : SimpleGraph W) (x y : W) (A : Finset W) : Prop :=
  ∃ f : Copy T G, G.Adj x (f r) ∧ (∀ a, f a ≠ x ∧ f a ≠ y) ∧ ∀ a, f a ∈ A

lemma branch_mono (T : SimpleGraph V) (r : V) (G : SimpleGraph W) (x y : W) :
    Monotone (branch T r G x y) := by
  rintro A B h ⟨f, h₁, h₂, h₃⟩; exact ⟨f,h₁,h₂,fun a ↦ h (h₃ a)⟩

lemma fits_to_branch (T : SimpleGraph V) (r : V) (G : SimpleGraph W)
    {x z y : W} (hxz : G.Adj x z) (hzy : z ≠ y) {A : Finset W} (hay : y ∉ A)
    (ha : fits T r G z x A) : branch T r G x y (insert z A) := by
  classical
  obtain ⟨f, hr, h, hl⟩ := ha
  refine ⟨f, hr ▸ hxz, fun a ↦ ⟨h a, ?_⟩, ?_⟩
  · by_cases e : a = r
    · simpa [e, hr] using hzy
    · exact fun hy ↦ hay (hy ▸ hl a e)
  · intro a; by_cases e : a = r
    · simp [e, hr]
    · exact mem_insert_of_mem (hl a e)

lemma merge_fits {T : SimpleGraph V} (S : Set V) (r a : V) (hr : r ∈ S) (ha : a ∈ Sᶜ)
    (sep : ∀ {u v}, u ∈ S → v ∈ Sᶜ → T.Adj u v → u=r ∧ v=a)
    (G : SimpleGraph W) (x y : W) (A B : Finset W) (hdis : Disjoint A B)
    (hf : fits (T.induce S) ⟨r,hr⟩ G x y A)
    (hg : branch (T.induce Sᶜ) ⟨a,ha⟩ G x y B) : fits T r G x y (A∪B) := by
  classical
  rcases hf with ⟨f, fr, fy, fA⟩
  rcases hg with ⟨g, ga, gxy, gB⟩
  have ne (u : S) (v : ↥Sᶜ) : f u ≠ g v := by
    by_cases h : u = ⟨r,hr⟩
    · exact fun e ↦ (gxy v).1 (e.symm.trans ((congrArg f h).trans fr))
    · exact fun hfg ↦ (disjoint_left.mp hdis) (fA u h) (hfg ▸ gB v)
  let h (u : V) := if e : u ∈ S then f ⟨u,e⟩ else g ⟨u,e⟩
  have hS (u : V) (e : u ∈ S) : h u = f ⟨u,e⟩ := dif_pos e
  have hC (u : V) (e : u ∈ Sᶜ) : h u = g ⟨u,e⟩ := dif_neg e
  have cross {u v : V} (hu : u∈S) (hv : v∈Sᶜ) (huv:T.Adj u v) : G.Adj (h u) (h v) := by
    rcases sep hu hv huv with ⟨rfl,rfl⟩
    simpa only [hS u hu, hC v hv, fr] using ga
  let c : Copy T G := {
    toHom := ⟨h, by
      intro u v huv
      by_cases hu : u∈S <;> by_cases hv : v∈S
      · exact (hS u hu).symm ▸ (hS v hv).symm ▸ f.toHom.map_adj (v:=⟨u,hu⟩) (w:=⟨v,hv⟩) huv
      · exact cross hu hv huv
      · exact (cross hv hu huv.symm).symm
      · exact (hC u hu).symm ▸ (hC v hv).symm ▸ g.toHom.map_adj (v:=⟨u,hu⟩) (w:=⟨v,hv⟩) huv⟩
    injective' := by
      intro u v (e : h u=h v); by_cases hu:u∈S <;> by_cases hv:v∈S
      · exact congrArg Subtype.val (f.injective ((hS u hu).symm.trans (e.trans (hS v hv))))
      · exact (ne ⟨u,hu⟩ ⟨v,hv⟩ ((hS u hu).symm.trans (e.trans (hC v hv)))).elim
      · exact (ne ⟨v,hv⟩ ⟨u,hu⟩ ((hS v hv).symm.trans (e.symm.trans (hC u hu)))).elim
      · exact congrArg Subtype.val (g.injective ((hC u hu).symm.trans (e.trans (hC v hv)))) }
  refine ⟨c,(hS r hr).trans fr, ?_, ?_⟩
  · intro u; change h u≠y
    by_cases hu:u∈S
    · rw [hS u hu]; exact fy _
    · rw [hC u hu]; exact (gxy _).2
  · intro u hu; change h u ∈ _
    by_cases hs:u∈S
    · rw [hS u hs]; exact mem_union_left _ (fA _ (fun e ↦ hu (congrArg Subtype.val e)))
    · rw [hC u hs]; exact mem_union_right _ (gB _)

lemma score_swap (G : SimpleGraph W) [DecidableRel G.Adj] (f : W → W → ℕ) :
    score G (fun x y ↦ f y x) = score G f := by
  unfold score
  simp_rw [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]; refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [adj_comm (G := G) (u := y) (v := x)]

noncomputable def mass (G : SimpleGraph W) [DecidableRel G.Adj]
    (cost : Finset W → (Finset W → Prop) → ℕ) (F : W → W → Finset W → Prop) :=
  score G (fun x y ↦ cost (pal x y) (F x y))

lemma mass_branch (G : SimpleGraph W) [DecidableRel G.Adj] {scale : ℕ}
    {cost : Finset W → (Finset W → Prop) → ℕ} (laws : Laws G scale cost)
    (T : SimpleGraph V) (r : V) :
    mass G cost (branch T r G) ≤ Fintype.card W * scale + mass G cost (fits T r G) := by
  classical
  have tr (x : W) := laws.transfer x (fun z ↦ fits T r G z x) (branch T r G x)
    (fun z ↦ fits_mono _ _ _ _ _) (fun z ↦ branch_mono _ _ _ _ _)
    (fun z hz _ _ hzy A _ hay h ↦ fits_to_branch T r G (G.mem_neighborFinset x z |>.mp hz) hzy hay h)
  have hp (x y : W) : pal x y = pal y x := by ext t; simp [pal]; tauto
  calc
    mass G cost (branch T r G) ≤ ∑ x, (scale + ∑ z ∈ G.neighborFinset x,
        cost (pal x z) (fits T r G z x)) := sum_le_sum (fun x _ ↦ tr x)
    _ = Fintype.card W * scale + score G (fun x z ↦ cost (pal z x) (fits T r G z x)) := by
      rw [sum_add_distrib]; congr 1
      · simp
      · refine sum_congr rfl (fun x _ ↦ sum_congr rfl (fun y _ ↦ ?_))
        rw [hp x y]
    _ = _ := by rw [show score G (fun x z ↦ cost (pal z x) (fits T r G z x)) =
          mass G cost (fits T r G) from score_swap G _]

theorem root_bound (G : SimpleGraph W) [DecidableRel G.Adj] {scale : ℕ}
    {cost : Finset W → (Finset W → Prop) → ℕ} (laws : Laws G scale cost)
    (V : Type u) [Finite V] (T : SimpleGraph V) (r : V) (hT : T.IsTree) :
    mass G cost (fits T r G) ≤ (Nat.card V - 1) * Fintype.card W * scale := by
  classical
  rcases subsingleton_or_nontrivial V with hs | hn
  · have hu (x y : W) (hxy : G.Adj x y) : fits T r G x y = fun _ ↦ True := by
      funext A; apply propext; refine ⟨fun _ ↦ trivial,fun _ ↦ ?_⟩
      let f : Copy T G := ⟨⟨fun _ ↦ x,fun {u v} huv ↦ (huv.ne (hs.elim u v)).elim⟩,
        fun u v _ ↦ hs.elim u v⟩
      exact ⟨f,rfl,fun _ ↦ hxy.ne,fun a ha ↦ (ha (hs.elim a r)).elim⟩
    have hzero : mass G cost (fits T r G) = 0 := by
      unfold mass score
      apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y hy
      change cost (pal x y) (fits T r G x y) = 0
      rw [hu x y ((G.mem_neighborFinset x y).mp hy), laws.unit_cost]
    rw [hzero]; exact Nat.zero_le _
  · obtain ⟨a,ha⟩ := hT.connected.preconnected.exists_adj_of_nontrivial r
    obtain ⟨S,hrS,haS,hS,hC,hsep⟩ := exists_split hT r a ha
    let F := fits (T.induce S) ⟨r,hrS⟩ G
    let J := branch (T.induce Sᶜ) ⟨a,haS⟩ G
    have hp (x y : W) := laws.product (pal x y) (F x y) (J x y) (fits T r G x y)
      (fits_mono _ _ _ _ _) (branch_mono _ _ _ _ _) (fits_mono _ _ _ _ _)
      (merge_fits S r a hrS haS hsep G x y)
    have hmass : mass G cost (fits T r G) ≤ mass G cost F + mass G cost J := by
      unfold mass score; simp_rw [← sum_add_distrib]
      apply sum_le_sum; intro x _; apply sum_le_sum; intro y _; exact hp x y
    have iS := root_bound G laws S (T.induce S) ⟨r,hrS⟩ hS
    have iC := root_bound G laws (↥(Sᶜ)) (T.induce Sᶜ) ⟨a,haS⟩ hC
    have bC := mass_branch G laws (T.induce Sᶜ) ⟨a,haS⟩
    have cs : Nat.card (↥S) + Nat.card (↥Sᶜ) = Nat.card V := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]
    have : Nonempty (↥S) := ⟨⟨r,hrS⟩⟩
    have : Nonempty (↥(Sᶜ)) := ⟨⟨a,haS⟩⟩
    have sft : 0 < Nat.card (↥S) := Nat.card_pos
    have cft : 0 < Nat.card (↥Sᶜ) := Nat.card_pos
    calc
      _ ≤ _ := hmass
      _ ≤ (Nat.card S - 1) * Fintype.card W * scale + (Fintype.card W * scale +
           (Nat.card (↥Sᶜ) - 1) * Fintype.card W * scale) := Nat.add_le_add iS
             (bC.trans (Nat.add_le_add_left iC _))
      _ = _ := by
        rw [show Nat.card V - 1 = (Nat.card S - 1) + (1 + (Nat.card (↥Sᶜ) - 1)) by omega]
        ring
termination_by Nat.card V
decreasing_by
  · exact Finite.card_subtype_lt (x:=a) haS
  · exact Finite.card_subtype_lt (x:=r) (by simpa using hrS)

/-- Given the root-side estimate, delete a leaf and contradict strict density. -/
theorem conclude_of_root_bound (G : SimpleGraph W) [DecidableRel G.Adj] (scale : ℕ)
    (hs : 0 < scale) (cost : Finset W → (Finset W → Prop) → ℕ) (laws : Laws G scale cost)
    (T : SimpleGraph V) [Finite V] [Nontrivial V] (hT : T.IsTree)
    (bound : ∀ (D : Set V) (r : D), (T.induce D).IsTree →
      score G (fun x y ↦ cost (pal x y) (fits (T.induce D) r G x y)) ≤
      (Nat.card D - 1) * Fintype.card W * scale)
    (hd : (Nat.card V - 2) * Fintype.card W < 2 * G.edgeSet.ncard) :
    T.IsContained G := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨a, ha⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hap, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
  let D : Set V := {a}ᶜ
  let r : D := ⟨p, hap.ne.symm⟩
  have ht : (T.induce D).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one ha, hT.isAcyclic.induce D⟩
  specialize bound D r ht
  by_contra hn
  have void : ∀ x y, G.Adj x y → fits (T.induce D) r G x y = (fun _ ↦ False) := by
    intro x y hxy
    funext S
    apply propext; refine ⟨?_, False.elim⟩
    rintro ⟨f, hf, hy, -⟩
    apply hn
    refine ⟨insertCopyVertex a f y ?_ ?_⟩
    · exact fun ⟨b, hb⟩ ↦ hy b hb
    · intro b hab
      have er : b = r := Subtype.ext (huniq _ hab)
      simpa [er, hf] using hxy.symm
  have eqc : score G (fun x y ↦ cost (pal x y) (fits (T.induce D) r G x y)) =
      score G (fun _ _ ↦ scale) := by
    unfold score
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y hy
    have had := G.mem_neighborFinset x y |>.mp hy
    change cost (pal x y) (fits (T.induce D) r G x y) = scale
    rw [void _ _ had, laws.empty_cost _ _ had]
  have dcard : Nat.card D = Nat.card V - 1 := by
    change Nat.card (↥(({a} : Set V)ᶜ)) = _
    rw [Nat.card_coe_set_eq, Set.ncard_compl ({a} : Set V), Set.ncard_singleton]
  rw [eqc, score_const, dcard, Nat.sub_sub] at bound
  exact (not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right hd hs)

/-- The specification, with the host's finite-shadow laws supplied. -/
theorem erdos548_from_laws (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    [DecidableRel G.Adj] {scale : ℕ} {cost : Finset (Fin n) → (Finset (Fin n) → Prop) → ℕ}
    (hscale : 0 < scale) (laws : Laws G scale cost) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    have : Subsingleton (Fin (0+1)) := by change Subsingleton (Fin 1); infer_instance
    let z : Fin n := ⟨0, by omega⟩
    exact ⟨⟨⟨fun _ ↦ z, fun {a b} hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩,
      fun a b _ ↦ Subsingleton.elim a b⟩⟩
  | succ k =>
    refine conclude_of_root_bound G scale hscale cost laws T hT ?_ ?_
    · intro D r ht; exact root_bound G laws D (T.induce D) r ht
    · simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [show k + 1 + 1 - 2 = k by omega]
      have h : (k : ℚ) * n < 2 * (G.edgeSet.ncard : ℚ) := by
        push_cast at H
        linarith
      exact_mod_cast h

end Erdos548.ShadowBackup

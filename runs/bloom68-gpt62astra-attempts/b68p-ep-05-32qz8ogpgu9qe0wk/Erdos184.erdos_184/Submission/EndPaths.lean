import Submission.Model
import Submission.EndPacking

/-! # Paths with distinct ends and a small uncovered remainder

Maximize the edges packed by paths with exactly one endpoint incidence at
each vertex of a block `B` and no vertices outside it. A one- or two-edge
augmentation shows that every remaining exterior edge can be charged to a
different vertex of `B`. The interior remainder is a forest: a cycle could
be inserted into the packing by successive endpoint rotations. -/
namespace EG184.EndRot

variable {V : Type*} [DecidableEq V]

/-- A path packing using only `B`, with one end at every vertex of `B`. -/
structure Full (E : Edges V) (A : Finset V) (H : Edges V) (B : Finset V) : Prop where
  sub : H ⊆ E
  ambient : B ⊆ A
  support : verts H ⊆ B
  paths : Pack H.val B.val

private def feasible (E : Edges V) (A : Finset V) (H : Edges V) : Prop := ∃ B, Full E A H B

private lemma maximal_full (E : Edges V) (A : Finset V) :
    ∃ H B, Full E A H B ∧ Maximal (feasible E A) H := by
  classical
  let L := E.powerset.filter (feasible E A)
  have hL (H : Edges V) : H ∈ L ↔ feasible E A H := by
    simp only [L, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    rintro ⟨B, h⟩; exact h.sub
  have hz : feasible E A ∅ := ⟨∅, Finset.empty_subset _, Finset.empty_subset _, by simp [verts], Pack.empty⟩
  obtain ⟨H, hm⟩ := Finset.exists_maximal (s := L) ⟨∅, (hL _).mpr hz⟩
  obtain ⟨B, hB⟩ := (hL H).mp hm.prop
  exact ⟨H, B, hB, ⟨⟨B,hB⟩, fun J hJ hHJ => hm.le_of_ge ((hL J).mpr hJ) hHJ⟩⟩

private lemma union_val {W : Type*} [DecidableEq W] {S T : Finset W} (hd : Disjoint S T) :
    (S ∪ T).val = S.val + T.val := by rw [← Finset.disjUnion_eq_union S T hd, Finset.disjUnion_val]

private lemma val_pair {W : Type*} [DecidableEq W] {a b : W} (h : a ≠ b) :
    ({a,b} : Finset W).val = {a} + {b} := by rw [val_insert_fresh (by simpa using h : a ∉ ({b}:Finset W))]; rfl

variable {E H : Edges V} {A B : Finset V}

/-- A nonempty disjoint augmentation with fresh ends contradicts maximality. -/
private lemma Full.noAugment (h : Full E A H B) (hm : Maximal (feasible E A) H)
    {C : Edges V} {S : Finset V} (hn : C.Nonempty) (hc : C ⊆ E) (hs : S ⊆ A)
    (hcd : Disjoint C H) (hsd : Disjoint S B) (hv : verts C ⊆ S ∪ B) (p : Pack C.val S.val) : False := by
  have h' : Full E A (C ∪ H) (S ∪ B) := by
    refine ⟨Finset.union_subset hc h.sub, Finset.union_subset hs h.ambient, ?_, ?_⟩
    · intro v hvm
      obtain ⟨e, he, hve⟩ := mem_verts.mp hvm
      rcases Finset.mem_union.mp he with hC | hH
      · exact hv (mem_verts.mpr ⟨e,hC,hve⟩)
      · exact Finset.mem_union_right _ (h.support (mem_verts.mpr ⟨e,hH,hve⟩))
    · rw [union_val hcd, union_val hsd]; exact p.add h.paths
  have hsub := hm.le_of_ge ⟨_, h'⟩ Finset.subset_union_right
  obtain ⟨e, he⟩ := hn
  exact Finset.disjoint_left.mp hcd he (hsub (Finset.mem_union_left _ he))

private lemma Full.cover (h : Full E A H B) (hm : Maximal (feasible E A) H)
    (hs : Simple E) (hA : verts E ⊆ A) {a b : V} (he : s(a,b) ∈ E) : a ∈ B ∨ b ∈ B := by
  by_cases ha : a ∈ B
  · exact Or.inl ha
  right; by_contra hb
  have hab := ne_of_simple hs he
  have hf : s(a,b) ∉ H := fun hm => ha (h.support (left_mem_verts hm))
  apply h.noAugment hm (C := {s(a,b)}) (S := {a,b})
  · simp
  · simpa using he
  · exact Finset.insert_subset (hA (left_mem_verts he)) (Finset.singleton_subset_iff.mpr (hA (right_mem_verts he)))
  · simpa using hf
  · simp [ha, hb]
  · simp [verts, Sym2.toFinset_mk_eq]
  · rw [val_pair hab]; simpa [tips, slot] using Pack.one [a,b] (by simp [hab]) (by simp)

private lemma Full.exterior (h : Full E A H B) (hm : Maximal (feasible E A) H)
    (hs : Simple E) (hA : verts E ⊆ A) {c : V} (hc : c ∈ B) : ((nb E c) \ B).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haE, haB⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbE, hbB⟩ := Finset.mem_sdiff.mp hb
  by_contra hab
  have hac : s(a,c) ∈ E := Sym2.eq_swap ▸ mem_nb.mp haE
  have hcb := mem_nb.mp hbE
  have hd₁ := ne_of_simple hs hac
  have hd₂ := ne_of_simple hs hcb
  have hsep : s(a,c) ≠ s(c,b) := by rw [Sym2.eq_swap (a := a)]; exact fun eq => hab (Sym2.congr_right.mp eq)
  have hf₁ : s(a,c) ∉ H := fun he => haB (h.support (left_mem_verts he))
  have hf₂ : s(c,b) ∉ H := fun he => hbB (h.support (right_mem_verts he))
  apply h.noAugment hm (C := {s(a,c),s(c,b)}) (S := {a,b})
  · simp
  · exact Finset.insert_subset hac (Finset.singleton_subset_iff.mpr hcb)
  · exact Finset.insert_subset (hA (left_mem_verts hac)) (Finset.singleton_subset_iff.mpr (hA (right_mem_verts hcb)))
  · simp [hf₁, hf₂]
  · simp [haB, hbB]
  · simp [verts, Sym2.toFinset_mk_eq, Finset.insert_subset_iff, hc]
  · rw [val_pair hab, val_pair hsep]; simpa [tips, slot] using Pack.one [a,c,b] (by simp [hd₁, hd₂, hab]) (by simp)

omit [DecidableEq V] in
private lemma onBlock_mem {R : Edges V} {hs : Simple R} (e : Sym2 B) :
    e ∈ (onBlock R B hs).edgeSet ↔ Sym2.map (Subtype.val : B → V) e ∈ R := by
  induction e using Sym2.ind with | _ a b => exact (onBlock R B hs).mem_edgeSet

private lemma Full.forest (h : Full E A H B) (hm : Maximal (feasible E A) H) (hs : Simple E) :
    (onBlock (E \ H) B (hs.mono Finset.sdiff_subset)).IsAcyclic := by
  intro u p hp
  have hR : ∀ e ∈ p.edges, Sym2.map (Subtype.val : B → V) e ∈ E \ H :=
    fun e he => (onBlock_mem e).mp (p.edges_subset_edgeSet he)
  obtain ⟨J, hHJ, hJE, hJB, hJP, hcov⟩ := absorbTrail p hp.isTrail hs h.sub h.support hR h.paths rfl
  have hJH := hm.le_of_ge ⟨B, hJE, h.ambient, hJB, hJP⟩ hHJ
  obtain ⟨e, he⟩ := p.edges.exists_mem_of_ne_nil (by simpa using hp.not_nil)
  exact (Finset.mem_sdiff.mp (hR _ he)).2 (hJH (hcov _ he))

/-- Interior residual edges belong to a forest on `B`; exterior residual
edges belong to at most `|B|` individually charged spokes. -/
private lemma Full.remainder (h : Full E A H B) (hm : Maximal (feasible E A) H)
    (hs : Simple E) (hA : verts E ⊆ A) : (E \ H).card ≤ 2 * B.card := by
  classical
  let G := onBlock (E \ H) B (hs.mono Finset.sdiff_subset)
  let inside := G.edgeFinset.image (Sym2.map (Subtype.val : B → V))
  let spokesAt (c : V) := ((nb E c) \ B).image fun a => s(c,a)
  have hin {a b : V} (ha : a ∈ B) (hb : b ∈ B) (he : s(a,b) ∈ E \ H) : s(a,b) ∈ inside := by
    refine Finset.mem_image.mpr ⟨s((⟨a,ha⟩ : B),(⟨b,hb⟩ : B)), SimpleGraph.mem_edgeFinset.mpr ?_, rfl⟩
    exact (onBlock_mem _).mpr he
  have hout {c a : V} (hc : c ∈ B) (ha : a ∉ B) (he : s(c,a) ∈ E) : s(c,a) ∈ B.biUnion spokesAt :=
    Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr ⟨mem_nb.mpr he, ha⟩, rfl⟩⟩
  have hsub : E \ H ⊆ inside ∪ B.biUnion spokesAt := by
    intro e; induction e using Sym2.ind with | _ a b =>
      intro he
      have heE := (Finset.mem_sdiff.mp he).1
      by_cases ha : a ∈ B
      · by_cases hb : b ∈ B
        · exact Finset.mem_union_left _ (hin ha hb he)
        · exact Finset.mem_union_right _ (hout ha hb heE)
      · have hb := (h.cover hm hs hA heE).resolve_left ha
        apply Finset.mem_union_right
        rw [Sym2.eq_swap]; exact hout hb ha (Sym2.eq_swap ▸ heE)
  have hinside : inside.card ≤ B.card := Finset.card_image_le.trans (by simpa using forest_bound G (h.forest hm hs))
  have houtside : (B.biUnion spokesAt).card ≤ B.card := by
    simpa using Finset.card_biUnion_le_card_mul B spokesAt 1 (fun c hc => Finset.card_image_le.trans (h.exterior hm hs hA hc))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (by omega))

/-- The endpoint packing theorem holds for arbitrary decidable vertex types. -/
theorem endPaths (V : Type*) [DecidableEq V] : EndPaths V := by
  classical
  intro E A hs hA
  obtain ⟨H, B, h, hm⟩ := maximal_full E A
  obtain ⟨F, hFE, -, hdis, hends, hcard⟩ := h.paths.toFamily H.nodup B.nodup
  rw [Finset.val_toFinset] at hFE
  have hBA := Finset.card_le_card h.ambient
  change 2 * F.card ≤ B.card at hcard
  refine ⟨F, ?_, hdis, hends, by omega, ?_⟩
  · intro p hp; exact (Finset.subset_biUnion_of_mem Path.edges hp).trans (hFE ▸ h.sub)
  · rw [hFE]; exact (h.remainder hm hs hA).trans (by omega)

end EG184.EndRot

namespace EG184

theorem endPaths_nat : EndPaths ℕ := EndRot.endPaths ℕ

end EG184

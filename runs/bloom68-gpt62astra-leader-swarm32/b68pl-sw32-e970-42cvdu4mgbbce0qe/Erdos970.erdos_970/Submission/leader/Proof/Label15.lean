import Submission.Proof.HistLink15
/-! Actual catalog typed labels and ordering needed by the color-class moment. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.HistLink15
open Finset Filter Erdos970.Row15 Erdos970.CostPoly15 Erdos970.PrimeBank15
open scoped Classical
noncomputable section

def labels (w : ℝ) : List (medium w) := Finset.univ.sort (·≥·)

def lc (w:ℝ) (p : medium w) := primeCost w p

theorem labels_val (w:ℝ) : (labels w).map Subtype.val=PList w := by
  unfold labels PList
  rw [univ_eq_attach]
  change ((medium w).attach.sort (·≥·)).map (Function.Embedding.subtype (· ∈ medium w)) = _
  rw [Finset.map_sort (Function.Embedding.subtype (· ∈ medium w)) (medium w).attach (fun a b : medium w ↦ a≥b) (fun a b : ℕ ↦ a≥b) (fun _ _ _ _ ↦ Iff.rfl), attach_map_val]

theorem labels_data (w:ℝ) (hw:1≤w) : (labels w).Nodup ∧ (∀p,p∈labels w) ∧
    (labels w).Pairwise fun p q ↦ lc w q≤lc w p := by
  refine ⟨sort_nodup _ _,fun p ↦ (mem_sort (r := (·≥·))).mpr (mem_univ _),?_⟩
  exact (pairwise_sort (univ:Finset (medium w)) (·≥·)).imp (fun {_ _} h ↦ cost_on w hw (Subtype.prop _) (Subtype.prop _) h)

/-- Naturality in the label name; in particular the true basic `List ℕ` from f414
is free to be a list of labels in the subtype as in `Catalog16.catalog_from_cells`. -/
theorem hist_map {α β:Type*} (c : β→ℕ) (z : β→ℝ) (f : α→β) (l:List α) (r:List ℕ) :
    Pattern16.hist c z (l.map f) r = Pattern16.hist (c∘f) (z∘f) l r := by
  simp only [Pattern16.hist,List.sublists'_map,List.map_map,Function.comp_def]

theorem pats_map {α β:Type*} (c : β→ℕ) (f : α→β) (l:List α) (t:ℕ) :
    Pattern16.pats c (l.map f) t = Pattern16.pats (c∘f) l t := by
  simp only [Pattern16.pats,List.sublists'_map,List.map_map,Function.comp_def]

theorem sorted_pat {α:Type*} (c:α→ℕ) {l:List α} (ho:l.Pairwise fun p q ↦ c q≤c p)
    {r:List ℕ} {t:ℕ} (hr:r∈Pattern16.pats c l t) : r.Pairwise (·≥·) := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp hr).1)
  exact List.pairwise_map.mpr (ho.sublist (List.mem_sublists'.mp hs))

def typedDefect (H : ℕ→ℕ→Prop) (w:ℝ) (n:ℕ) (r:List ℕ) :=
  ∑ j∈avoid H (small w) n, (1:ℝ) * (Pattern16.hist (lc w) (fun p ↦ hits H j p) (labels w) r -
    Pattern16.hist (lc w) (fun p ↦ 1/(p:ℕ)) (labels w) r)

theorem typed_eq (H : ℕ→ℕ→Prop) (w:ℝ) (n:ℕ) (r:List ℕ) :
    catalogDefect H w n r = typedDefect H w n r := by
  unfold catalogDefect typedDefect
  rw [←labels_val]
  simp only [one_mul,sum_sub_distrib,hist_map,Function.comp_def,sum_const,nsmul_eq_mul,one_div]
  rfl

/-- A disciplined positive anomaly at the same uniformly fixed tolerance, now defeq
`Catalog16.defect` in the `l : List P` variables **of the literal catalog consumer**. -/
theorem typed_diagnostic (K : ℕ) (δ c₀:ℝ) (hd:0<δ) (hc0:0<c₀) :
    ∃ ε>0, ∀ᶠ w:ℝ in atTop, ∀ (a:ℤ) (Y q t:ℕ), 0<q → t≤K → w^c₀ ≤ size a Y q →
      (∀ p∈small (w^2), ¬p∣q) →
      |disc (Z a Y (small (w^2))) ((Y:ℝ)*V (small (w^2))) q| ≤ (Y:ℝ)*V (small w)*(clip w t+δ)/q ∨
      ε*(size a Y q)*V (small w) < |((avoid (slotHit a q) (small w) (size a Y q)).card:ℝ) - (size a Y q)*V (small w)| ∨
      ∃ r∈words K K, r≠[] ∧ r.Pairwise (·≥·) ∧ r∈Pattern16.pats (lc w) (labels w) t ∧
        r.sum≤t ∧ ε*(size a Y q)*V (small w) < |typedDefect (slotHit a q) w (size a Y q) r| := by
  obtain ⟨ε,he,h⟩ := catalog_diagnostic K δ c₀ hd hc0; refine ⟨ε,he,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with w h hw a Y q t hq ht hs hf
  rcases h a Y q t hq ht hs hf with good|core|⟨r,hr,hne,hp,hsum,bad⟩
  · exact Or.inl good
  · exact Or.inr (Or.inl core)
  rw [←labels_val, pats_map] at hp
  rw [typed_eq] at bad
  exact Or.inr (Or.inr ⟨r,hr,hne,sorted_pat (lc w) (labels_data w hw).2.2 hp,hp,hsum,bad⟩)

#print axioms typed_diagnostic
end
end Erdos970.HistLink15

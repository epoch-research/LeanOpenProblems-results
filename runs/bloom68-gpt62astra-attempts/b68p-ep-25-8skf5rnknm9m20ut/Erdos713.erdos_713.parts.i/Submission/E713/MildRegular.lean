import Submission.E713.MildSampling
import Submission.E713.MildIncidence

/-! # Regularization at a density record

The record condition is division-free. The resulting sides are subtypes of the
*original* vertices, so the ordinary copy exclusion transfers by `free_cut`. -/
namespace E713.MildProof
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V]

abbrev cutRel (G : SimpleGraph V) (s t : Finset V) : s → t → Prop := fun x y ↦ G.Adj x.val y.val

omit [Fintype V] in
lemma edges_cut (G : SimpleGraph V) (s t : Finset V) : edges (cutRel G s t) = box G s t := by
  simp only [edges,deg,nbr,card_filter,cutRel,box]
  symm
  calc
    _ = ∑ x : s, ∑ y ∈ t, if G.Adj x.val y then 1 else 0 := sum_subtype s (fun _ ↦ Iff.rfl) _
    _ = _ := sum_congr rfl fun x _ ↦ sum_subtype t (fun _ ↦ Iff.rfl) _

lemma deg_cut_le (G : SimpleGraph V) (s t : Finset V) (x : s) : deg (cutRel G s t) x ≤ G.degree x.val := by
  rw [← G.card_neighborFinset_eq_degree]
  exact card_le_card_of_injOn Subtype.val (fun y hy ↦ (G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2)
    Subtype.val_injective.injOn

lemma deg_cut_tr_le (G : SimpleGraph V) (s t : Finset V) (y : t) : deg (tr (cutRel G s t)) y ≤ G.degree y.val := by
  rw [← G.card_neighborFinset_eq_degree]
  exact card_le_card_of_injOn Subtype.val (fun x hx ↦ (G.mem_neighborFinset _ _).mpr (G.adj_symm (mem_filter.mp hx).2))
    Subtype.val_injective.injOn

/-- If the extremal profile below `n` lies below the `3/2` record curve, deletion
 of `j` vertices costs at most `sqrt (8*j/n)` times the record edge count. -/
theorem record_loss {G : SimpleGraph V} {F : SimpleGraph W} (hf : F.Free G) {n E : ℕ}
    (hn : Fintype.card V = n) (hrec : ∀ i ≤ n, extremalNumber i F ^ 2 * n^3 ≤ E^2 * i^3)
    (s : Finset V) (hs : 2*s.card ≤ n) :
    n * (G.edgeFinset.card - (G.induce (↑sᶜ : Set V)).edgeFinset.card)^2 ≤ 8*s.card*E^2 := by
  let loss := G.edgeFinset.card - (G.induce (↑sᶜ : Set V)).edgeFinset.card
  change n * loss^2 ≤ _
  have h := incident_le_suborder hf s (hn.symm ▸ hs)
  rw [hn] at h; change s.card * loss ≤ _ at h
  by_cases hj : s.card = 0
  · have he := card_eq_zero.mp hj
    have hc : sᶜ = univ := by simp [he]
    have h0 := box_square G sᶜ
    rw [show box G sᶜ sᶜ = 2 * G.edgeFinset.card by rw [hc, box_univ]] at h0
    have hz : loss = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [hz]
  have hn' : 0 < n := by omega
  apply Nat.le_of_mul_le_mul_left (c := s.card^2 * n^2) _ (by positivity)
  calc
    _ = n^3 * (s.card * loss)^2 := by ring
    _ ≤ n^3 * (n * extremalNumber (2*s.card) F)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = n^2 * (extremalNumber (2*s.card) F ^ 2 * n^3) := by ring
    _ ≤ n^2 * (E^2 * (2*s.card)^3) := Nat.mul_le_mul_left _ (hrec _ hs)
    _ = _ := by ring

/-- Isolate high degrees, then find a disjoint bipartite cut with at least `E/4`
 edges and maximum degree at most `4096 e/n` on both sides. -/
theorem regular_cut {G : SimpleGraph V} {F : SimpleGraph W} (hf : F.Free G) {n E : ℕ}
    (hn : Fintype.card V = n) (hE : G.edgeFinset.card = E) (hpos : 0 < E)
    (hrec : ∀ i ≤ n, extremalNumber i F ^ 2 * n^3 ≤ E^2 * i^3) :
    ∃ (s t : Finset V) (D : ℕ), Disjoint s t ∧ E ≤ 4 * edges (cutRel G s t) ∧
      n*D ≤ 4096 * edges (cutRel G s t) ∧
      (∀ x, deg (cutRel G s t) x ≤ D) ∧ (∀ y, deg (tr (cutRel G s t)) y ≤ D) := by
  let D := 1024*E / n
  let hi := univ.filter fun v ↦ D < G.degree v
  have hd := G.sum_degrees_eq_twice_card_edges
  rw [hE] at hd
  have hn' : 0 < n := by
    by_contra! h; have hv : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hd; omega
  have mark : hi.card * (1024 * E) ≤ n * (2 * E) := by
    calc
      _ = ∑ _v ∈ hi, 1024*E := by simp
      _ ≤ ∑ v ∈ hi, n * G.degree v := sum_le_sum fun v hv ↦
        (by have h := Nat.lt_mul_of_div_lt (mem_filter.mp hv).2 hn'; simpa [mul_comm] using h.le)
      _ = n * ∑ v ∈ hi, G.degree v := (mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)).trans hd.le)
  have hj : 1024 * hi.card ≤ 2*n := Nat.le_of_mul_le_mul_left (c := E) (by nlinarith only [mark]) hpos
  have hl := record_loss hf hn hrec hi (by omega)
  rw [hE] at hl
  let L := (G.induce (↑hiᶜ : Set V)).edgeFinset.card
  change n*(E-L)^2 ≤ _ at hl
  have hkeep : E ≤ 2*L := by
    have hsmall : 32*hi.card ≤ n := by omega
    have hle : n*(4*(E-L)^2) ≤ n*E^2 := by
      calc
        _ ≤ (32*hi.card)*E^2 := by nlinarith only [hl]
        _ ≤ _ := Nat.mul_le_mul_right _ hsmall
    have hs := Nat.le_of_mul_le_mul_left hle hn'
    have hsq : (2*(E-L))^2 ≤ E^2 := by nlinarith only [hs]
    have hlin : 2*(E-L) ≤ E := by exact (Nat.pow_le_pow_iff_left (by decide)).mp hsq
    omega
  obtain ⟨s,t,hdj,hu,hcut⟩ := exists_cut G hiᶜ
  rw [box_square] at hcut
  have hcut' : E ≤ 4 * edges (cutRel G s t) := by rw [edges_cut]; exact hkeep.trans hcut
  refine ⟨s,t,D,hdj,hcut',?_,?_,?_⟩
  · calc
      _ ≤ 1024*E := by dsimp [D]; exact Nat.mul_div_le ..
      _ ≤ _ := by omega
  · intro x; apply (deg_cut_le G s t x).trans; apply le_of_not_gt; intro h
    have hx : x.val ∈ hiᶜ := hu ▸ mem_union_left t x.property
    exact (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,h⟩)
  · intro y; apply (deg_cut_tr_le G s t y).trans; apply le_of_not_gt; intro h
    have hy : y.val ∈ hiᶜ := hu ▸ mem_union_right s y.property
    exact (mem_compl.mp hy) (mem_filter.mpr ⟨mem_univ _,h⟩)

end
end E713.MildProof

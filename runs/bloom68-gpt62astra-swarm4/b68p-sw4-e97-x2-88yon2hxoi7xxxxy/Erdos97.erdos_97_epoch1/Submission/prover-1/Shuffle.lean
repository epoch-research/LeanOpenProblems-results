import Submission.Core

/-! The completion/deletion network, with histogram fixed on the partial words. -/
noncomputable section
namespace E97
namespace Shuffle
open Finset
open scoped Classical
variable (D : Seed)

private noncomputable def cnt (s : Finset D.R) (f : D.R → D.L) (j : D.L) : ℕ := by
  classical exact (s.filter (fun r => f r = j)).card

private theorem cnt_erase (f : D.R → D.L) (r : D.R) (j : D.L) : cnt D univ f j = cnt D (univ.erase r) f j + if f r = j then 1 else 0 := by
  classical
  simpa only [cnt, Finset.card_filter] using
    (Finset.sum_erase_add (univ : Finset D.R) (fun s => if f s = j then 1 else (0 : ℕ))
      (mem_univ r)).symm

private theorem cnt_congr {s : Finset D.R} {f g : D.R → D.L}
    (hf : ∀ r ∈ s, f r = g r) (j : D.L) : cnt D s f j = cnt D s g j := by
  classical
  unfold cnt
  rw [Finset.filter_congr (p := fun r => f r = j) (q := fun r => g r = j)
    (fun r hr => by rw [hf r hr])]

private theorem sum_labels (s : Finset D.R) (f : D.R → D.L) (h : D.L → ℝ) :
    ∑ r ∈ s, h (f r) = ∑ j, (cnt D s f j : ℝ) * h j := by
  classical
  simpa [cnt] using (Finset.sum_fiberwise' s f h).symm

private noncomputable def counts (s : Finset D.R) (f : D.R → D.L) (p : D.R × D.L) : ℕ := by
  classical exact if p.1 ∈ s ∧ p.2 = f p.1 then 1 else 0

private theorem weighted_counts (s : Finset D.R) (f : D.R → D.L) (g : D.R → D.L → ℝ) :
    weighted D (counts D s f) g = ∑ r ∈ s, g r (f r) := by
  classical
  calc
    _ = ∑ r, if r ∈ s then g r (f r) else 0 := by
      rw [weighted, Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro r _
      by_cases hr : r ∈ s <;> simp [counts, hr, apply_ite, ite_mul]
    _ = _ := by rw [← Finset.sum_filter]; simp

private theorem four_count (r : D.R) (j : D.L) :
    3 ≤ cnt D (univ.erase r) D.init j := by
  classical
  obtain ⟨f, hinj, hf⟩ := D.balanced j
  let T : Finset D.R := univ.filter (fun s => D.init s = j)
  let e (i : Fin 4) : T := ⟨f i, by simpa [T] using hf i⟩
  have hle := Fintype.card_le_of_injective e (fun i l h => hinj (congrArg Subtype.val h))
  rw [Fintype.card_fin, Fintype.card_coe] at hle
  have hle' : 4 ≤ cnt D univ D.init j := hle
  rw [cnt_erase D D.init r j] at hle'; split at hle' <;> omega

private theorem four_slots (f : D.R → D.L) (j : D.L) (h : 4 ≤ cnt D univ f j) :
    ∃ e : Fin 4 → D.R, Function.Injective e ∧ ∀ i, f (e i) = j := by
  classical
  let T : Finset D.R := univ.filter (fun s => f s = j)
  have hc : 4 ≤ Fintype.card T := by rw [Fintype.card_coe]; exact h
  let e (i : Fin 4) : T := (Fintype.equivFin T).symm (Fin.castLE hc i)
  exact ⟨fun i => (e i).val, fun i l he => (Fin.castLE_injective hc)
    ((Fintype.equivFin T).symm.injective (Subtype.ext he)), fun i => (Finset.mem_filter.mp (e i).property).2⟩

private theorem fullsum (f : D.R → D.L) (n : D.L → ℕ) (j : D.L)
    (hh : ∀ k, cnt D univ f k = n k + if j = k then 1 else 0) :
    (∑ r, D.X (f r)) = (∑ k, (n k : ℝ) * D.X k) + D.X j := by
  classical
  rw [sum_labels D univ f D.X]
  simp_rw [hh, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  simp [apply_ite, ite_mul]

end Shuffle
open Finset Shuffle
open scoped Classical
noncomputable def shuffle (D : Seed) : Net D := by
  classical
  let r₀ : D.R := (D.balanced (Classical.choice D.nonemptyL)).choose 0
  let n (j : D.L) : ℕ := cnt D (univ.erase r₀) D.init j
  let A := {z : D.L × (D.R → D.L) //
    (∀ s, D.ok s (z.2 s)) ∧ ∀ k, cnt D univ z.2 k = n k + if z.1 = k then 1 else 0}
  let B := {z : D.R × (D.R → D.L) //
    (∀ s ∈ univ.erase z.1, D.ok s (z.2 s)) ∧ ∀ k, cnt D (univ.erase z.1) z.2 k = n k}
  let adj (a : A) (b : B) : Prop := a.val.2 b.val.1 = a.val.1 ∧
    ∀ s ∈ univ.erase b.val.1, b.val.2 s = a.val.2 s
  let del (a : A) (r : D.R) (h : a.val.2 r = a.val.1) : B := by
    refine ⟨(r,a.val.2), fun s _ => a.property.1 s, ?_⟩
    intro k; have hc := cnt_erase D a.val.2 r k
    rw [a.property.2 k, h] at hc; exact Nat.add_right_cancel hc.symm
  let put (b : B) (j : D.L) (hj : D.ok b.val.1 j) : A := by
    let f := Function.update b.val.2 b.val.1 j
    have hf : ∀ s ∈ univ.erase b.val.1, f s = b.val.2 s := fun s hs =>
      Function.update_of_ne (mem_erase.mp hs).1 _ _
    refine ⟨(j,f), ?_, ?_⟩
    · intro s; by_cases h : s = b.val.1
      · simpa [h,f] using hj
      · have hs : s ∈ univ.erase b.val.1 := mem_erase.mpr ⟨h,mem_univ _⟩
        change D.ok s (f s); rw [hf s hs]; exact b.property.1 s hs
    · intro k; change cnt D univ f k = _
      rw [cnt_erase D f b.val.1 k, cnt_congr D hf k, b.property.2]; simp [f]
  refine {A := A, B := B, finA := Fintype.ofFinite _, finB := Fintype.ofFinite _,
          nonemptyA := ⟨⟨(D.init r₀,D.init),D.validInit,cnt_erase D D.init r₀⟩⟩,
          lab := fun a => a.val.1, slot := fun b => b.val.1,
          wA := fun a => counts D univ a.val.2, wB := fun b => counts D (univ.erase b.val.1) b.val.2,
          C := (∑ j, (n j : ℝ) * D.X j) - ∑ r, D.Y r,
          adj := adj, sumA := ?_, sumB := ?_, valid := ?_, diff := ?_, manyA := ?_, manyB := ?_}
  · intro a; rw [weighted_counts, Finset.sum_sub_distrib, fullsum D _ _ _ a.property.2]; ring
  · intro b; rw [weighted_counts, Finset.sum_sub_distrib, sum_labels D _ _ D.X]
    simp_rw [b.property.2]; linarith [Finset.sum_erase_add univ D.Y (mem_univ b.val.1)]
  · intro a b h; rw [← h.1]; exact a.property.1 _
  · intro a b h g; rw [weighted_counts,weighted_counts]
    have he : ∑ s ∈ univ.erase b.val.1, g s (b.val.2 s) =
        ∑ s ∈ univ.erase b.val.1, g s (a.val.2 s) :=
      Finset.sum_congr rfl fun s hs => congrArg (g s) (h.2 s hs)
    rw [he, ← h.1]; linarith [Finset.sum_erase_add univ (fun s => g s (a.val.2 s)) (mem_univ b.val.1)]
  · intro a
    have hn : 4 ≤ cnt D univ a.val.2 a.val.1 := by
      rw [a.property.2]; simp only [↓reduceIte]; have h := four_count D r₀ a.val.1; change 3 ≤ n _ at h; omega
    obtain ⟨e,he,hg⟩ := four_slots D _ _ hn
    exact ⟨fun i => del a (e i) (hg i), he, fun i => ⟨hg i, fun _ _ => rfl⟩⟩
  · intro b; obtain ⟨e,he,hg⟩ := D.many b.val.1
    refine ⟨fun i => put b (e i) (hg i), he, fun i => ⟨?_,?_⟩⟩
    · change Function.update b.val.2 b.val.1 (e i) b.val.1 = e i
      exact Function.update_self ..
    · intro r hr; exact (Function.update_of_ne (mem_erase.mp hr).1 _ _).symm

end E97

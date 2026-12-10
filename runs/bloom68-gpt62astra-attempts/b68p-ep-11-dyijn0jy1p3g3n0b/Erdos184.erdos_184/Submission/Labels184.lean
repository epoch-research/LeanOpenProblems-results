import Submission.ClusterDefs
import Submission.Labels184Vertices
import Submission.Labels184Tails

/-!
# Simultaneous port and test coloring

Take one uniform labeling of `U`. For each completed batch the dependency
bound is local to that batch. For each prescribed vertex set the trials are
independent. Only a union bound, not independence *between* the two families,
is needed to fix the labeling.
-/

namespace EG184.Routing

open PoolSampling LabelSampling

universe u v

/-- Explicit uniform cutoff. The coloring only uses the lower size bound on
`U`: support of every packed vertex follows from validity and edge support. -/
theorem exists_labels_of_large {s : ℕ} (hs : 100000 ≤ s) {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V) (B : Batch I V) (bad : Finset V)
    (T : Finset (Finset V)) (hN : s^1000 ≤ U.card) (hI : Fintype.card I ≤ s^2)
    (hp : proper E) (hEU : supported E U) (hpack : Packed C E U B bad s)
    (ht : T.card ≤ s^4100) (hT : ∀ W ∈ T, W ⊆ U ∧ s^875 ≤ W.card) :
    ∃ lab : V → Label, Ports B lab U.card ∧ TestColors T lab s := by
  classical
  have hNpos : 0 < U.card := (pow_pos (by omega : 0 < s) 1000).trans_le hN
  have hverts {ij : I × I} {p : List V} (hm : p ∈ B ij) := hpack.vertex_support hp hEU hm
  have hsize (ij : I × I) (p : List V) (hm : p ∈ B ij) : (pathCoords U p).card ≤ 3 := by
    rw [pathCoords, card_coords (hverts hm).1]
    exact (hverts hm).2.2
  let Bad : (((I × I) × Col) ⊕ (T × Col)) → (U → Label) → Prop
    | .inl (ij,c), w => (B ij).card = 4096 * U.card ∧ score (B ij) (pathCoords U) (c,false) w < 4 * (U.card : ℝ)
    | .inr (W,c), w => hits (coords U W.val) {(c,true)} w < s^860
  have hport (j : (I × I) × Col) : prob (Bad (.inl j)) ≤ 1/(s : ℝ)^5 := by
    obtain ⟨ij,c⟩ := j
    by_cases hfull : (B ij).card = 4096 * U.card
    · apply le_trans _ (port_rate hs hN)
      apply port_tail hNpos (B ij) (pathCoords U) (c,false) hfull (hsize ij)
      · intro p hm
        exact (overlap_le U (B ij) (s^778) (hpack.cap ij) p).trans (Nat.mul_le_mul_right _ (hsize ij p hm))
      · exact fun w hw ↦ hw.2
    · have hn (w : U → Label) : ¬ Bad (.inl (ij,c)) w := fun hw ↦ hfull hw.1
      simp only [prob, avg, indic, if_neg (hn _), Finset.sum_const_zero, zero_div]
      positivity
  have htest (j : T × Col) : prob (Bad (.inr j)) ≤ 1/(s : ℝ)^4101 := by
    obtain ⟨W,c⟩ := j
    obtain ⟨hsub, hcard⟩ := hT W.val W.property
    have hk : s^875 ≤ (coords U W.val).card := by rwa [card_coords hsub]
    exact (test_tail hs (coords U W.val) (c,true) hk (Bad (.inr (W,c))) (fun _ hw ↦ hw)).trans (test_rate hs hk)
  have hsum : ∑ z, prob (Bad z) < 1 := by
    rw [Fintype.sum_sum_type]
    calc
      _ ≤ (∑ _j : (I × I) × Col, 1/(s : ℝ)^5) + (∑ _j : T × Col, 1/(s : ℝ)^4101) :=
        add_le_add (Finset.sum_le_sum fun j _ ↦ hport j) (Finset.sum_le_sum fun j _ ↦ htest j)
      _ = ((Fintype.card I : ℝ) * Fintype.card I * 3) * (1/(s : ℝ)^5) +
            ((T.card : ℝ) * 3) * (1/(s : ℝ)^4101) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
          Col, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, Nat.cast_ofNat]
      _ < _ := budget hs hI ht
  obtain ⟨w, hw⟩ := avoid_all Bad hsum
  refine ⟨totalLabel U w, ?_, ?_⟩
  · intro ij hfull c
    have h : 4 * (U.card : ℝ) ≤ score (B ij) (pathCoords U) (c,false) w :=
      le_of_not_gt (fun hbad ↦ hw (.inl (ij,c)) ⟨hfull,hbad⟩)
    rw [score_eq (B ij) (fun p hm ↦ (hverts hm).1)] at h
    exact_mod_cast h
  · intro W hW c
    have h : s^860 ≤ hits (coords U W) {(c,true)} w := le_of_not_gt (hw (.inr (⟨W,hW⟩,c)))
    rwa [hits_eq (hT W hW).1] at h

/-- Uniform existence of a single labeling meeting both routing promises for
all sufficiently large integer scales. No finiteness of `V` is required. -/
theorem exists_labels : ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V) (B : Batch I V) (bad : Finset V)
    (T : Finset (Finset V)), s^1000 ≤ U.card → U.card ≤ s^1001 → Fintype.card I ≤ s^2 →
    (∀ i, C i ⊆ U) → proper E → supported E U → Packed C E U B bad s → T.card ≤ s^4100 →
    (∀ W ∈ T, W ⊆ U ∧ s^875 ≤ W.card) → ∃ lab : V → Label, Ports B lab U.card ∧ TestColors T lab s := by
  refine ⟨100000, ?_⟩
  intro s hs V I inst U E C B bad T hN _hNup hI _hC hp hEU hpack ht hT
  exact exists_labels_of_large hs U E C B bad T hN hI hp hEU hpack ht hT

end EG184.Routing
